    if not call or user.id not in (call.caller_id, call.callee_id): return _aeron_auto_json_error("Chamada não encontrada.", 404)
    data = request.get_json(silent=True) or {}
    action = str(data.get("action") or "accept")
    if user.id != call.callee_id: return _aeron_auto_json_error("Só o destinatário pode responder.", 403)
    if call.status != "ringing": return _aeron_auto_json_error("Esta chamada já foi respondida.", 409)
    if action == "accept": call.status="active"; call.answered_at=datetime.utcnow()
    elif action == "decline": call.status="declined"; call.ended_at=datetime.utcnow()
    else: return _aeron_auto_json_error("Resposta inválida.")
    db.session.commit()
    return jsonify(status="ok", call_id=call.id, accepted=action == "accept")

@app.route("/api/aeron/private-calls/<call_id>/signals", methods=["GET", "POST"])
def aeron_private_call_signals(call_id):
    user = _aeron_current_user()
    if not user: return _aeron_auto_json_error("Inicia sessão.", 401)
    call = db.session.get(AeronPrivateCall, call_id)
    if not call or user.id not in (call.caller_id, call.callee_id): return _aeron_auto_json_error("Chamada não encontrada.", 404)
    # GET continua disponível após o fim para que o outro participante
    # consiga receber o estado "ended" e sair da página da chamada.
    if request.method == "POST" and call.status not in ("ringing", "active"):
        return _aeron_auto_json_error("A chamada terminou.", 410)
    peer_id = call.callee_id if user.id == call.caller_id else call.caller_id
    if request.method == "POST":
        data=request.get_json(silent=True) or {}; typ=str(data.get("type") or "")
        if typ not in ("offer", "answer", "ice"): return _aeron_auto_json_error("Sinalização inválida.")
        payload=json.dumps(data.get("payload"), ensure_ascii=False)
        if len(payload)>50000: return _aeron_auto_json_error("Sinalização demasiado grande.")
        db.session.add(AeronPrivateCallSignal(call_id=call.id,sender_id=user.id,recipient_id=peer_id,signal_type=typ,payload=payload))
        db.session.commit(); return jsonify(status="ok"),201
    rows=AeronPrivateCallSignal.query.filter_by(call_id=call.id,recipient_id=user.id).order_by(AeronPrivateCallSignal.id.asc()).limit(100).all()
    signals=[{"from_user_id":r.sender_id,"type":r.signal_type,"payload":json.loads(r.payload)} for r in rows]
    for r in rows: db.session.delete(r)
    db.session.commit()
    return jsonify(status="ok",signals=signals,status_call=call.status,mode=call.mode)

@app.route("/api/aeron/private-calls/<call_id>/end", methods=["POST"])
def aeron_private_call_end(call_id):
    user=_aeron_current_user()
    if not user: return _aeron_auto_json_error("Inicia sessão.",401)
    call=db.session.get(AeronPrivateCall,call_id)
    if not call or user.id not in (call.caller_id,call.callee_id): return _aeron_auto_json_error("Chamada não encontrada.",404)
    call.status="ended"; call.ended_at=datetime.utcnow(); db.session.commit()
    return jsonify(status="ok")

@app.route("/private-call/<call_id>", methods=["GET"])
def aeron_private_call_page(call_id):
    user=_aeron_current_user()
    if not user: return redirect("/login")
    call=db.session.get(AeronPrivateCall,call_id)
    if not call or user.id not in (call.caller_id,call.callee_id): return "Chamada não encontrada.",404
    peer_id=call.callee_id if user.id==call.caller_id else call.caller_id
    peer=db.session.get(User,peer_id)
    return render_template_string(r'''<!doctype html><html lang="pt"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Chamada AERON</title><style>body{margin:0;background:#080d18;color:#eef4ff;font:15px Arial;display:grid;min-height:100vh;place-items:center}.card{width:min(720px,92vw);background:#101d30;border:1px solid #c9a84f;border-radius:20px;padding:24px;text-align:center}.video{width:min(320px,100%);background:#020617;border-radius:14px;max-height:250px}.btn{border:0;border-radius:50px;padding:13px 18px;margin:6px;cursor:pointer;background:#30445f;color:white}.red{background:#bd3434}.gold{background:#e4c46a;color:#111827}</style><main class="card"><h1 id="heading">📞 Chamada AERON</h1><p id="status">A preparar ligação com '''+str(escape(peer.username))+'''…</p><video id="local" class="video" autoplay playsinline muted></video><video id="remote" class="video" autoplay playsinline></video><p><button id="mute" class="btn">🎙️ Mutar</button><button id="camera" class="btn">📷 Câmara</button><button id="end" class="btn red">☎️ Desligar</button></p></main><script>
const CALL_ID='''+json.dumps(call.id)+''',MODE='''+json.dumps(call.mode)+''',IS_CALLER='''+json.dumps(user.id==call.caller_id)+''';let pc=null,stream=null,timer=null,muted=false,cam=false,endedLocally=false,tonePlayed=false;const $=id=>document.getElementById(id);function playHangupTone(){if(tonePlayed)return;tonePlayed=true;try{const C=window.AudioContext||window.webkitAudioContext;if(!C)return;const c=new C(),o=c.createOscillator(),g=c.createGain();o.type='sine';o.frequency.value=425;g.gain.setValueAtTime(.0001,c.currentTime);g.gain.exponentialRampToValueAtTime(.12,c.currentTime+.03);g.gain.setValueAtTime(.12,c.currentTime+.22);g.gain.exponentialRampToValueAtTime(.0001,c.currentTime+.42);o.connect(g);g.connect(c.destination);o.start();o.stop(c.currentTime+.44);o.onended=()=>c.close()}catch(e){}}async function api(url,opts={}){const r=await fetch(url,{credentials:'same-origin',...opts,headers:{'Content-Type':'application/json',...(opts.headers||{})}});const d=await r.json();if(!r.ok)throw Error(d.error||'Erro');return d}async function send(type,payload){return api('/api/aeron/private-calls/'+CALL_ID+'/signals',{method:'POST',body:JSON.stringify({type,payload})})}async function setup(){try{stream=await navigator.mediaDevices.getUserMedia({audio:true,video:MODE==='video'});$('local').srcObject=stream;pc=new RTCPeerConnection({iceServers:[{urls:'stun:stun.l.google.com:19302'}]});stream.getTracks().forEach(t=>pc.addTrack(t,stream));pc.onicecandidate=e=>{if(e.candidate)send('ice',e.candidate.toJSON()).catch(()=>{})};pc.ontrack=e=>$('remote').srcObject=e.streams[0];if(IS_CALLER){const o=await pc.createOffer();await pc.setLocalDescription(o);await send('offer',o)}$('status').textContent='Ligado · '+(MODE==='video'?'vídeo':'voz');timer=setInterval(poll,650)}catch(e){$('status').textContent='Não foi possível iniciar: '+e.message}}async function poll(){try{const d=await api('/api/aeron/private-calls/'+CALL_ID+'/signals');if(d.status_call==='ended'||d.status_call==='declined'){if(!endedLocally){playHangupTone();$('status').textContent='Chamada terminada.'}await cleanup(false);if(!endedLocally){endedLocally=true;setTimeout(()=>location.replace('/desktop/home'),1100)}return}for(const s of d.signals){if(s.type==='offer'){await pc.setRemoteDescription(s.payload);const a=await pc.createAnswer();await pc.setLocalDescription(a);await send('answer',a)}else if(s.type==='answer'){await pc.setRemoteDescription(s.payload)}else if(s.type==='ice'){try{await pc.addIceCandidate(s.payload)}catch(e){}}}}catch(e){}}$('mute').onclick=()=>{muted=!muted;stream.getAudioTracks().forEach(t=>t.enabled=!muted);$('mute').textContent=muted?'🔊 Ativar microfone':'🎙️ Mutar'};$('camera').onclick=async()=>{try{if(!cam){const v=await navigator.mediaDevices.getUserMedia({video:true});v.getVideoTracks().forEach(t=>pc.addTrack(t,stream));$('local').srcObject=new MediaStream([...stream.getTracks(),...v.getTracks()]);cam=true}else{const sender=pc.getSenders().find(x=>x.track&&x.track.kind==='video');if(sender)await sender.replaceTrack(null);cam=false}$('camera').textContent=cam?'📷 Desligar câmara':'📷 Ligar câmara'}catch(e){alert(e.message)}};async function cleanup(callEnd=true){if(timer)clearInterval(timer);if(callEnd){endedLocally=true;await api('/api/aeron/private-calls/'+CALL_ID+'/end',{method:'POST',body:'{}'}).catch(()=>{});playHangupTone()}if(pc)pc.close();if(stream)stream.getTracks().forEach(t=>t.stop());$('local').srcObject=null;$('remote').srcObject=null}$('end').onclick=()=>cleanup(true).then(()=>{ $('status').textContent='Chamada terminada.';setTimeout(()=>location.replace('/desktop/home'),1100)});window.addEventListener('beforeunload',()=>{if(pc)pc.close();if(stream)stream.getTracks().forEach(t=>t.stop())});setup();</script></html>''')

# Automatic web-client update prompt and pinned announcements. Reloading preserves the Flask session cookie.

@app.route("/admin/aeron/tools", methods=["GET"])
def aeron_admin_tools_page():
    admin = _aeron_current_user()
    if not _aeron_is_admin(admin): return "Acesso reservado à administração.", 403
    return render_template_string(r"""<!doctype html><html lang="pt"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>AERON · Avisos e atualizações</title><style>body{background:#080d18;color:#eef4ff;font:15px Arial;padding:22px}.wrap{max-width:760px;margin:auto}.panel{background:#101d30;border:1px solid #344d70;border-radius:16px;padding:20px;margin:14px 0}input,textarea,select{width:100%;padding:12px;margin:7px 0 14px;background:#081322;color:white;border:1px solid #405776;border-radius:9px;box-sizing:border-box}button{background:#e4c46a;color:#111827;border:0;border-radius:9px;padding:12px 16px;font-weight:bold;cursor:pointer}.muted{color:#a9bad1}</style><main class="wrap"><a href="/admin" style="color:#e7c96d">← Administração</a><h1>Avisos e atualizações AERON</h1><section class="panel"><h2>Publicar atualização</h2><label>Plataforma</label><select id="platform"><option value="desktop">Computador / Web</option><option value="mobile">Telemóvel</option></select><label>Nova versão</label><input id="version" placeholder="Ex.: 1.2.0"><label>Alterações incluídas</label><textarea id="changes" rows="5" placeholder="Correções e novidades..."></textarea><label>Link de download opcional (HTTPS)</label><input id="download" placeholder="https://..."><button id="publish-release">Publicar atualização</button></section><section class="panel"><h2>Aviso afixado nas publicações</h2><input id="title" placeholder="Título do aviso"><textarea id="message" rows="5" placeholder="Mensagem para a comunidade"></textarea><button id="publish-notice">Publicar aviso afixado</button></section><p id="status" class="muted"></p></main><script>async function post(url,body){const r=await fetch(url,{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)});const d=await r.json();if(!r.ok)throw Error(d.error||d.msg||'Erro');return d}document.getElementById('publish-release').onclick=async()=>{const s=document.getElementById('status');try{const d=await post('/api/aeron/app-version',{platform:document.getElementById('platform').value,version:document.getElementById('version').value,changes:document.getElementById('changes').value,download_url:document.getElementById('download').value,mandatory:false});s.textContent='Atualização '+d.version+' publicada.'}catch(e){s.textContent=e.message}};document.getElementById('publish-notice').onclick=async()=>{const s=document.getElementById('status');try{await post('/api/aeron/announcements',{title:document.getElementById('title').value,message:document.getElementById('message').value,pinned:true});s.textContent='Aviso afixado publicado.'}catch(e){s.textContent=e.message}};</script></html>""")

@app.route("/api/aeron/update-check", methods=["GET"])
def aeron_update_check():
    platform = str(request.args.get("platform") or "desktop").lower()
    current = str(request.args.get("current") or os.environ.get("AERON_APP_VERSION", "1.0.0"))[:40]
    if platform not in ("desktop", "mobile"): return _aeron_auto_json_error("Plataforma inválida.")
    release = AeronAppRelease.query.filter_by(platform=platform, active=True).order_by(AeronAppRelease.created_at.desc()).first()
    if not release: return jsonify(status="ok", available=False, current=current)
    def version_tuple(value):
        return tuple(int(x) if x.isdigit() else 0 for x in re.findall(r"\d+", str(value)))
    newer = version_tuple(release.version) > version_tuple(current)
    return jsonify(status="ok", available=True, has_update=newer, current=current,
                   version=release.version, changes=release.changes,
                   download_url=release.download_url, mandatory=release.mandatory)

@app.after_request
def aeron_inject_global_notice_and_update(response):
    try:
        if (response.status_code == 200 and response.mimetype == "text/html"
                and not request.path.startswith(("/admin", "/onboarding", "/share-aeron", "/groups/", "/voice-rooms"))):
            html = response.get_data(as_text=True)
            if "</body>" in html and "aeron-global-update-check" not in html:
                current = str(os.environ.get("AERON_APP_VERSION", "1.0.0"))
                script = r'''<style>#aeron-pinned-notice{margin:14px auto;max-width:900px;padding:16px 20px;border:1px solid #c9a84f;border-left:5px solid #e4c46a;border-radius:14px;background:linear-gradient(120deg,#17263b,#101827);color:#f5edcf;box-shadow:0 8px 25px #0005}#aeron-pinned-notice small{color:#cbbd91}#aeron-update-modal{position:fixed;inset:0;z-index:999999;background:#030712d9;display:none;place-items:center;padding:20px}#aeron-update-modal>div{max-width:520px;width:100%;background:#101d30;border:1px solid #c9a84f;border-radius:18px;padding:24px;color:#eef4ff;font:15px Arial}#aeron-update-modal button{padding:12px 16px;border:0;border-radius:9px;background:#e4c46a;font-weight:bold;cursor:pointer}</style><div id="aeron-update-modal"><div><h2>🚀 Nova atualização AERON</h2><p id="aeron-update-version"></p><pre id="aeron-update-changes" style="white-space:pre-wrap;color:#b9c8dc"></pre><button id="aeron-update-now">Atualizar e reiniciar</button><button id="aeron-update-later" style="background:#2b405e;color:white;margin-left:8px">Mais tarde</button></div></div><script id="aeron-global-update-check">(function(){const version=localStorage.getItem('aeron_client_version')||__AERON_VERSION__;fetch('/api/aeron/onboarding/status',{credentials:'same-origin'}).then(r=>r.ok?r.json():null).then(d=>{if(d&&d.required&&location.pathname!='/onboarding/referral')location.replace('/onboarding/referral')}).catch(()=>{});fetch('/mobile/me',{credentials:'same-origin'}).then(r=>{if(!r.ok||document.getElementById('aeron-quick-menu'))return;if(!['/desktop/home','/mobile/home'].includes(location.pathname))return;const wrap=document.createElement('div');wrap.id='aeron-quick-menu';wrap.style.cssText='position:fixed;top:134px;right:154px;z-index:99990;font:14px Arial';const b=document.createElement('button');b.textContent='⋯';b.title='Menu AERON';b.style.cssText='width:42px;height:42px;border-radius:12px;border:1px solid #b99a4e;background:#101d30;color:#e7c96d;font-size:27px;line-height:1;cursor:pointer';const m=document.createElement('div');m.style.cssText='display:none;position:absolute;right:0;top:48px;min-width:190px;background:#101d30;border:1px solid #405776;border-radius:12px;padding:8px;box-shadow:0 12px 30px #0008';[['Partilhar site AERON','/share-aeron'],['Salas de voz','/voice-rooms'],['Convites de grupos','/group-invites']].forEach(x=>{const a=document.createElement('a');a.href=x[1];a.textContent=x[0];a.style.cssText='display:block;padding:10px;color:#eef4ff;text-decoration:none;border-radius:8px';m.append(a)});b.onclick=()=>m.style.display=m.style.display==='block'?'none':'block';wrap.append(b,m);document.body.append(wrap)}).catch(()=>{});async function check(){try{const r=await fetch('/api/aeron/announcements',{credentials:'same-origin'});if(r.ok){const d=await r.json();const a=(d.announcements||[]).find(x=>x.pinned);if(a&&!document.getElementById('aeron-pinned-notice')){const box=document.createElement('section');box.id='aeron-pinned-notice';const h=document.createElement('strong');h.textContent='📢 '+a.title;const p=document.createElement('p');p.textContent=a.message;const sm=document.createElement('small');sm.textContent='Aviso oficial AERON';box.append(h,p,sm);const main=document.querySelector('main')||document.body;main.prepend(box)}}const u=await fetch('/api/aeron/update-check?platform=desktop&current='+encodeURIComponent(version),{credentials:'same-origin'});if(u.ok){const d=await u.json();if(d.has_update){document.getElementById('aeron-update-version').textContent='Versão '+d.version+' disponível.';document.getElementById('aeron-update-changes').textContent=d.changes||'Melhorias e correções.';document.getElementById('aeron-update-modal').style.display='grid';document.getElementById('aeron-update-now').onclick=()=>{localStorage.setItem('aeron_client_version',d.version);location.reload()};document.getElementById('aeron-update-later').onclick=()=>document.getElementById('aeron-update-modal').style.display='none'}}}catch(e){}}check();setInterval(check,120000)})();</script>'''.replace('__AERON_VERSION__', json.dumps(current))
                html = html.replace("</body>", script + "</body>")
                response.set_data(html)
                response.headers["Content-Length"] = str(len(response.get_data()))
    except Exception:
        app.logger.exception("Falha ao inserir aviso/atualização global AERON")
    return response

# =====================================================================
# FIM DA EXTENSÃO
# =====================================================================

# As novas tabelas devem existir antes de iniciar o servidor local ou Gunicorn.
try:
    with app.app_context():
        db.create_all()
except Exception:
    app.logger.exception("Falha ao criar tabelas AERON de chamadas privadas e boas-vindas.")

if __name__ == "__main__":
    with app.app_context():
        db.create_all()
        _aeron_migrate_message_columns()

    port = int(os.environ.get("PORT", 10000))
    app.run(host="0.0.0.0", port=port)


# Criar tabelas adicionais de boas-vindas e chamadas privadas sem apagar dados existentes.
try:
    with app.app_context():
        db.create_all()
except Exception:
    app.logger.exception("Falha ao criar tabelas de bots/chamadas privadas AERON.")
