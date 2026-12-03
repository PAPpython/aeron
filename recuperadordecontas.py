
from flask import (
    Flask,
    render_template,
    render_template_string,
    request,
    jsonify,
    send_from_directory,
    session,
    url_for,
    redirect,
)

from sqlalchemy import func, or_
from flask_sqlalchemy import SQLAlchemy
from flask_cors import CORS

from datetime import datetime, timedelta
from urllib.parse import urlparse

from authlib.integrations.flask_client import OAuth
from werkzeug.middleware.proxy_fix import ProxyFix

import os
import re
import time
import uuid
import json
import secrets
import threading
import hashlib
import hmac
import base64
import io

from collections import OrderedDict
from functools import wraps
from markupsafe import escape

from sqlalchemy import inspect, text


# ================= APP =================
app = Flask(__name__)
app.wsgi_app = ProxyFix(app.wsgi_app, x_proto=1, x_host=1)
CORS(app)

BASE_DIR = os.path.abspath(os.path.dirname(__file__))

# No Render, configura AERON_UPLOAD_FOLDER para a pasta de um Persistent Disk,
# por exemplo: /var/data/uploads. Sem essa variável mantém o caminho antigo.
UPLOAD_FOLDER = os.path.abspath(
    os.environ.get("AERON_UPLOAD_FOLDER", os.path.join(BASE_DIR, "uploads"))
)
app.config["UPLOAD_FOLDER"] = UPLOAD_FOLDER

# Criar as pastas de uploads necessárias.
os.makedirs(os.path.join(UPLOAD_FOLDER, "fotos"), exist_ok=True)
os.makedirs(os.path.join(UPLOAD_FOLDER, "aeron_auto"), exist_ok=True)
os.makedirs(os.path.join(UPLOAD_FOLDER, "messages"), exist_ok=True)
app.config["MAX_CONTENT_LENGTH"] = int(os.environ.get("AERON_MAX_UPLOAD_BYTES", 20 * 1024 * 1024))

google_login_state = {
    "logged": False,
    "exists": False,
    "id": None,
    "email": None,
    "username": None,
    "picture": None,
    "google_name": None,
    "session_token": None
}

ADMIN_ACTIONS = {

    "ban": "Ban",

    "unban": "Desbloqueio",

    "warning": "Aviso",

    "suspension": "Suspensão",

    "report_resolved": "Denúncia resolvida",

    "post_removed": "Post removido",

    "comment_removed": "Comentário removido",

    "ticket_resolved": "Ticket resolvido",
    "ticket_reopened": "Ticket reaberto",

    "promote": "Administrador promovido",

    "demote": "Administrador despromovido",

    "user_unblocked": "Utilizador desbloqueado",

}

# ================= SERVIR AVATARES =================
@app.route("/avatar/<path:filename>")
def servir_avatar(filename):

    base_dir = os.path.dirname(os.path.abspath(__file__))
    pasta = os.path.join(base_dir, "static", "avatars")

    print("A SERVIR AVATAR:", filename)
    print("PASTA:", pasta)

    # Evitar caminhos inválidos
    filename = os.path.basename(filename)

    # Tentar primeiro o nome original
    caminho = os.path.join(pasta, filename)

    if os.path.isfile(caminho):
        return send_from_directory(pasta, filename)

    # Se não tiver extensão, experimentar formatos comuns
    if not os.path.splitext(filename)[1]:

        for extensao in (".png", ".jpg", ".jpeg", ".webp"):

            nome_com_extensao = filename + extensao

            caminho = os.path.join(
                pasta,
                nome_com_extensao
            )

            if os.path.isfile(caminho):
                return send_from_directory(
                    pasta,
                    nome_com_extensao
                )

    return jsonify({
        "error": "Avatar não encontrado",
        "filename": filename
    }), 404
    
# ================= CONFIG =================

# Em produção, define SECRET_KEY nas variáveis de ambiente do servidor.
# O fallback aleatório evita uma chave fixa e previsível em desenvolvimento.
app.config["SECRET_KEY"] = os.environ.get("SECRET_KEY") or secrets.token_hex(32)
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
app.config["SESSION_COOKIE_SECURE"] = os.environ.get("FLASK_HTTPS", "1") == "1"

DATABASE_URL = os.environ.get("DATABASE_URL")

if DATABASE_URL:
    if DATABASE_URL.startswith("postgres://"):
        DATABASE_URL = DATABASE_URL.replace(
            "postgres://",
            "postgresql://",
            1
        )

    app.config["SQLALCHEMY_DATABASE_URI"] = DATABASE_URL

else:
    # Base de dados local para desenvolvimento no PyCharm
    app.config["SQLALCHEMY_DATABASE_URI"] = (
        "sqlite:///" + os.path.join(BASE_DIR, "users.db")
    )

app.config["SQLALCHEMY_TRACK_MODIFICATIONS"] = False

# ================= DB =================
db = SQLAlchemy(app)

class LoginThrottle(db.Model):
    """Contador persistente partilhado pelo site e pelo cliente Tkinter."""
    __tablename__ = "login_throttle"
    id = db.Column(db.Integer, primary_key=True)
    throttle_key = db.Column(db.String(128), unique=True, nullable=False, index=True)
    failures = db.Column(db.Integer, nullable=False, default=0)
    window_started = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    locked_until = db.Column(db.DateTime, nullable=True)
    updated_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

LOGIN_MAX_FAILURES = 5
LOGIN_WINDOW = timedelta(minutes=15)
LOGIN_LOCK_TIME = timedelta(minutes=15)

def _login_throttle_keys(identifier):
    ip = (request.remote_addr or "unknown").strip()
    # Guardar apenas hashes dos identificadores/IPs na tabela de segurança.
    ident_hash = hashlib.sha256((identifier or "unknown").strip().lower().encode()).hexdigest()
    ip_hash = hashlib.sha256(ip.encode()).hexdigest()
    return ("account:" + ident_hash, "ip:" + ip_hash)

def _login_is_locked(identifier):
    now = datetime.utcnow()
    for key in _login_throttle_keys(identifier):
        row = LoginThrottle.query.filter_by(throttle_key=key).first()
        if row and row.locked_until and row.locked_until > now:
            seconds = max(1, int((row.locked_until-now).total_seconds()))
            return seconds
    return 0

def _login_failure(identifier):
    now = datetime.utcnow()
    for key in _login_throttle_keys(identifier):
        row = LoginThrottle.query.filter_by(throttle_key=key).first()
        if row is None:
            row = LoginThrottle(throttle_key=key, failures=0, window_started=now)
            db.session.add(row)
        if not row.window_started or now-row.window_started > LOGIN_WINDOW:
            row.failures = 0
            row.window_started = now
            row.locked_until = None
        row.failures = int(row.failures or 0) + 1
        row.updated_at = now
        limite = LOGIN_MAX_FAILURES if key.startswith("account:") else 20
        if row.failures >= limite:
            row.locked_until = now + LOGIN_LOCK_TIME
    db.session.commit()
    app.logger.warning("Tentativa de login inválida registada para identificador protegido")

def _login_success(identifier):
    for key in _login_throttle_keys(identifier):
        LoginThrottle.query.filter_by(throttle_key=key).delete(synchronize_session=False)
    db.session.commit()

oauth = OAuth(app)

google = oauth.register(
    name="google",
    client_id=os.environ.get("GOOGLE_CLIENT_ID"),
    client_secret=os.environ.get("GOOGLE_CLIENT_SECRET"),
    server_metadata_url="https://accounts.google.com/.well-known/openid-configuration",
    client_kwargs={
        "scope": "openid email profile"
    }
)
# ================= MODELO USER =================
class User(db.Model):
    __tablename__ = "users"

    id = db.Column(db.Integer, primary_key=True)

    # ================= CONTA =================

    username = db.Column(
        db.String(80),
        unique=True
    )

    email = db.Column(
        db.String(120),
        unique=True
    )

    password = db.Column(
        db.String(255)
    )

    provider = db.Column(
        db.String(20),
        default="local"
    )

    google_token = db.Column(
        db.String(64),
        unique=True
    )

    google_name = db.Column(
        db.String(120)
    )

    google_picture = db.Column(
        db.String(300)
    )

    is_google_pending = db.Column(
        db.Boolean,
        default=False
    )

    remember_me = db.Column(
        db.Boolean,
        default=False,
        nullable=False
    )
    
    mostrar_jpublicamente = db.Column(
        db.Boolean,
        nullable=False,
        default=True,
        server_default=db.true()
    )


    # ================= PERFIL =================

    nome = db.Column(
        db.String(120),
        nullable=True
    )

    bio = db.Column(
        db.String(175),
        nullable=True
    )

    avatar = db.Column(
        db.String(50),
        nullable=True
    )

    banner = db.Column(
        db.String(255),
        nullable=True
    )

    avatares_comprados = db.Column(
        db.Text,
        default="[]"
    )

    banners_comprados = db.Column(
        db.Text,
        default="[]"
    )


    # ================= PRIVACIDADE =================

    mostrar_publicamente = db.Column(
        db.Boolean,
        default=True
    )

    mostrar_nome = db.Column(
        db.Boolean,
        default=True
    )

    perfil_privado = db.Column(
        db.Boolean,
        default=False
    )

    mostrar_email = db.Column(
        db.Boolean,
        default=False
    )


    # ================= SEGURANÇA =================

    password_changed = db.Column(
        db.DateTime
    )


    # ================= RECUPERAÇÃO =================

    email_recuperacao = db.Column(
        db.String(120),
        nullable=True
    )

    perguntas_recuperacao = db.Column(
        db.Text,
        nullable=True
    )

    recovery_token = db.Column(
        db.String(64),
        nullable=True
    )

    # Novo email de recuperação enquanto aguarda confirmação
    pending_recovery_email = db.Column(
        db.String(120),
        nullable=True
    )

    # Token enviado no email de confirmação
    pending_recovery_token = db.Column(
        db.String(64),
        nullable=True
    )

    # pending / verified / rejected
    recovery_email_status = db.Column(
        db.String(20),
        default="pending",
        nullable=True
    )


    # ================= ESTADO DA CONTA =================

    ativo = db.Column(
        db.Boolean,
        default=True
    )

    apagado = db.Column(
        db.Boolean,
        default=False
    )

    desativado_em = db.Column(
        db.DateTime,
        nullable=True
    )

    reactivation_code = db.Column(
        db.String(32),
        nullable=True
    )


    # ================= MODERAÇÃO =================

    role = db.Column(
        db.String(20),
        default="user"
    )

    banido = db.Column(
        db.Boolean,
        default=False
    )

    ban_reason = db.Column(
        db.String(255),
        nullable=True
    )

    suspenso_ate = db.Column(
        db.DateTime,
        nullable=True
    )

    bloqueado = db.Column(
        db.Boolean,
        default=False
    )

    bloqueado_ate = db.Column(
        db.DateTime,
        nullable=True
    )

    apagado_por_admin = db.Column(
        db.Boolean,
        default=False
    )

    avisos = db.Column(
        db.Integer,
        default=0
    )

    warn_count = db.Column(
        db.Integer,
        default=0
    )

    warning_count = db.Column(
        db.Integer,
        default=0
    )

    email_banido = db.Column(
        db.Boolean,
        default=False
    )


    # ================= IA =================

    ia_banido = db.Column(
        db.Boolean,
        default=False
    )

    ia_ban_reason = db.Column(
        db.String(255),
        nullable=True
    )

    ia_suspenso_ate = db.Column(
        db.DateTime,
        nullable=True
    )

    ultima_punicao_ia = db.Column(
        db.DateTime,
        nullable=True
    )


    # ================= ECONOMIA =================

    moedas = db.Column(
        db.Integer,
        default=0
    )

    ultima_recompensa_post = db.Column(
        db.DateTime,
        nullable=True
    )


    # ================= ATIVIDADE =================

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )

    last_login = db.Column(
        db.DateTime,
        nullable=True
    )

    last_profile_update = db.Column(
        db.DateTime,
        nullable=True
    )

    email_changed = db.Column(
        db.DateTime,
        nullable=True
    )


    # ================= EMAIL PRINCIPAL =================

    email_verified = db.Column(
        db.Boolean,
        default=True
    )

    pending_email = db.Column(
        db.String(120),
        nullable=True
    )

    pending_email_status = db.Column(
        db.String(20),
        default=None,
        nullable=True
    )
    
    # pending / verified / rejected
    email_status = db.Column(
        db.String(20),
        default="verified",
        nullable=True
    )

    pending_email_token = db.Column(
        db.String(64),
        nullable=True
    )
    
    needs_verification_email = db.Column(
        db.Boolean,
        default=False
    )
    
from datetime import datetime

class PostImage(db.Model):

    __tablename__ = "post_images"

    id = db.Column(
        db.Integer,
        primary_key=True
    )

    post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id"),
        nullable=False
    )

    caminho = db.Column(
        db.String(500),
        nullable=False
    )



# ==========================================
# HASHTAGS DAS PUBLICAÇÕES
# ==========================================
class PostHashtag(db.Model):
    __tablename__ = "post_hashtags"

    id = db.Column(db.Integer, primary_key=True)
    post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id", ondelete="CASCADE"),
        nullable=False,
        index=True
    )
    hashtag = db.Column(db.String(100), nullable=False)

    __table_args__ = (
        db.UniqueConstraint(
            "post_id", "hashtag",
            name="uq_post_hashtag"
        ),
    )


# ==========================================
# LINKS DAS PUBLICAÇÕES
# ==========================================
class PostLink(db.Model):
    __tablename__ = "post_links"

    id = db.Column(db.Integer, primary_key=True)
    post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id", ondelete="CASCADE"),
        nullable=False,
        index=True
    )
    url = db.Column(db.String(2048), nullable=False)


# ==========================================
# MENÇÕES NAS PUBLICAÇÕES
# ==========================================
class PostMention(db.Model):
    __tablename__ = "post_mentions"

    id = db.Column(db.Integer, primary_key=True)
    post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id", ondelete="CASCADE"),
        nullable=False,
        index=True
    )
    mentioned_user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False,
        index=True
    )
    username = db.Column(db.String(80), nullable=False)

    __table_args__ = (
        db.UniqueConstraint(
            "post_id", "mentioned_user_id",
            name="uq_post_mention"
        ),
    )


# ============================================================
# MENSAGENS OCULTADAS PARA UM UTILIZADOR
# ============================================================

class MessageHidden(db.Model):
    __tablename__ = "message_hidden"

    id = db.Column(db.Integer, primary_key=True)

    message_id = db.Column(
        db.String,
        db.ForeignKey("messages.id", ondelete="CASCADE"),
        nullable=False,
        index=True
    )

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id", ondelete="CASCADE"),
        nullable=False,
        index=True
    )

    created_at = db.Column(
        db.DateTime,
        nullable=False,
        default=datetime.utcnow
    )

    __table_args__ = (
        db.UniqueConstraint(
            "message_id",
            "user_id",
            name="uq_message_hidden_user"
        ),
    )


# ============================================================
# MENSAGENS APAGADAS PARA TODOS
# ============================================================

class MessageDeletedForEveryone(db.Model):
    __tablename__ = "message_deleted_for_everyone"

    id = db.Column(db.Integer, primary_key=True)

    message_id = db.Column(
        db.String,
        db.ForeignKey("messages.id", ondelete="CASCADE"),
        nullable=False,
        unique=True,
        index=True
    )

    deleted_by_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    deleted_at = db.Column(
        db.DateTime,
        nullable=False,
        default=datetime.utcnow
    )


# ============================================================
# REAÇÕES ÀS MENSAGENS
# ============================================================

class MessageReaction(db.Model):
    __tablename__ = "message_reactions"

    id = db.Column(db.Integer, primary_key=True)

    message_id = db.Column(
        db.String,
        db.ForeignKey("messages.id", ondelete="CASCADE"),
        nullable=False,
        index=True
    )

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id", ondelete="CASCADE"),
        nullable=False,
        index=True
    )

    emoji = db.Column(
        db.String(16),
        nullable=False
    )

    created_at = db.Column(
        db.DateTime,
        nullable=False,
        default=datetime.utcnow
    )

    __table_args__ = (
        db.UniqueConstraint(
            "message_id",
            "user_id",
            name="uq_message_reaction_user"
        ),
    )


# ================= QR LOGIN =================

class QRLoginRequest(db.Model):
    __tablename__ = "qr_login_requests"

    id = db.Column(
        db.String(36),
        primary_key=True
    )

    # Hash do código secreto incluído no QR
    token_hash = db.Column(
        db.String(64),
        nullable=False,
        unique=True
    )

    # Segredo que permite ao computador consultar o pedido
    poll_token_hash = db.Column(
        db.String(64),
        nullable=False
    )

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=True
    )

    status = db.Column(
        db.String(20),
        default="pending",
        nullable=False
    )

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )

    expires_at = db.Column(
        db.DateTime,
        nullable=False
    )

    approved_at = db.Column(
        db.DateTime,
        nullable=True
    )

    used_at = db.Column(
        db.DateTime,
        nullable=True
    )

    
class AdminAction(db.Model):

    __tablename__ = "admin_actions"

    id = db.Column(
        db.Integer,
        primary_key=True
    )

    admin_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False,
        index=True
    )

    action = db.Column(
        db.String(50),
        nullable=False,
        index=True
    )

    target_type = db.Column(
        db.String(50),
        nullable=True
    )

    target_id = db.Column(
        db.String(100),
        nullable=True
    )

    description = db.Column(
        db.Text,
        nullable=True
    )

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow,
        nullable=False,
        index=True
    )

    admin = db.relationship(
        "User",
        foreign_keys=[admin_id]
    )


class MessageBlock(db.Model):
    __tablename__ = "message_blocks"

    id = db.Column(
        db.Integer,
        primary_key=True
    )

    blocker_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False,
        index=True
    )

    blocked_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False,
        index=True
    )

    created_at = db.Column(
        db.DateTime,
        nullable=False,
        default=datetime.utcnow
    )

    __table_args__ = (
        db.UniqueConstraint(
            "blocker_id",
            "blocked_id",
            name="uq_message_block_pair"
        ),
        db.CheckConstraint(
            "blocker_id != blocked_id",
            name="ck_message_block_not_self"
        ),
    )

class MessageReport(db.Model):
    __tablename__ = "message_reports"

    id = db.Column(db.Integer, primary_key=True)

    reporter_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False,
        index=True
    )

    reported_user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False,
        index=True
    )

    reason = db.Column(db.Text, nullable=False)
    context = db.Column(db.Text, nullable=True)

    status = db.Column(
        db.String(20),
        nullable=False,
        default="pending"
    )

    created_at = db.Column(
        db.DateTime,
        nullable=False,
        default=datetime.utcnow
    )


class Report(db.Model):

    __tablename__ = "reports"

    id = db.Column(
        db.Integer,
        primary_key=True
    )

    reporter_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    reported_user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=True
    )

    post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id"),
        nullable=True
    )

    comment_id = db.Column(
        db.Integer,
        nullable=True
    )

    motivo = db.Column(
        db.String(300),
        nullable=False
    )

    descricao = db.Column(
        db.Text,
        nullable=True
    )

    estado = db.Column(
        db.String(30),
        default="pendente"
    )

    resolvido_por = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=True
    )

    resolvido_em = db.Column(
        db.DateTime,
        nullable=True
    )

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )
    
class PostFile(db.Model):
    __tablename__ = "post_files"

    id = db.Column(db.Integer, primary_key=True)

    post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id"),
        nullable=False
    )

    nome = db.Column(db.String(255))
    caminho = db.Column(db.String(500))

class PasswordHistory(db.Model):
    __tablename__ = "password_history"

    id = db.Column(db.Integer, primary_key=True)

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    password_hash = db.Column(
        db.String(255),
        nullable=False
    )

    changed_at = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )
    
class FollowRequest(db.Model):
    __tablename__ = "follow_requests"

    id = db.Column(db.Integer, primary_key=True)

    sender_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    receiver_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )

    status = db.Column(
        db.String(20),
        default="pending"
    )

class UserSession(db.Model):

    __tablename__ = "user_sessions"

    id = db.Column(
        db.Integer,
        primary_key=True
    )

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    session_token = db.Column(
        db.String(128),
        unique=True,
        nullable=False
    )

    platform = db.Column(
        db.String(50),
        default="Tkinter"
    )

    ip_address = db.Column(
        db.String(100)
    )

    location = db.Column(
        db.String(150),
        default="Desconhecida"
    )

    remember_me = db.Column(
        db.Boolean,
        default=False
    )

    active = db.Column(
        db.Boolean,
        default=True
    )

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )

    terminated_at = db.Column(
        db.DateTime
    )

class AccountActivity(db.Model):

    __tablename__ = "account_activity"

    id = db.Column(
        db.Integer,
        primary_key=True
    )

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    # Admin que fez a alteração (opcional)
    admin_id = db.Column(
        db.Integer,
        nullable=True
    )

    # login
    # email
    # password
    # recovery_email
    # recovery_questions
    # ban
    # etc...
    activity_type = db.Column(
        db.String(60)
    )

    # Texto mostrado ao utilizador
    description = db.Column(
        db.Text
    )

    old_value = db.Column(
        db.Text,
        nullable=True
    )

    new_value = db.Column(
        db.Text,
        nullable=True
    )

    # user
    # admin
    origem = db.Column(
        db.String(20),
        default="user"
    )

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )
class AdminActivity(db.Model):

    __tablename__ = "admin_activity"

    id = db.Column(
        db.Integer,
        primary_key=True
    )

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    admin_name = db.Column(
        db.String(120)
    )

    ticket_id = db.Column(
        db.Integer,
        nullable=True
    )

    action = db.Column(
        db.String(120)
    )

    old_value = db.Column(
        db.Text,
        nullable=True
    )

    new_value = db.Column(
        db.Text,
        nullable=True
    )

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )

class PendingEmailChange(db.Model):

    __tablename__ = "pending_email_changes"

    id = db.Column(
        db.Integer,
        primary_key=True
    )

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    old_email = db.Column(
        db.String(120)
    )

    new_email = db.Column(
        db.String(120)
    )

    token = db.Column(
        db.String(64),
        unique=True
    )

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )

    verified = db.Column(
        db.Boolean,
        default=False
    )

    cancelled = db.Column(
        db.Boolean,
        default=False
    )
    
class Post(db.Model):

    __tablename__ = "posts"


    id = db.Column(
        db.String,
        primary_key=True
    )


    autor_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )


    texto = db.Column(
        db.Text,
        nullable=True
    )

    # NOVO CAMPO
    formatacao = db.Column(
        db.Text,
        nullable=True
    )


    imagem = db.Column(
        db.String(500),
        nullable=True
    )


    original_post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id"),
        nullable=True
    )


    data = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )

class Comment(db.Model):
    __tablename__ = "comments"

    id = db.Column(db.String, primary_key=True)

    post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id", ondelete="CASCADE"),
        nullable=False
    )

    autor_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    texto = db.Column(db.Text, nullable=False)

    # 🔥 FALTAVA ISTO
    imagem = db.Column(db.String)

    parent_id = db.Column(
        db.String,
        db.ForeignKey("comments.id")
    )

    data = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )

class Ticket(db.Model):
    __tablename__ = "tickets"

    id = db.Column(db.Integer, primary_key=True)

    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    admin_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=True)

    title = db.Column(db.String(200), nullable=False)
    priority = db.Column(db.String(30), default="normal")
    status = db.Column(db.String(20), default="open")

    rating = db.Column(db.Integer, nullable=True)
    # Momento exato em que o utilizador submeteu a avaliação.
    # Permite filtrar avaliações por mês sem inferir a data a partir de updated_at.
    rating_at = db.Column(db.DateTime, nullable=True, index=True)

    close_pending = db.Column(db.Boolean, default=False)
    close_requested_by = db.Column(db.String(20), nullable=True)
    created_at = db.Column(db.DateTime, default=datetime.utcnow)
    updated_at = db.Column(db.DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

class TicketMessage(db.Model):
    __tablename__ = "ticket_messages"

    id = db.Column(db.Integer, primary_key=True)

    ticket_id = db.Column(db.Integer, db.ForeignKey("tickets.id"), nullable=False)

    sender = db.Column(db.String(20), nullable=False)
    message = db.Column(db.Text, nullable=False)
    created_at = db.Column(db.DateTime, default=datetime.utcnow)

class Like(db.Model):
    __tablename__ = "likes"

    id = db.Column(db.String, primary_key=True)
    post_id = db.Column(db.String, db.ForeignKey("posts.id", ondelete="CASCADE"))
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"))
    # Compatibilidade: os gostos antigos passam a ser a reação 👍.
    emoji = db.Column(db.String(16), nullable=False, default="👍")


class CommentLike(db.Model):
    __tablename__ = "comment_likes"

    id = db.Column(db.String, primary_key=True)
    comment_id = db.Column(db.String, db.ForeignKey("comments.id", ondelete="CASCADE"))
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"))


class Follow(db.Model):
    __tablename__ = "follows"

    id = db.Column(
        db.Integer,
        primary_key=True,
        autoincrement=True
    )

    follower_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    followed_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )



class MessageConversation(db.Model):
    __tablename__ = "message_conversations"

    id = db.Column(db.Integer, primary_key=True)

    user1_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    user2_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    requested_by_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    status = db.Column(
        db.String(20),
        nullable=False,
        default="pending"
    )

    created_at = db.Column(
        db.DateTime,
        default=datetime.utcnow,
        nullable=False
    )

    accepted_at = db.Column(
        db.DateTime,
        nullable=True
    )

    __table_args__ = (
        db.UniqueConstraint(
            "user1_id",
            "user2_id",
            name="uq_message_conversation_pair"
        ),
    )


class Block(db.Model):
    __tablename__ = "blocks"

    id = db.Column(db.String, primary_key=True)
    blocker_id = db.Column(db.Integer, db.ForeignKey("users.id"))
    blocked_id = db.Column(db.Integer, db.ForeignKey("users.id"))


class Notification(db.Model):
    __tablename__ = "notifications"

    id = db.Column(
        db.String,
        primary_key=True
    )

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False,
        index=True
    )

    tipo = db.Column(
        db.String(50),
        nullable=False,
        index=True
    )

    origem_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=True,
        index=True
    )

    post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id"),
        nullable=True
    )

    comment_id = db.Column(
        db.String,
        db.ForeignKey("comments.id"),
        nullable=True
    )

    # Mensagem personalizada opcional
    mensagem = db.Column(
        db.String(500),
        nullable=True
    )

    # Estado de leitura
    lida = db.Column(
        db.Boolean,
        nullable=False,
        default=False,
        index=True
    )

    # Data de criação
    data = db.Column(
        db.DateTime,
        nullable=False,
        default=datetime.utcnow,
        index=True
    )


# ============================================================
# SISTEMA CENTRAL DE NOTIFICAÇÕES AERON
# ============================================================

def criar_notificacao(
    user_id,
    tipo,
    origem_id=None,
    mensagem=None,
    post_id=None,
    comment_id=None
):
    """
    Cria uma notificação para um utilizador.
    A gravação é feita pela transação da base de dados
    que chamou esta função.
    """

    try:
        # Validar destinatário
        if user_id is None:
            return None

        destinatario_id = int(user_id)

        # Não notificar o próprio utilizador sobre a sua ação
        if origem_id is not None and int(origem_id) == destinatario_id:
            return None

        # Confirmar que o destinatário existe
        destinatario = db.session.get(User, destinatario_id)

        if destinatario is None:
            return None

        notificacao = Notification(
            id=uuid.uuid4().hex,
            user_id=destinatario_id,
            tipo=str(tipo)[:50],
            origem_id=int(origem_id) if origem_id is not None else None,
            mensagem=str(mensagem)[:500] if mensagem else None,
            post_id=str(post_id) if post_id is not None else None,
            comment_id=str(comment_id) if comment_id is not None else None,
            lida=False,
            data=datetime.utcnow()
        )

        db.session.add(notificacao)

        return notificacao

    except (TypeError, ValueError):
        app.logger.warning(
            "Dados inválidos ao criar uma notificação AERON."
        )
        return None


class MessageReply(db.Model):
    __tablename__ = "message_replies"

    id = db.Column(db.Integer, primary_key=True)

    message_id = db.Column(
        db.String,
        db.ForeignKey("messages.id", ondelete="CASCADE"),
        nullable=False,
        unique=True,
        index=True
    )

    reply_to_message_id = db.Column(
        db.String,
        db.ForeignKey("messages.id", ondelete="CASCADE"),
        nullable=False,
        index=True
    )

    created_at = db.Column(
        db.DateTime,
        nullable=False,
        default=datetime.utcnow
    )

class Message(db.Model):
    __tablename__ = "messages"

    id = db.Column(db.String, primary_key=True)
    from_user_id = db.Column(db.Integer, db.ForeignKey("users.id"))
    to_user_id = db.Column(db.Integer, db.ForeignKey("users.id"))
    texto = db.Column(db.Text)
    lida = db.Column(db.Boolean, default=False)
    data = db.Column(db.DateTime, default=datetime.utcnow)
    delivered_at = db.Column(db.DateTime, nullable=True)
    read_at = db.Column(db.DateTime, nullable=True)
    tipo = db.Column(db.String(20), nullable=False, default="text")
    media_url = db.Column(db.String(500), nullable=True)
    view_once = db.Column(db.Boolean, nullable=False, default=False)
    opened_at = db.Column(db.DateTime, nullable=True)


class DailyMission(db.Model):
    __tablename__ = "daily_missions"

    id = db.Column(db.Integer, primary_key=True)

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False,
        index=True
    )

    data = db.Column(
        db.Date,
        nullable=False
    )

    primeiro_post = db.Column(
        db.Boolean,
        nullable=False,
        default=False
    )

    compartilhar_5 = db.Column(
        db.Integer,
        nullable=False,
        default=0
    )

    seguiu_alguem = db.Column(
        db.Boolean,
        nullable=False,
        default=False
    )

    ganhou_seguidor = db.Column(
        db.Boolean,
        nullable=False,
        default=False
    )

    __table_args__ = (
        db.UniqueConstraint(
            "user_id",
            "data",
            name="uq_daily_mission_user_date"
        ),
    )



# ==========================================
# PUBLICAÇÕES CONTADAS NA MISSÃO DE PARTILHAS
# ==========================================
class DailyMissionShare(db.Model):
    __tablename__ = "daily_mission_shares"

    id = db.Column(db.Integer, primary_key=True)

    user_id = db.Column(
        db.Integer,
        db.ForeignKey("users.id"),
        nullable=False
    )

    data = db.Column(
        db.Date,
        nullable=False
    )

    post_id = db.Column(
        db.String,
        db.ForeignKey("posts.id"),
        nullable=False
    )

    __table_args__ = (
        db.UniqueConstraint(
            "user_id",
            "data",
            "post_id",
            name="uq_daily_mission_shared_post"
        ),
    )


class Share(db.Model):
    __tablename__ = "shares"

    id = db.Column(db.String, primary_key=True)
    post_id = db.Column(db.String, db.ForeignKey("posts.id"))
    from_user_id = db.Column(db.Integer, db.ForeignKey("users.id"))
    to_user_id = db.Column(db.Integer, db.ForeignKey("users.id"))


class ReportPost(db.Model):
    __tablename__ = "reports_posts"

    id = db.Column(db.String, primary_key=True)
    post_id = db.Column(db.String, db.ForeignKey("posts.id"))
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"))
    motivo = db.Column(db.Text)


class ReportUser(db.Model):
    __tablename__ = "reports_users"

    id = db.Column(db.String, primary_key=True)
    reported_user_id = db.Column(db.Integer, db.ForeignKey("users.id"))
    reporter_id = db.Column(db.Integer, db.ForeignKey("users.id"))
    motivo = db.Column(db.Text)

class GoogleLogin(db.Model):
    id = db.Column(db.Integer, primary_key=True)
    email = db.Column(db.String(120))
    username = db.Column(db.String(80))
    logged = db.Column(db.Boolean, default=False)
    created_at = db.Column(db.DateTime)
# ============================================================
# AERON — NOVAS ÁREAS AUTOMÓVEIS E PRIVACIDADE
# Extensão aditiva: não substitui nem remove modelos/rotas existentes.
# ============================================================

class GarageVehicle(db.Model):
    __tablename__ = "aeron_garage_vehicles"
    id = db.Column(db.Integer, primary_key=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    collection = db.Column(db.String(20), nullable=False, default="owned", index=True)  # owned / wishlist
    make = db.Column(db.String(80), nullable=False)
    model = db.Column(db.String(100), nullable=False)
    year = db.Column(db.Integer, nullable=True)
    version = db.Column(db.String(120), nullable=True)
    description = db.Column(db.Text, nullable=True)
    photo_url = db.Column(db.String(1000), nullable=True)
    photo_source_url = db.Column(db.String(1000), nullable=True)
    is_public = db.Column(db.Boolean, nullable=False, default=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    updated_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow, onupdate=datetime.utcnow)


class AutoClub(db.Model):
    __tablename__ = "aeron_auto_clubs"
    id = db.Column(db.Integer, primary_key=True)
    slug = db.Column(db.String(100), unique=True, nullable=False, index=True)
    name = db.Column(db.String(120), nullable=False)
    description = db.Column(db.Text, nullable=False, default="")
    category = db.Column(db.String(60), nullable=False, default="Automóvel")
    image_url = db.Column(db.String(1000), nullable=True)
    visibility = db.Column(db.String(20), nullable=False, default="public")
    owner_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)


class AutoClubMember(db.Model):
    __tablename__ = "aeron_auto_club_members"
    id = db.Column(db.Integer, primary_key=True)
    club_id = db.Column(db.Integer, db.ForeignKey("aeron_auto_clubs.id", ondelete="CASCADE"), nullable=False)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id", ondelete="CASCADE"), nullable=False)
    role = db.Column(db.String(20), nullable=False, default="member")
    joined_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    __table_args__ = (db.UniqueConstraint("club_id", "user_id", name="uq_aeron_club_member"),)


class AutoClubPost(db.Model):
    __tablename__ = "aeron_auto_club_posts"
    id = db.Column(db.Integer, primary_key=True)
    club_id = db.Column(db.Integer, db.ForeignKey("aeron_auto_clubs.id", ondelete="CASCADE"), nullable=False, index=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    body = db.Column(db.Text, nullable=False)
    image_url = db.Column(db.String(1000), nullable=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)


class AutoClubEvent(db.Model):
    __tablename__ = "aeron_auto_club_events"
    id = db.Column(db.Integer, primary_key=True)
    club_id = db.Column(db.Integer, db.ForeignKey("aeron_auto_clubs.id", ondelete="CASCADE"), nullable=False, index=True)
    creator_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    title = db.Column(db.String(160), nullable=False)
    description = db.Column(db.Text, nullable=True)
    location = db.Column(db.String(180), nullable=True)
    starts_at = db.Column(db.DateTime, nullable=False)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)


class MarketplaceListing(db.Model):
    __tablename__ = "aeron_marketplace_listings"
    id = db.Column(db.Integer, primary_key=True)
    seller_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    category = db.Column(db.String(40), nullable=False, index=True)
    title = db.Column(db.String(180), nullable=False)
    description = db.Column(db.Text, nullable=False)
    brand = db.Column(db.String(80), nullable=True, index=True)
    model = db.Column(db.String(100), nullable=True, index=True)
    year = db.Column(db.Integer, nullable=True, index=True)
    price = db.Column(db.Numeric(12, 2), nullable=False)
    condition = db.Column(db.String(30), nullable=False, default="Usado")
    location = db.Column(db.String(120), nullable=True)
    image_url = db.Column(db.String(1000), nullable=True)
    image_source_url = db.Column(db.String(1000), nullable=True)
    status = db.Column(db.String(20), nullable=False, default="active", index=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    updated_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow, onupdate=datetime.utcnow)


class MarketplaceFavorite(db.Model):
    __tablename__ = "aeron_marketplace_favorites"
    id = db.Column(db.Integer, primary_key=True)
    listing_id = db.Column(db.Integer, db.ForeignKey("aeron_marketplace_listings.id", ondelete="CASCADE"), nullable=False)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id", ondelete="CASCADE"), nullable=False)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    __table_args__ = (db.UniqueConstraint("listing_id", "user_id", name="uq_aeron_marketplace_favorite"),)


class PrivacyConsent(db.Model):
    __tablename__ = "aeron_privacy_consents"
    id = db.Column(db.Integer, primary_key=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=True, index=True)
    anonymous_key = db.Column(db.String(64), nullable=True, unique=True, index=True)
    terms_accepted = db.Column(db.Boolean, nullable=False, default=False)
    rules_accepted = db.Column(db.Boolean, nullable=False, default=False)
    necessary = db.Column(db.Boolean, nullable=False, default=True)
    functional = db.Column(db.Boolean, nullable=False, default=False)
    analytics = db.Column(db.Boolean, nullable=False, default=False)
    marketing = db.Column(db.Boolean, nullable=False, default=False)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    updated_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow, onupdate=datetime.utcnow)


class UserProfileExtra(db.Model):
    __tablename__ = "aeron_user_profile_extras"
    id = db.Column(db.Integer, primary_key=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id", ondelete="CASCADE"), nullable=False, unique=True)
    birthday = db.Column(db.Date, nullable=True)
    profession = db.Column(db.String(120), nullable=True)
    website = db.Column(db.String(500), nullable=True)
    interests = db.Column(db.Text, nullable=True)
    external_links_json = db.Column(db.Text, nullable=False, default="[]")
    professional_account = db.Column(db.Boolean, nullable=False, default=False)
    professional_category = db.Column(db.String(80), nullable=True)
    public_role = db.Column(db.String(30), nullable=True)
    activity_status = db.Column(db.String(30), nullable=True)
    custom_status = db.Column(db.String(120), nullable=True)
    vacation_until = db.Column(db.Date, nullable=True)
    updated_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow, onupdate=datetime.utcnow)



# ================= CRIAR TABELAS =================
with app.app_context():
    db.create_all()

# Migração compatível: acrescenta apenas a coluna de data da avaliação,
# preservando todos os tickets e avaliações já existentes.
with app.app_context():
    inspector = inspect(db.engine)
    if "tickets" in inspector.get_table_names():
        ticket_columns = {
            coluna["name"] for coluna in inspector.get_columns("tickets")
        }
        if "rating_at" not in ticket_columns:
            with db.engine.begin() as connection:
                connection.execute(
                    text("ALTER TABLE tickets ADD COLUMN rating_at TIMESTAMP")
                )


# Migração aditiva dos campos de perfil profissional/cargo público.
# Apenas acrescenta colunas; não elimina nem altera os dados existentes.
with app.app_context():
    inspector = inspect(db.engine)
    if "aeron_user_profile_extras" in inspector.get_table_names():
        cols = {c["name"] for c in inspector.get_columns("aeron_user_profile_extras")}
        additions = {
            "professional_account": "BOOLEAN NOT NULL DEFAULT FALSE",
            "professional_category": "VARCHAR(80)",
            "public_role": "VARCHAR(30)"
        }
        with db.engine.begin() as connection:
            for col, sql_type in additions.items():
                if col not in cols:
                    connection.execute(text(f"ALTER TABLE aeron_user_profile_extras ADD COLUMN {col} {sql_type}"))

# ============================================================
# ATUALIZAR TABELA DE NOTIFICAÇÕES
# ============================================================

from sqlalchemy import inspect, text

with app.app_context():
    inspector = inspect(db.engine)

    if "notifications" in inspector.get_table_names():
        colunas = [
            coluna["name"]
            for coluna in inspector.get_columns("notifications")
        ]

        if "mensagem" not in colunas:
            with db.engine.begin() as connection:
                connection.execute(
                    text(
                        "ALTER TABLE notifications "
                        "ADD COLUMN mensagem VARCHAR(500)"
                    )
                )

# ================= CONFIG CÓDIGOS =================
SIGN_SECRET = b"recuperacao-super-secreta"
CODE_EXPIRATION = 300  # 5 minutos

# ================= UTILS =================
def hash_password(p):
    return hashlib.sha256(p.encode()).hexdigest()

def generate_code(tipo):
    # 16 caracteres hex (compatível com o app)
    return os.urandom(16).hex()


def obter_sessao_autenticada():
    authorization = request.headers.get("Authorization", "")

    if not authorization.startswith("Bearer "):
        return None

    token = authorization[7:].strip()

    if not token:
        return None

    sessao = UserSession.query.filter_by(
        session_token=token,
        active=True
    ).first()

    if not sessao:
        return None

    user = User.query.get(sessao.user_id)

    if not user:
        return None

    if getattr(user, "apagado", False):
        return None

    if getattr(user, "banido", False):
        return None

    return user


# ==========================================
# AUXILIARES DAS MISSÕES DIÁRIAS
# ==========================================

from datetime import datetime


def obter_missoes_diarias(user_id, criar=True):
    """Obtém ou cria as missões do utilizador para hoje."""

    hoje = datetime.utcnow().date()

    missao = DailyMission.query.filter_by(
        user_id=user_id,
        data=hoje
    ).first()

    if missao is None and criar:
        missao = DailyMission(
            user_id=user_id,
            data=hoje,
            primeiro_post=False,
            compartilhar_5=0,
            seguiu_alguem=False,
            ganhou_seguidor=False
        )

        db.session.add(missao)
        db.session.flush()

    return missao


def concluir_primeiro_post(user_id):
    """Marca a missão do primeiro post como concluída."""

    user = db.session.get(User, user_id)

    if user is None:
        return False

    missao = obter_missoes_diarias(user_id)

    if missao is None:
        return False

    missao.primeiro_post = True

    # A recompensa de 500 moedas é atribuída
    # pela rota de publicação existente.
    return True


def registar_partilha(user_id):
    """Regista uma partilha válida e recompensa ao chegar a 5."""

    user = db.session.get(User, user_id)

    if user is None:
        return False

    missao = obter_missoes_diarias(user_id)

    if missao is None:
        return False

    atual = int(missao.compartilhar_5 or 0)

    # Não contar mais partilhas depois de concluir a missão.
    if atual >= 5:
        return False

    missao.compartilhar_5 = atual + 1

    # Atribuir 250 moedas apenas na quinta partilha.
    if missao.compartilhar_5 == 5:
        user.moedas = int(user.moedas or 0) + 250

    return True


def registar_seguimento(user_id):
    """Recompensa o utilizador por seguir alguém pela primeira vez no dia."""

    user = db.session.get(User, user_id)

    if user is None:
        return False

    missao = obter_missoes_diarias(user_id)

    if missao is None:
        return False

    if missao.seguiu_alguem:
        return False

    missao.seguiu_alguem = True
    user.moedas = int(user.moedas or 0) + 250

    return True


def registar_novo_seguidor(user_id):
    """Recompensa o utilizador por ganhar um seguidor no dia."""

    user = db.session.get(User, user_id)

    if user is None:
        return False

    missao = obter_missoes_diarias(user_id)

    if missao is None:
        return False

    if missao.ganhou_seguidor:
        return False

    missao.ganhou_seguidor = True
    user.moedas = int(user.moedas or 0) + 1000

    return True

def validate_code(token, tipo_esperado):
    if (
        not token
        or len(token) != 32
        or not all(c in "0123456789abcdef" for c in token.lower())
    ):
        return False, "Código inválido"

    return True, "OK"

def hash_resposta(resposta: str) -> str:
    return hashlib.sha256(resposta.strip().lower().encode()).hexdigest()

def registar_acao_admin(
    admin_id,
    action,
    target_type=None,
    target_id=None,
    description=None
):

    try:

        acao = AdminAction(
            admin_id=admin_id,
            action=action,
            target_type=target_type,
            target_id=str(target_id) if target_id is not None else None,
            description=description
        )

        db.session.add(acao)
        db.session.commit()

    except Exception as e:

        db.session.rollback()

        print(
            f"[ADMIN ACTION ERROR] {e}"
        )

def existe_bloqueio(a, b):
    return db.session.query(Block.id).filter(
        db.or_(
            db.and_(Block.blocker_id == a, Block.blocked_id == b),
            db.and_(Block.blocker_id == b, Block.blocked_id == a)
        )
    ).first() is not None

def adicionar_atividade(
        user_id,
        tipo,
        descricao,
        antigo="",
        novo="",
        origem="user",
        admin_id=None
):

    db.session.add(

        AccountActivity(

            user_id=user_id,

            admin_id=admin_id,

            activity_type=tipo,

            description=descricao,

            old_value=antigo,

            new_value=novo,

            origem=origem

        )

    )

    db.session.commit()
    
def is_admin(user_id):

    if not user_id:
        return False

    user = User.query.get(user_id)

    if not user:
        return False

    return user.id == 1 or user.role == "admin"

def admin_required(user_id):
    user = User.query.get(user_id)
    if not user or user.role != "admin":
        return False, jsonify(error="Sem permissão"), 403
    return True, user

def admin_ticket_required(func):
    @wraps(func)
    def wrapper(*args, **kwargs):
        user_id = session.get("user_id")

        if not user_id:
            return jsonify(error="Sessão inválida"), 401

        if not is_admin(user_id):
            return jsonify(error="Sem permissão"), 403

        return func(*args, **kwargs)

    return wrapper

# ============================================================
# FRIEND ZONE — FUNÇÕES AUXILIARES
# ============================================================

def friend_zone_user_json(user):
    return {
        "id": user.id,
        "username": getattr(user, "username", None),
        "nome": getattr(user, "nome", None),
        "apelido": getattr(user, "apelido", None),
        "avatar": getattr(user, "avatar", None)
    }


def friend_zone_bloqueados_ids(user_id):
    """
    Devolve os IDs de contas envolvidas num bloqueio
    com o utilizador indicado.
    """
    bloqueios = Block.query.filter(
        db.or_(
            Block.blocker_id == user_id,
            Block.blocked_id == user_id
        )
    ).all()

    ids = set()

    for bloqueio in bloqueios:
        ids.add(int(bloqueio.blocker_id))
        ids.add(int(bloqueio.blocked_id))

    ids.discard(int(user_id))
    return ids


# ================= ROTAS PÁGINAS =================
@app.route("/")
def home():
    # URL principal do site para computador: /?layout=desktop.
    if request.args.get("layout", "").lower() == "desktop":
        return redirect("/desktop")
    user_agent = (request.headers.get("User-Agent") or "").lower()
    mobile_device = any(token in user_agent for token in (
        "android", "iphone", "ipad", "ipod", "mobile", "windows phone"
    ))
    return redirect("/mobile/" if mobile_device else "/desktop")


@app.route("/layout=desktop")
def aeron_desktop_alias():
    # Alias para quem escreve o exemplo /layout=desktop como caminho.
    return redirect("/desktop")


@app.route("/site-original")
def site_original():
    # Mantém o antigo ecrã de entrada disponível sem o apagar.
    return render_template("index.html")

@app.route("/recover-password")
def recover_password():
    return render_template("recover_password.html")

@app.route("/recover-username")
def recover_username():
    return render_template("recover_username.html")


@app.route("/recuperacao")
@app.route("/account-recovery")
def pagina_recuperacao():
    """Página dedicada que encaminha para os dois fluxos originais."""
    html = r"""
    <!DOCTYPE html><html lang="pt"><head>
    <meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1">
    <meta name="theme-color" content="#080d18"><title>AERON | Recuperação de conta</title>
    <style>
      *{box-sizing:border-box;font-family:Arial,sans-serif}body{margin:0;min-height:100vh;background:radial-gradient(circle at top,#172554,#080d18 65%);color:#f8fafc;display:grid;place-items:center;padding:20px}
      .wrap{width:min(100%,460px);background:#111827;border:1px solid #263247;border-radius:22px;padding:30px;box-shadow:0 20px 60px #0009;text-align:center}
      .logo{margin-bottom:8px}.logo img{width:112px;height:112px;object-fit:contain;display:block;margin:0 auto}.sub{color:#94a3b8;font-size:13px;line-height:1.6;margin-bottom:24px}
      a{display:block;text-decoration:none;padding:15px;margin-top:12px;border-radius:12px;background:#d6b65b;color:#080d18;font-weight:800}a.secondary{background:#1e293b;color:#e2e8f0;border:1px solid #334155}
    </style></head><body><main class="wrap"><div class="logo"><img src="/static/LOGO/AERON.png" alt="Logótipo AERON"></div><h2>Recuperação de conta</h2><p class="sub">Escolhe o que precisas de recuperar. Os processos mantêm os mesmos passos e validações do site atual.</p>
    <a href="/recover-username">Recuperar nome de utilizador</a><a class="secondary" href="/recover-password">Recuperar palavra-passe</a>
    <a class="secondary" href="/">Voltar ao início</a></main></body></html>
    """
    return render_template_string(html)
    
# ================= API GERAR CÓDIGOS =================
@app.route("/api/generate-password-code", methods=["GET"])
def generate_password_code():
    token = generate_code("password")
    return jsonify(status="ok", token=token, expires=CODE_EXPIRATION)

@app.route("/api/generate-username-code", methods=["GET"])
def generate_username_code():
    token = generate_code("username")
    return jsonify(status="ok", token=token, expires=CODE_EXPIRATION)

# ================= API VALIDAR CÓDIGOS =================
@app.route("/api/validate-password-code", methods=["POST"])
def validate_password_code():
    data = request.get_json(silent=True) or {}
    code = (data.get("code") or "").strip()

    ok, msg = validate_code(code, "password")
    if not ok:
        return jsonify(status="error", msg=msg)

    return jsonify(status="ok")

@app.route("/api/validate-username-code", methods=["POST"])
def validate_username_code():
    data = request.get_json(silent=True) or {}
    code = (data.get("code") or "").strip()

    ok, msg = validate_code(code, "username")
    if not ok:
        return jsonify(status="error", msg=msg)

    return jsonify(status="ok")


# ================= API ALTERAR PASSWORD =================
@app.route("/api/change-password", methods=["POST"])
def change_password():

    data = request.get_json(silent=True) or {}

    email = (data.get("email") or "").strip().lower()
    old_password = data.get("old_password") or ""
    new_password = data.get("new_password") or ""

    # Validar os dados recebidos
    if not email or not old_password or not new_password:
        return jsonify(
            status="error",
            msg="Preenche o email, a palavra-passe antiga e a nova palavra-passe."
        ), 400

    if old_password == new_password:
        return jsonify(
            status="error",
            msg="A nova palavra-passe não pode ser igual à antiga."
        ), 400

    # Procurar o utilizador
    user = User.query.filter_by(email=email).first()

    if not user:
        return jsonify(
            status="error",
            msg="Email não encontrado."
        ), 404

    # Verificar se existe uma palavra-passe local
    if not user.password:
        return jsonify(
            status="error",
            msg="Esta conta não tem uma palavra-passe local definida."
        ), 400

    # Confirmar a palavra-passe antiga
    # Compatível com SHA-256 antigo e Argon2id
    if not verificar_hash_password(old_password, user.password):
        return jsonify(
            status="error",
            msg="A palavra-passe antiga está incorreta."
        ), 401

    # Obter o histórico de palavras-passe
    historico = PasswordHistory.query.filter_by(
        user_id=user.id
    ).all()

    # Impedir reutilização de palavras-passe anteriores
    for registo in historico:
        if verificar_hash_password(
            new_password,
            registo.password_hash
        ):
            return jsonify(
                status="error",
                msg="Já utilizaste esta palavra-passe anteriormente. Escolhe outra."
            ), 400

    # Guardar a palavra-passe atual no histórico
    registo_antigo = PasswordHistory(
        user_id=user.id,
        password_hash=user.password
    )

    db.session.add(registo_antigo)

    # Criar novo hash Argon2id
    user.password = hash_password(new_password)

    # Registar a data da alteração, se o campo existir
    if hasattr(user, "password_changed"):
        user.password_changed = datetime.utcnow()

    try:
        db.session.commit()

    except Exception:
        db.session.rollback()

        return jsonify(
            status="error",
            msg="Não foi possível alterar a palavra-passe. Tenta novamente."
        ), 500

    return jsonify(
        status="ok",
        msg="Palavra-passe alterada com sucesso."
    ), 200

# ================= API OBTER USERNAME =================
@app.route("/api/get-username-by-email", methods=["POST"])
def get_username_by_email():
    data = request.get_json(force=True)
    email = (data.get("email") or "").strip().lower()

    user = User.query.filter_by(email=email).first()
    if not user:
        return jsonify(status="error", msg="Email não encontrado")

    return jsonify(
        status="ok",
        username=user.username
    )
# ================= CHECK USERNAME =================
@app.route("/check-username", methods=["POST"])
def check_username():
    data = request.get_json(silent=True) or {}
    username = (data.get("username") or "").strip()

    if not username:
        return jsonify(exists=False)

    return jsonify(
        exists=User.query.filter_by(username=username).first() is not None
    )
# ================= CHECK EMAIL =================
@app.route("/check-email", methods=["POST"])
def check_email():
    data = request.get_json(silent=True) or {}
    email = (data.get("email") or "").strip()

    if not email:
        return jsonify(exists=False)

    return jsonify(
        exists=User.query.filter_by(email=email).first() is not None
    )
# ================= REGISTRAR =================
@app.route("/register", methods=["POST"])
def register():
    import secrets  # Garantir o import para gerar o token

    data = request.get_json(force=True)

    username = (data.get("username") or "").strip().lower()
    email = (data.get("email") or "").strip().lower()
    password = data.get("password")

    if not username or not email or not password:
        return jsonify(status="error", msg="Dados inválidos"), 400

    # 🚫 EMAIL PERMANENTEMENTE BANIDO
    banido_email = User.query.filter_by(
        email=email,
        email_banido=True
    ).first()

    if banido_email:
        return jsonify(
            status="error",
            msg="Este email foi permanentemente banido"
        ), 403

    # 🚫 USERNAME JÁ EXISTE
    if User.query.filter_by(username=username).first():
        return jsonify(
            status="error",
            msg="Username já existe"
        ), 409

    # 🚫 EMAIL JÁ EXISTE
    if User.query.filter_by(email=email).first():
        return jsonify(
            status="error",
            msg="Email já existe"
        ), 409

    # 🔥 GERAR O TOKEN DE ATIVAÇÃO PARA A CONTA NOVA
    token_inicial = secrets.token_hex(16)

    # ✅ CRIAR CONTA COM O REACTIVATION_CODE DEFINIDO
    user = User(
        username=username,
        email=email,
        password=hash_password(password),
        avatar="default",
        banner="bannerdefault",
        avatares_comprados=json.dumps([]),
        banners_comprados=json.dumps([]),
        role="user",  
        moedas=0,
        ativo=False,                        # Começa desativado até verificar
        reactivation_code=token_inicial     # 🔥 SALVA O TOKEN AQUI DESDE O INÍCIO!
    )

    if hasattr(user, "email_verificado"):
        user.email_verificado = False

    db.session.add(user)
    db.session.commit()
    
    # Se for o primeiro utilizador, torna-o admin
    if user.id == 1:
        user.role = "admin"
        db.session.commit()

    # 🔥 Retorna o token e username para o teu Tkinter conseguir montar o e-mail sem dar None!
    return jsonify(
        status="ok",
        token=token_inicial,
        username=user.username
    )


# ================= LOGIN =================

@app.route("/login", methods=["POST"])
def login():

    data = request.get_json(force=True) or {}

    identificador = (
        data.get("username") or ""
    ).strip().lower()

    password = data.get("password")

    valor_remember = data.get("remember_me", False)

    remember_me = (
        valor_remember is True
        or str(valor_remember).strip().lower()
        in ("true", "1", "yes", "on")
    )

    if not identificador or not password:
        return jsonify(status="error", msg="Dados de acesso inválidos"), 400

    bloqueio = _login_is_locked(identificador)
    if bloqueio:
        return jsonify(status="error", msg=f"Demasiadas tentativas. Tenta novamente dentro de {max(1, (bloqueio + 59)//60)} minuto(s).", retry_after=bloqueio), 429

    user = (
        User.query.filter_by(username=identificador).first()
        or User.query.filter_by(email=identificador).first()
        or User.query.filter_by(email_recuperacao=identificador).first()
    )

    if not user:
        _login_failure(identificador)
        return jsonify(status="error", msg="Utilizador não encontrado"), 404

    # ================= VERIFICAR PASSWORD =================

    password_valida = verificar_hash_password(
        password,
        user.password
    )

    if not password_valida:
        _login_failure(identificador)

        if password_ja_utilizada(user.id, password):
            return jsonify(
                status="error",
                msg=(
                    "Esta é uma palavra-passe antiga. "
                    "A tua palavra-passe atual é diferente."
                )
            ), 401

        return jsonify(status="error", msg="Palavra-passe incorreta."), 401

    # ================= ESTADO DA CONTA =================

    if user.apagado:
        return jsonify(
            status="error",
            msg="Essa conta foi apagada. Não é possível fazer login."
        ), 403

    if user.banido:
        return jsonify(
            status="error",
            msg="Conta banida"
        ), 403

    # Credenciais válidas: limpar contadores partilhados entre PC, telemóvel e Tkinter.
    _login_success(identificador)

    # ================= ATUALIZAR HASH ANTIGO =================

    if password_needs_update(user.password):
        user.password = hash_password(password)

        print(
            f"Password atualizada para Argon2id: "
            f"utilizador {user.id}"
        )

    # ================= ATIVIDADE =================

    user.last_login = datetime.utcnow()

    adicionar_atividade(
        user.id,
        "login",
        "Novo início de sessão",
        "",
        "",
        "user"
    )

    # ================= CRIAR SESSÃO =================

    session_token = secrets.token_hex(32)

    nova_sessao = UserSession(
        user_id=user.id,
        session_token=session_token,
        platform=data.get("platform", "Tkinter"),
        ip_address=request.remote_addr,
        location=data.get("location", "Desconhecida"),
        remember_me=remember_me,
        active=True
    )

    db.session.add(nova_sessao)

    # ================= GUARDAR ALTERAÇÕES =================

    try:
        db.session.commit()
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao guardar login e sessão.")

        return jsonify(
            status="error",
            msg="Não foi possível iniciar sessão. Tenta novamente."
        ), 500

    # ================= SESSÃO FLASK =================

    session.clear()

    session["user_id"] = user.id
    session["session_token"] = session_token
    session.permanent = remember_me

    # ================= RESPOSTA =================

    return jsonify(
        status="ok",
        id=user.id,
        username=user.username,
        email=user.email,
        avatar=user.avatar,
        banner=user.banner,
        moedas=user.moedas,
        role=user.role,
        session_token=session_token,
        remember_me=remember_me,

        avatares_comprados=json.loads(
            user.avatares_comprados or "[]"
        ),

        banners_comprados=json.loads(
            user.banners_comprados or "[]"
        )
    )


# ================= VERIFICAR HASH PASSWORD =================

import hashlib
import hmac

from argon2 import PasswordHasher
from argon2.exceptions import (
    VerifyMismatchError,
    VerificationError,
    InvalidHashError
)

password_hasher = PasswordHasher()


def verificar_hash_password(password, password_guardada):

    if not password or not password_guardada:
        return False

    try:
        # Verificar password Argon2id
        if password_guardada.startswith("$argon2"):

            return password_hasher.verify(
                password_guardada,
                password
            )

        # Compatibilidade com hashes SHA-256 antigos
        hash_antigo = hashlib.sha256(
            password.encode("utf-8")
        ).hexdigest()

        return hmac.compare_digest(
            hash_antigo,
            password_guardada
        )

    except (
        VerifyMismatchError,
        VerificationError,
        InvalidHashError,
        ValueError,
        TypeError
    ):
        return False



# ================= VERIFICAR SE HASH PRECISA DE ATUALIZAÇÃO =================

def password_needs_update(password_guardada):

    if not password_guardada:
        return True

    # Hashes SHA-256 antigos precisam de migração
    if len(password_guardada) == 64:
        try:
            int(password_guardada, 16)
            return True
        except ValueError:
            pass

    # Verificar se já é Argon2id
    if password_guardada.startswith("$argon2"):

        try:
            return password_hasher.check_needs_rehash(
                password_guardada
            )
        except Exception:
            return True

    # Qualquer outro formato precisa de atualização
    return True

# ================= API PARA DELETAR CONTA =================
@app.route("/delete-account", methods=["POST"])
def delete_account():

    data = request.get_json(force=True)

    user_id = data.get("id")
    username = (data.get("username") or "").strip().lower()
    password = data.get("password")

    if not user_id or not username or not password:
        return jsonify(
            status="error",
            msg="Dados inválidos"
        ), 400

    user = User.query.filter_by(
        id=user_id,
        username=username
    ).first()

    if not user:
        return jsonify(
            status="error",
            msg="Conta já não existe"
        ), 404
        
    
    if not verificar_password(password, user.password):
        return jsonify(
            status="error",
            msg="Password incorreta"
        )

    # Marcar conta como apagada
    user.apagado = True

    db.session.commit()

    return jsonify(
        status="ok",
        msg="Conta apagada com sucesso"
    )
#================= GUARDAR DADOS DE RECUPERAÇÃO =================
@app.route("/api/save-recovery-data", methods=["POST"])
def save_recovery_data():
    import json
    data = request.get_json(force=True)

    email = (data.get("email") or "").strip().lower()
    email_rec = (data.get("email_recuperacao") or "").strip().lower()
    perguntas = data.get("perguntas", [])

    user = User.query.filter_by(email=email).first()
    if not user:
        return jsonify(status="error", msg="Utilizador não encontrado"), 404

    # 🔒 EVITAR EMAIL DE RECUPERAÇÃO DUPLICADO
    if email_rec:
        existe = User.query.filter(
            User.email_recuperacao == email_rec,
            User.email != email
        ).first()

        if existe:
            return jsonify(
                status="error",
                msg="Este email de recuperação já está a ser usado noutra conta"
            ), 409

    # 🔢 Limite de perguntas
    if len(perguntas) > 5:
        return jsonify(status="error", msg="Máximo de 5 perguntas"), 400

    # Guardar email de recuperação
    user.email_recuperacao = email_rec if email_rec else None

    perguntas_guardar = []

    for p in perguntas:
        pergunta = (p.get("pergunta") or "").strip()
        resposta = (p.get("resposta") or "").strip()

        if pergunta and resposta:
            # 🔥 Guardamos a "resposta" limpa para o e-mail ler, e mantemos o "hash" por segurança!
            perguntas_guardar.append({
                "pergunta": pergunta,
                "resposta": resposta,  # 👈 AGORA ADICIONAMOS ESTA LINHA CRUCIAL!
                "hash": hash_resposta(resposta)
            })

    user.perguntas_recuperacao = (
        json.dumps(perguntas_guardar, ensure_ascii=False) if perguntas_guardar else None
    )

    db.session.commit()

    return jsonify(status="ok")
#================= OBTER PERGUNTAS DE RECUPERAÇÃO =================
@app.route("/api/get-recovery-questions", methods=["POST"])
def get_recovery_questions():
    data = request.get_json(force=True)
    email = (data.get("email") or "").strip().lower()

    user = (
        User.query.filter_by(email=email).first()
        or User.query.filter_by(email_recuperacao=email).first()
    )

    if not user or not user.perguntas_recuperacao:
        return jsonify(status="error", msg="Sem perguntas de recuperação"), 404

    perguntas = json.loads(user.perguntas_recuperacao)

    return jsonify(
        status="ok",
        email_principal=user.email,
        perguntas=[p["pergunta"] for p in perguntas]
    )
#================= VALIDAR RESPOSTAS =================
@app.route("/api/validate-recovery-answers", methods=["POST"])
def validate_recovery_answers():
    data = request.get_json(force=True)

    email = (data.get("email") or "").strip().lower()
    respostas = data.get("respostas", [])

    user = (
        User.query.filter_by(email=email).first()
        or User.query.filter_by(email_recuperacao=email).first()
    )

    if not user or not user.perguntas_recuperacao:
        return jsonify(status="error", msg="Utilizador inválido"), 404

    perguntas_guardadas = json.loads(user.perguntas_recuperacao)

    if len(respostas) != len(perguntas_guardadas):
        return jsonify(status="error", msg="Número de respostas inválido"), 400

    for i, resposta in enumerate(respostas):
        if hash_resposta(resposta) != perguntas_guardadas[i]["hash"]:
            return jsonify(status="error", msg="Resposta incorreta"), 401

    return jsonify(
        status="ok",
        email_principal=user.email
    )

#================= CHECK EMAIL DE RECUPERAÇÃO =================
@app.route("/api/check-recovery-email", methods=["POST"])
def check_recovery_email():
    data = request.get_json(silent=True) or {}
    email = (data.get("email") or "").strip().lower()

    if not email:
        return jsonify(status="error", msg="Email vazio"), 400

    user = User.query.filter(
        db.func.lower(User.email_recuperacao) == email
    ).first()

    if not user:
        return jsonify(status="error", msg="Email de recuperação inválido"), 404

    return jsonify(
        status="ok",
        email_principal=user.email
    )


# ================= POSTS LIST =================
def _aeron_safe_rows(model, **filters):
    try:
        return model.query.filter_by(**filters).all()
    except Exception:
        db.session.rollback()
        app.logger.exception("Tabela/consulta opcional indisponível no feed: %s", getattr(model, "__tablename__", model))
        return []

def _aeron_safe_count(model, **filters):
    try:
        return model.query.filter_by(**filters).count()
    except Exception:
        db.session.rollback()
        app.logger.exception("Contagem opcional indisponível no feed: %s", getattr(model, "__tablename__", model))
        return 0

@app.route("/posts", methods=["GET"])
def listar_posts():

    # ID do utilizador que está a consultar o feed
    utilizador_sessao = mobile_user_atual()
    meu_id = utilizador_sessao.id if utilizador_sessao else None

    # ==========================================
    # IDENTIFICAR UTILIZADORES BLOQUEADOS
    # ==========================================
    ids_bloqueados = set()

    if meu_id is not None:
        bloqueios = Block.query.filter(
            db.or_(
                Block.blocker_id == meu_id,
                Block.blocked_id == meu_id
            )
        ).all()

        for bloqueio in bloqueios:
            if bloqueio.blocker_id == meu_id:
                ids_bloqueados.add(bloqueio.blocked_id)
            else:
                ids_bloqueados.add(bloqueio.blocker_id)

    # ==========================================
    # CARREGAR PUBLICAÇÕES
    # ==========================================
    query = Post.query

    if ids_bloqueados:
        query = query.filter(
            ~Post.autor_id.in_(ids_bloqueados)
        )

    posts = query.order_by(Post.data.desc()).limit(100).all()

    res = []

    for p in posts:

        autor = db.session.get(User, p.autor_id)

        if not autor:
            continue

        # Proteção adicional contra bloqueios
        if autor.id in ids_bloqueados:
            continue

        real_id = p.original_post_id or p.id

        # ======================================
        # IMAGENS
        # ======================================
        imagens = []

        # As imagens podem estar associadas à publicação original
        # (no caso de uma republicação) ou guardadas no campo legado
        # Post.imagem em versões anteriores da AERON.
        ids_posts_imagens = [p.id]
        if p.original_post_id and p.original_post_id not in ids_posts_imagens:
            ids_posts_imagens.append(p.original_post_id)

        try:
            registos_imagem = PostImage.query.filter(
                PostImage.post_id.in_(ids_posts_imagens)
            ).all()
        except Exception:
            db.session.rollback()
            app.logger.exception("Não foi possível carregar imagens do feed para o post %s", p.id)
            registos_imagem = []

        for img in registos_imagem:
            caminho_img = (img.caminho or "").strip()
            if not caminho_img:
                continue
            if caminho_img.startswith(("http://", "https://")):
                url_img = caminho_img
            else:
                url_img = request.host_url.rstrip("/") + "/" + caminho_img.lstrip("/")
            if url_img not in imagens:
                imagens.append(url_img)

        # Compatibilidade com publicações antigas que usavam Post.imagem.
        imagem_legada = (p.imagem or "").strip()
        if not imagem_legada and p.original_post_id:
            post_original = db.session.get(Post, p.original_post_id)
            imagem_legada = (post_original.imagem or "").strip() if post_original else ""
        if imagem_legada:
            if imagem_legada.startswith(("http://", "https://")):
                url_legada = imagem_legada
            else:
                url_legada = request.host_url.rstrip("/") + "/" + imagem_legada.lstrip("/")
            if url_legada not in imagens:
                imagens.append(url_legada)

        # ======================================
        # FICHEIROS
        # ======================================
        ficheiros = []

        for f in _aeron_safe_rows(PostFile, post_id=p.id):

            ficheiros.append({
                "id": f.id,
                "nome": f.nome,
                "url": request.host_url.rstrip("/") + f.caminho
            })

        # ======================================
        # HASHTAGS
        # Requer o modelo PostHashtag
        # ======================================
        hashtags = []

        for h in _aeron_safe_rows(PostHashtag, post_id=p.id):

            hashtags.append(h.hashtag)

        # ======================================
        # LINKS
        # Requer o modelo PostLink
        # ======================================
        links = []

        for link in _aeron_safe_rows(PostLink, post_id=p.id):

            links.append(link.url)

        # ======================================
        # MENÇÕES
        # Requer o modelo PostMention
        # ======================================
        mencoes = []

        for mencao in _aeron_safe_rows(PostMention, post_id=p.id):

            utilizador_mencionado = db.session.get(
                User,
                mencao.mentioned_user_id
            )

            if not utilizador_mencionado:
                continue

            mencoes.append({
                "id": utilizador_mencionado.id,
                "username": utilizador_mencionado.username
            })

        # ======================================
        # PUBLICAÇÃO COMPLETA
        # ======================================
        res.append({
            "id": p.id,
            "autor_id": autor.id,
            "texto": p.texto,
            "formatacao": p.formatacao,

            "hashtags": hashtags,
            "links": links,
            "mencoes": mencoes,

            "imagens": imagens,
            "imagem": imagens[0] if imagens else None,
            "ficheiros": ficheiros,

            "data": (
                p.data.strftime("%d/%m/%Y %H:%M")
                if p.data else None
            ),

            "likes": _aeron_safe_count(Like, post_id=real_id),

            "comentarios": _aeron_safe_count(Comment, post_id=real_id),

            "autor": {
                "id": autor.id,
                "username": autor.username,
                "nome": getattr(autor, "nome", None) or autor.username,
                "avatar": autor.avatar
            }
        })

    return jsonify(res)



# ==========================================
# CRIAR PUBLICAÇÃO
# ==========================================
@app.route("/posts", methods=["POST"])
def criar_post():

    data = request.form

    # A identidade do autor vem sempre da sessão autenticada.
    # O campo autor_id enviado pelo browser não é considerado fiável.
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", error="Sessão inválida. Inicia sessão novamente."), 401

    autor_id = user.id

    # ------------------------------------------
    # VALIDAR CONTA
    # ------------------------------------------
    if (
        user.bloqueado
        or user.banido
        or not user.ativo
        or user.apagado
        or user.desativado_em is not None
    ):
        return jsonify(
            error="Esta conta não pode publicar"
        ), 403

    # ------------------------------------------
    # VALIDAR TEXTO
    # ------------------------------------------
    texto = (data.get("texto") or "").strip()
    formatacao = data.get("formatacao", "[]")

    if not texto:
        return jsonify(
            error="A publicação não pode estar vazia"
        ), 400

    if len(texto) > 500:
        return jsonify(
            error="A publicação ultrapassa os 500 caracteres"
        ), 400

    # ------------------------------------------
    # VALIDAR JSON RECEBIDO
    # ------------------------------------------
    try:
        formatacao_dados = json.loads(formatacao or "[]")
        hashtags = json.loads(data.get("hashtags", "[]"))
        links = json.loads(data.get("links", "[]"))
        mencoes = json.loads(data.get("mencoes", "[]"))

    except (ValueError, TypeError):
        return jsonify(
            error="Os dados da publicação são inválidos"
        ), 400

    if not isinstance(formatacao_dados, list):
        return jsonify(error="Formatação inválida"), 400

    if not isinstance(hashtags, list):
        return jsonify(error="Hashtags inválidas"), 400

    if not isinstance(links, list):
        return jsonify(error="Links inválidos"), 400

    if not isinstance(mencoes, list):
        return jsonify(error="Menções inválidas"), 400

    if (
        len(hashtags) > 50
        or len(links) > 50
        or len(mencoes) > 50
    ):
        return jsonify(
            error="Demasiados elementos na publicação"
        ), 400

    # ------------------------------------------
    # VALIDAR FORMATAÇÃO
    # ------------------------------------------
    tags_permitidas = {"bold", "italic", "underline"}

    for item in formatacao_dados:

        if not isinstance(item, dict):
            return jsonify(
                error="Formato de formatação inválido"
            ), 400

        if item.get("tag") not in tags_permitidas:
            return jsonify(
                error="Tipo de formatação inválido"
            ), 400

        inicio = item.get("inicio")
        fim = item.get("fim")

        if (
            not isinstance(inicio, int)
            or isinstance(inicio, bool)
            or not isinstance(fim, int)
            or isinstance(fim, bool)
            or inicio < 0
            or fim <= inicio
            or fim > len(texto)
        ):
            return jsonify(
                error="Intervalo de formatação inválido"
            ), 400

    # ------------------------------------------
    # VALIDAR HASHTAGS
    # ------------------------------------------
    hashtags_validas = set()

    for hashtag in hashtags:

        if not isinstance(hashtag, str):
            continue

        hashtag = hashtag.strip().lstrip("#").lower()

        if (
            hashtag
            and len(hashtag) <= 100
            and re.fullmatch(
                r"[\wÀ-ÿ]+",
                hashtag,
                flags=re.UNICODE
            )
        ):
            hashtags_validas.add(hashtag)

    # ------------------------------------------
    # VALIDAR LINKS
    # ------------------------------------------
    links_validos = set()

    for url in links:

        if not isinstance(url, str):
            continue

        url = url.strip()

        if len(url) > 2048:
            continue

        try:
            parsed = urlparse(url)

            if (
                parsed.scheme in ("http", "https")
                and parsed.hostname
            ):
                links_validos.add(url)

        except (ValueError, AttributeError):
            continue

    # ------------------------------------------
    # VALIDAR MENÇÕES
    # ------------------------------------------
    ids_mencionados = set()

    for mencao in mencoes:

        if not isinstance(mencao, dict):
            continue

        mencionado_id = mencao.get("id")

        if (
            not isinstance(mencionado_id, int)
            or isinstance(mencionado_id, bool)
        ):
            continue

        if mencionado_id == user.id:
            continue

        # Só permite mencionar utilizadores seguidos
        seguido = Follow.query.filter_by(
            follower_id=user.id,
            followed_id=mencionado_id
        ).first()

        if not seguido:
            continue

        mencionado = db.session.get(
            User,
            mencionado_id
        )

        if (
            mencionado
            and mencionado.ativo
            and not mencionado.apagado
            and not mencionado.banido
            and not mencionado.bloqueado
            and mencionado.desativado_em is None
        ):
            ids_mencionados.add(mencionado.id)

    # ------------------------------------------
    # VALIDAR IMAGENS E FICHEIROS
    # ------------------------------------------
    imagens = [
        f for f in request.files.getlist("imagem")
        if f and f.filename
    ]

    ficheiros = [
        f for f in request.files.getlist("ficheiros")
        if f and f.filename
    ]

    if len(imagens) > 10:
        return jsonify(
            error="Máximo de 10 imagens"
        ), 400

    if len(ficheiros) > 10:
        return jsonify(
            error="Máximo de 10 ficheiros"
        ), 400

    extensoes_imagem = {
        ".png",
        ".jpg",
        ".jpeg",
        ".webp"
    }

    for ficheiro in imagens:

        nome_original = os.path.basename(
            ficheiro.filename
        )

        extensao = os.path.splitext(
            nome_original
        )[1].lower()

        if extensao not in extensoes_imagem:
            return jsonify(
                error="Formato de imagem não permitido"
            ), 400

    # ------------------------------------------
    # MODERAÇÃO AERON AI — antes de guardar/publicar
    # ------------------------------------------
    decisao = _aeron_moderar_conteudo(user, texto, "publicacao")
    if decisao and not decisao.get("allowed", True):
        return jsonify(status="blocked", error=decisao.get("message", "A publicação viola as regras da comunidade."), moderation=decisao), 422
    for imagem_upload in imagens:
        decisao_imagem = _aeron_moderar_imagem(user, imagem_upload, "imagem de publicação")
        if decisao_imagem and not decisao_imagem.get("allowed", True):
            return jsonify(status="blocked", error=decisao_imagem.get("message", "A imagem viola as regras da comunidade."), moderation=decisao_imagem), 422

    # ------------------------------------------
    # PREPARAR PUBLICAÇÃO
    # ------------------------------------------
    post = Post(
        id=str(uuid.uuid4()),
        autor_id=user.id,
        texto=texto,
        formatacao=json.dumps(
            formatacao_dados,
            ensure_ascii=False
        )
    )

    # Guardar caminhos para eventual limpeza
    # se a transação falhar.
    ficheiros_criados = []

    try:

        db.session.add(post)
        db.session.flush()

        # --------------------------------------
        # GUARDAR HASHTAGS
        # --------------------------------------
        for hashtag in hashtags_validas:

            db.session.add(
                PostHashtag(
                    post_id=post.id,
                    hashtag=hashtag
                )
            )

        # --------------------------------------
        # GUARDAR LINKS
        # --------------------------------------
        for url in links_validos:

            db.session.add(
                PostLink(
                    post_id=post.id,
                    url=url
                )
            )

        # --------------------------------------
        # GUARDAR MENÇÕES
        # --------------------------------------
        for mencionado_id in ids_mencionados:

            mencionado = db.session.get(
                User,
                mencionado_id
            )

            if not mencionado:
                continue

            db.session.add(
                PostMention(
                    post_id=post.id,
                    mentioned_user_id=mencionado.id,
                    username=mencionado.username
                )
            )

        # --------------------------------------
        # GUARDAR IMAGENS
        # --------------------------------------
        pasta_posts = os.path.join(
            BASE_DIR,
            "static",
            "posts"
        )

        os.makedirs(
            pasta_posts,
            exist_ok=True
        )

        for file in imagens:

            extensao = os.path.splitext(
                os.path.basename(file.filename)
            )[1].lower()

            nome = str(uuid.uuid4()) + extensao

            caminho = os.path.join(
                pasta_posts,
                nome
            )

            file.save(caminho)
            ficheiros_criados.append(caminho)

            db.session.add(
                PostImage(
                    post_id=post.id,
                    caminho="/static/posts/" + nome
                )
            )

        # --------------------------------------
        # GUARDAR OUTROS FICHEIROS
        # --------------------------------------
        pasta_ficheiros = os.path.join(
            BASE_DIR,
            "static",
            "files"
        )

        os.makedirs(
            pasta_ficheiros,
            exist_ok=True
        )

        for file in ficheiros:

            nome_original = os.path.basename(
                file.filename
            )

            if not nome_original:
                continue

            extensao = os.path.splitext(
                nome_original
            )[1].lower()

            novo_nome = str(uuid.uuid4()) + extensao

            caminho = os.path.join(
                pasta_ficheiros,
                novo_nome
            )

            file.save(caminho)
            ficheiros_criados.append(caminho)

            db.session.add(
                PostFile(
                    post_id=post.id,
                    nome=nome_original,
                    caminho="/static/files/" + novo_nome
                )
            )

        
        # --------------------------------------
        # RECOMPENSA E MISSÃO DA PUBLICAÇÃO
        # --------------------------------------
        agora = datetime.utcnow()
        hoje = agora.date()

        ultima_recompensa = user.ultima_recompensa_post

        if isinstance(ultima_recompensa, datetime):
            ultimo_dia = ultima_recompensa.date()
        elif ultima_recompensa is not None:
            ultimo_dia = ultima_recompensa
        else:
            ultimo_dia = None

        recompensa_atribuida = False

        # Obter a missão do dia
        missao = obter_missoes_diarias(user.id)

        if missao is None:
            raise RuntimeError(
                "Não foi possível obter a missão diária."
            )

        # Marcar a missão de publicação como concluída
        missao.primeiro_post = True

        # Atribuir 500 moedas apenas uma vez por dia
        if ultimo_dia != hoje:
            user.moedas = (user.moedas or 0) + 500
            user.ultima_recompensa_post = agora
            recompensa_atribuida = True

        # Guardar a publicação, a missão e as moedas
        db.session.commit()

    except Exception:

        db.session.rollback()

        # Limpar ficheiros criados nesta tentativa
        for caminho in ficheiros_criados:
            try:
                if os.path.isfile(caminho):
                    os.remove(caminho)
            except OSError:
                app.logger.warning(
                    "Não foi possível remover o ficheiro: %s",
                    caminho
                )

        app.logger.exception(
            "Erro ao criar publicação"
        )

        return jsonify(
            error="Não foi possível guardar a publicação"
        ), 500

    # ------------------------------------------
    # RESPOSTA
    # ------------------------------------------
    return jsonify({
        "status": "ok",
        "id": post.id,
        "texto": post.texto,
        "formatacao": post.formatacao,
        "moedas": user.moedas,
        "recompensa_atribuida": recompensa_atribuida,
        "autor": {
            "id": user.id,
            "username": user.username,
            "avatar": user.avatar
        }
    }), 201


#================= DELETE POST =================
def _apagar_publicacao_completa(post, user_id):
    """Apaga a publicação e os respetivos registos/ficheiros sem alterar modelos."""
    real_id = post.original_post_id or post.id

    # Mantém o comportamento existente: ao apagar a publicação original,
    # também são removidas as respetivas republicações.
    ids_apagar = [post.id]
    if post.id == real_id:
        ids_apagar = [x[0] for x in db.session.query(Post.id).filter(
            db.or_(Post.id == real_id, Post.original_post_id == real_id)
        ).all()]
    if not ids_apagar:
        ids_apagar = [post.id]

    comentarios = Comment.query.filter(Comment.post_id.in_(ids_apagar)).all()
    ids_comentarios = [c.id for c in comentarios]

    # Guardar caminhos para apagar ficheiros físicos depois do commit.
    caminhos_fisicos = []
    for registo in PostImage.query.filter(PostImage.post_id.in_(ids_apagar)).all():
        caminhos_fisicos.append(registo.caminho)
    for registo in PostFile.query.filter(PostFile.post_id.in_(ids_apagar)).all():
        caminhos_fisicos.append(registo.caminho)

    if ids_comentarios:
        CommentLike.query.filter(CommentLike.comment_id.in_(ids_comentarios)).delete(synchronize_session=False)

    # Limpar tabelas dependentes antes de remover os posts.
    Like.query.filter(Like.post_id.in_(ids_apagar)).delete(synchronize_session=False)
    Comment.query.filter(Comment.post_id.in_(ids_apagar)).delete(synchronize_session=False)
    PostImage.query.filter(PostImage.post_id.in_(ids_apagar)).delete(synchronize_session=False)
    PostFile.query.filter(PostFile.post_id.in_(ids_apagar)).delete(synchronize_session=False)
    PostHashtag.query.filter(PostHashtag.post_id.in_(ids_apagar)).delete(synchronize_session=False)
    PostLink.query.filter(PostLink.post_id.in_(ids_apagar)).delete(synchronize_session=False)
    PostMention.query.filter(PostMention.post_id.in_(ids_apagar)).delete(synchronize_session=False)
    Notification.query.filter(Notification.post_id.in_(ids_apagar)).delete(synchronize_session=False)

    Post.query.filter(Post.id.in_(ids_apagar)).delete(synchronize_session=False)
    db.session.commit()

    # Só remover ficheiros locais dentro de static/posts ou static/files.
    base = os.path.abspath(BASE_DIR)
    for caminho in caminhos_fisicos:
        if not caminho:
            continue
        relativo = str(caminho).replace("\\", "/").lstrip("/")
        if relativo.startswith("static/"):
            absoluto = os.path.abspath(os.path.join(base, relativo))
        else:
            absoluto = os.path.abspath(os.path.join(base, relativo))
        if not (absoluto.startswith(os.path.join(base, "static", "posts") + os.sep)
                or absoluto.startswith(os.path.join(base, "static", "files") + os.sep)):
            continue
        try:
            if os.path.isfile(absoluto):
                os.remove(absoluto)
        except OSError:
            app.logger.warning("Não foi possível remover ficheiro da publicação: %s", absoluto)


@app.route("/posts/<post_id>", methods=["DELETE"])
def apagar_post(post_id):
    data = request.get_json(silent=True) or {}
    user_id = data.get("user_id") or session.get("user_id")

    if user_id is None:
        return jsonify(status="error", error="Utilizador inválido"), 401

    post = db.session.get(Post, post_id)
    if not post:
        return jsonify(status="error", error="Post não encontrado"), 404

    try:
        # IDs de utilizador são inteiros na base de dados; comparar como inteiros
        # evita falhas quando o site envia o ID como texto JSON.
        if int(post.autor_id) != int(user_id):
            return jsonify(status="error", error="Sem permissão"), 403
    except (TypeError, ValueError):
        return jsonify(status="error", error="Utilizador inválido"), 400

    try:
        _apagar_publicacao_completa(post, user_id)
        return jsonify(status="ok", msg="Publicação apagada."), 200
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao apagar publicação pelo site web")
        return jsonify(status="error", error="Não foi possível apagar a publicação."), 500


# ================= LIKE / DESCURTIR =================

@app.route("/posts/<post_id>/like", methods=["POST"])
def like(post_id):
    data = request.get_json(silent=True) or {}
    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão para reagir."), 401
    try:
        user_id = int(data.get("user_id", user.id))
    except (TypeError, ValueError):
        return jsonify(error="user_id inválido"), 400
    if user.id != user_id:
        return jsonify(error="Não podes reagir em nome de outro utilizador."), 403
    post = db.session.get(Post, post_id)
    if not post:
        return jsonify(error="Post não encontrado"), 404
    if existe_bloqueio(user_id, post.autor_id):
        return jsonify(error="Utilizador bloqueado"), 403
    emoji = str(data.get("emoji") or "👍").strip()
    permitidos = {"👍", "❤️", "😂", "😮", "😢", "🙏", "🔥", "👏", "😍", "🎉"}
    if emoji not in permitidos:
        return jsonify(error="Reação não permitida."), 400
    real_id = post.original_post_id or post.id
    existente = Like.query.filter_by(post_id=real_id, user_id=user_id).first()
    try:
        remover = bool(data.get("remove")) or (existente is not None and data.get("emoji") is None)
        if remover:
            if existente:
                db.session.delete(existente)
            Notification.query.filter_by(tipo="like", origem_id=user_id, post_id=real_id).delete(synchronize_session=False)
            liked = False
            minha_reacao = None
        elif existente:
            existente.emoji = emoji
            liked = True
            minha_reacao = emoji
        else:
            db.session.add(Like(id=str(uuid.uuid4()), post_id=real_id, user_id=user_id, emoji=emoji))
            if int(post.autor_id) != user_id:
                criar_notificacao(user_id=post.autor_id, tipo="reaction", origem_id=user_id,
                    mensagem=f"{user.username} reagiu {emoji} à tua publicação.", post_id=real_id)
            liked = True
            minha_reacao = emoji
        db.session.flush()
        rows = Like.query.filter_by(post_id=real_id).all()
        counts = {}
        for row in rows:
            e = getattr(row, "emoji", None) or "👍"
            counts[e] = counts.get(e, 0) + 1
        db.session.commit()
        return jsonify({"liked": liked, "likes": len(rows), "post_id": real_id,
                        "my_reaction": minha_reacao,
                        "reactions": [{"emoji": e, "count": n} for e,n in sorted(counts.items())]}), 200
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao processar reação do post %s", post_id)
        return jsonify(error="Não foi possível atualizar a reação"), 500

@app.route("/posts/<post_id>/reactions", methods=["GET"])
def listar_reacoes_publicacao(post_id):
    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    post = db.session.get(Post, post_id)
    if not post:
        return jsonify(error="Publicação não encontrada."), 404
    real_id = post.original_post_id or post.id
    rows = Like.query.filter_by(post_id=real_id).all()
    counts = {}
    mine = None
    for row in rows:
        emoji = getattr(row, "emoji", None) or "👍"
        counts[emoji] = counts.get(emoji, 0) + 1
        if row.user_id == user.id:
            mine = emoji
    return jsonify(total=len(rows), my_reaction=mine,
                   reactions=[{"emoji":e,"count":n} for e,n in sorted(counts.items())]), 200

# ================= COMPARTILHAR =================
@app.route("/posts/<post_id>/share", methods=["POST"])
def share_post(post_id):

    data = request.get_json(silent=True) or {}

    from_user = data.get("from_user_id")
    to_user = data.get("to_user_id")

    if from_user is None or to_user is None:
        return jsonify(
            error="É necessário indicar quem partilha e quem recebe"
        ), 400

    try:
        from_user = int(from_user)
        to_user = int(to_user)
    except (ValueError, TypeError):
        return jsonify(error="ID de utilizador inválido"), 400

    # ==========================================
    # VALIDAR REMETENTE E DESTINATÁRIO
    # ==========================================
    user = db.session.get(User, from_user)
    destinatario = db.session.get(User, to_user)

    if not user:
        return jsonify(error="Utilizador que partilha não encontrado"), 404

    if not destinatario:
        return jsonify(error="Destinatário não encontrado"), 404

    if from_user == to_user:
        return jsonify(
            error="Não podes partilhar uma publicação contigo próprio"
        ), 400

    # ==========================================
    # VALIDAR ESTADO DAS CONTAS
    # ==========================================
    if (
        user.bloqueado
        or user.banido
        or not user.ativo
        or user.apagado
        or user.desativado_em is not None
    ):
        return jsonify(
            error="A tua conta não pode partilhar publicações"
        ), 403

    if (
        destinatario.bloqueado
        or destinatario.banido
        or not destinatario.ativo
        or destinatario.apagado
        or destinatario.desativado_em is not None
    ):
        return jsonify(
            error="Este destinatário não está disponível"
        ), 403

    # ==========================================
    # VALIDAR PUBLICAÇÃO
    # ==========================================
    post = db.session.get(Post, post_id)

    if not post:
        return jsonify(error="Publicação não encontrada"), 404

    # ==========================================
    # VERIFICAR BLOQUEIOS
    # ==========================================
    if existe_bloqueio(from_user, post.autor_id):
        return jsonify(
            error="Não podes partilhar esta publicação"
        ), 403

    if existe_bloqueio(from_user, to_user):
        return jsonify(
            error="Não podes partilhar com este utilizador"
        ), 403

    if existe_bloqueio(to_user, from_user):
        return jsonify(
            error="Não podes partilhar com este utilizador"
        ), 403

    if existe_bloqueio(to_user, post.autor_id):
        return jsonify(
            error="O destinatário não pode receber esta publicação"
        ), 403

    # ==========================================
    # CRIAR PARTILHA E ATUALIZAR MISSÃO
    # ==========================================
    try:
        share = Share(
            id=str(uuid.uuid4()),
            post_id=post_id,
            from_user_id=from_user,
            to_user_id=to_user
        )

        db.session.add(share)

        # Contar apenas depois de validar a partilha.
        # A função não faz commit: tudo é guardado junto.
        registar_partilha(from_user, post_id)

        db.session.commit()

        missao = obter_missoes_diarias(from_user, criar=False)

        return jsonify({
            "status": "ok",
            "message": "Publicação partilhada com sucesso",
            "moedas": user.moedas or 0,
            "missao": {
                "compartilhar_5": (
                    missao.compartilhar_5 if missao else 0
                ),
                "concluida": (
                    missao.compartilhar_5 >= 5 if missao else False
                )
            }
        }), 201

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao partilhar publicação")

        return jsonify(
            error="Não foi possível partilhar a publicação"
        ), 500

# ================= recebidos =================
@app.route("/shares/<int:user_id>", methods=["GET"])
def inbox(user_id):
    shares = Share.query.filter_by(to_user_id=user_id).all()
    res = []

    for s in shares:
        post = Post.query.get(s.post_id)
        if not post:
            continue

        autor = User.query.get(post.autor_id)
        sender = User.query.get(s.from_user_id)

        # 🚫 BLOQUEIO: tu ↔ quem enviou
        if existe_bloqueio(user_id, sender.id):
            continue

        # 🚫 BLOQUEIO: tu ↔ autor do post
        if existe_bloqueio(user_id, autor.id):
            continue

        res.append({
            "post_id": post.id,
            "texto": post.texto,
            "imagem": post.imagem,
            "enviado_por": sender.username,
            "autor": {
                "username": autor.username,
                "avatar": autor.avatar,
                "banner": autor.banner
            }
        })

    return jsonify(res)
    

# ================= CURTIR / DESCURTIR COMENTÁRIO =================

@app.route("/comments/<comment_id>/like", methods=["POST"])
def like_comment(comment_id):

    data = request.get_json(silent=True) or {}
    user_id = data.get("user_id")

    if user_id is None:
        return jsonify(error="user_id obrigatório"), 400

    try:
        user_id = int(user_id)
    except (TypeError, ValueError):
        return jsonify(error="user_id inválido"), 400

    user = db.session.get(User, user_id)

    if not user:
        return jsonify(error="Utilizador não encontrado"), 404

    comment = db.session.get(Comment, comment_id)

    if not comment:
        return jsonify(error="Comentário não encontrado"), 404

    if existe_bloqueio(user_id, comment.autor_id):
        return jsonify(error="Não podes curtir este comentário"), 403

    existente = CommentLike.query.filter_by(
        comment_id=comment_id,
        user_id=user_id
    ).first()

    try:
        if existente:
            # RETIRAR GOSTO
            db.session.delete(existente)

            # Remover a notificação correspondente
            Notification.query.filter_by(
                tipo="like_comment",
                origem_id=user_id,
                comment_id=comment_id
            ).delete(synchronize_session=False)

            liked = False

        else:
            # ADICIONAR GOSTO
            novo_like = CommentLike(
                id=str(uuid.uuid4()),
                comment_id=comment_id,
                user_id=user_id
            )

            db.session.add(novo_like)

            # NOTIFICAR O AUTOR DO COMENTÁRIO
            if int(comment.autor_id) != user_id:
                criar_notificacao(
                    user_id=comment.autor_id,
                    tipo="like_comment",
                    origem_id=user_id,
                    mensagem=f"{user.username} gostou do teu comentário.",
                    post_id=comment.post_id,
                    comment_id=comment_id
                )

            liked = True

        db.session.commit()

        total_likes = CommentLike.query.filter_by(
            comment_id=comment_id
        ).count()

        return jsonify({
            "liked": liked,
            "likes": total_likes
        }), 200

    except Exception:
        db.session.rollback()
        app.logger.exception(
            "Erro ao curtir comentário %s",
            comment_id
        )

        return jsonify(error="Não foi possível atualizar o gosto"), 500


# ================= DENUNCIAR PUBLICAÇÃO =================
@app.route("/posts/<post_id>/report", methods=["POST"])
def report_post(post_id):
    data = request.get_json(silent=True) or {}

    user_id = data.get("user_id")
    motivo = (data.get("motivo") or "").strip()

    if user_id is None:
        return jsonify(error="Utilizador inválido"), 400

    try:
        user_id = int(user_id)
    except (TypeError, ValueError):
        return jsonify(error="ID do utilizador inválido"), 400

    if not motivo:
        return jsonify(error="Motivo obrigatório"), 400

    reporter = db.session.get(User, user_id)
    post = db.session.get(Post, post_id)

    if not reporter:
        return jsonify(error="Utilizador não encontrado"), 404

    if not post:
        return jsonify(error="Publicação não encontrada"), 404

    if int(post.autor_id) == user_id:
        return jsonify(
            error="Não podes denunciar a tua própria publicação"
        ), 403

    if existe_bloqueio(user_id, post.autor_id):
        return jsonify(
            error="Não podes denunciar esta publicação"
        ), 403

    existente = ReportPost.query.filter_by(
        post_id=post_id,
        user_id=user_id
    ).first()

    if existente:
        return jsonify(error="Já denunciaste esta publicação"), 409

    try:
        denuncia = ReportPost(
            id=str(uuid.uuid4()),
            post_id=post_id,
            user_id=user_id,
            motivo=motivo
        )

        db.session.add(denuncia)
        db.session.flush()

        # Avisar todos os administradores
        admins = User.query.filter_by(role="admin").all()

        for admin in admins:
            criar_notificacao(
                user_id=admin.id,
                tipo="report_post",
                origem_id=reporter.id,
                post_id=post_id,
                mensagem=(
                    f"{reporter.username} denunciou uma publicação. "
                    f"Motivo: {motivo}"
                )
            )

        db.session.commit()

        return jsonify(status="ok"), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao denunciar publicação")

        return jsonify(
            error="Não foi possível registar a denúncia"
        ), 500


# ================= DENUNCIAR UTILIZADOR =================
@app.route("/users/<int:user_id>/report", methods=["POST"])
def report_user(user_id):
    """Regista denúncias de perfil na mesma tabela consultada em /admin/tickets?section=reports."""
    reporter = mobile_user_atual()
    if not reporter:
        return jsonify(error="Inicia sessão para denunciar um perfil."), 401

    reported = db.session.get(User, user_id)
    if not reported or getattr(reported, "apagado", False):
        return jsonify(error="Utilizador não encontrado."), 404
    if reporter.id == reported.id:
        return jsonify(error="Não podes denunciar a tua própria conta."), 400

    data = request.get_json(silent=True) or {}
    motivo = str(data.get("motivo") or "").strip()[:2000]
    if not motivo:
        return jsonify(error="Indica o motivo da denúncia."), 400

    existente = ReportUser.query.filter_by(
        reported_user_id=reported.id,
        reporter_id=reporter.id
    ).first()
    if existente:
        return jsonify(error="Já existe uma denúncia tua para este perfil."), 409

    try:
        denuncia = ReportUser(
            id=str(uuid.uuid4()),
            reported_user_id=reported.id,
            reporter_id=reporter.id,
            motivo=motivo
        )
        db.session.add(denuncia)
        db.session.flush()

        for admin in User.query.filter_by(role="admin").all():
            criar_notificacao(
                user_id=admin.id,
                tipo="report_user",
                origem_id=reporter.id,
                mensagem=(f"{reporter.username} denunciou o perfil "
                          f"{reported.username}. Motivo: {motivo}")
            )

        db.session.commit()
        return jsonify(status="ok", message="Denúncia enviada para a equipa de moderação."), 201
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao registar denúncia do perfil %s", user_id)
        return jsonify(error="Não foi possível registar a denúncia."), 500

# ================= SEGUIR / DEIXAR DE SEGUIR =================

# ================= SEGUIR / DEIXAR DE SEGUIR =================
@app.route("/users/<user_id>/follow", methods=["POST"])
def follow_user(user_id):

    data = request.get_json(silent=True) or {}
    follower_id = data.get("user_id")

    if follower_id is None:
        return jsonify(error="ID do utilizador em falta"), 400

    try:
        follower_id = int(follower_id)
        followed_id = int(user_id)
    except (ValueError, TypeError):
        return jsonify(error="ID de utilizador inválido"), 400

    autenticado = mobile_user_atual() if "mobile_user_atual" in globals() else None
    if autenticado is None:
        return jsonify(error="Inicia sessão para seguir utilizadores."), 401
    if int(autenticado.id) != follower_id:
        return jsonify(error="Não podes seguir em nome de outro utilizador."), 403

    # ==========================================
    # VALIDAR UTILIZADORES
    # ==========================================
    follower = db.session.get(User, follower_id)
    followed = db.session.get(User, followed_id)

    if not follower or not followed:
        return jsonify(error="Utilizador não encontrado"), 404

    if (
        not follower.ativo
        or follower.apagado
        or follower.banido
        or follower.bloqueado
        or follower.desativado_em is not None
    ):
        return jsonify(error="A tua conta não pode seguir utilizadores"), 403

    if (
        not followed.ativo
        or followed.apagado
        or followed.banido
        or followed.bloqueado
        or followed.desativado_em is not None
    ):
        return jsonify(error="Este utilizador não está disponível"), 403

    # ==========================================
    # NÃO PODE SEGUIR A SI PRÓPRIO
    # ==========================================
    if follower_id == followed_id:
        return jsonify(error="Não podes seguir a ti próprio"), 400

    # ==========================================
    # BLOQUEIO EM QUALQUER SENTIDO
    # ==========================================
    if existe_bloqueio(follower_id, followed_id):
        return jsonify(error="Não podes seguir este utilizador"), 403

    # Contas privadas recebem pedido de seguimento, não um Follow direto.
    mostrar_publicamente = getattr(followed, "mostrar_jpublicamente", None)
    conta_privada = bool(
        getattr(followed, "perfil_privado", False)
        or (mostrar_publicamente is False)
    )
    if conta_privada:
        pendente = FollowRequest.query.filter_by(sender_id=follower_id, receiver_id=followed_id, status="pending").first()
        if pendente:
            db.session.delete(pendente)
            db.session.commit()
            return jsonify({"following": False, "pending": False, "cancelled": True}), 200
        try:
            db.session.add(FollowRequest(sender_id=follower_id, receiver_id=followed_id, status="pending"))
            criar_notificacao(user_id=followed_id, tipo="follow_request", origem_id=follower_id, mensagem=f"{follower.username} pediu para te seguir.")
            db.session.commit()
            return jsonify({"following": False, "pending": True}), 200
        except Exception:
            db.session.rollback()
            app.logger.exception("Erro ao criar pedido de seguimento")
            return jsonify(error="Não foi possível enviar o pedido de seguimento."), 500

    # ==========================================
    # VERIFICAR RELAÇÃO EXISTENTE
    # ==========================================
    existente = Follow.query.filter_by(
        follower_id=follower_id,
        followed_id=followed_id
    ).first()

    # ==========================================
    # DEIXAR DE SEGUIR
    # ==========================================
    if existente:
        try:
            db.session.delete(existente)
            db.session.commit()

            return jsonify({
                "following": False,
                "moedas": follower.moedas or 0
            }), 200

        except Exception:
            db.session.rollback()
            app.logger.exception("Erro ao deixar de seguir utilizador")

            return jsonify(
                error="Não foi possível deixar de seguir este utilizador"
            ), 500

    # ==========================================
    # COMEÇAR A SEGUIR + NOTIFICAR
    # ==========================================
    try:
        nova_relacao = Follow(
            follower_id=follower_id,
            followed_id=followed_id
        )

        db.session.add(nova_relacao)

        # Notificar o utilizador seguido
        criar_notificacao(
            user_id=followed_id,
            tipo="follow",
            origem_id=follower_id,
            mensagem=f"{follower.username} começou a seguir-te."
        )

        # ======================================
        # MISSÕES DIÁRIAS
        # ======================================
        registar_seguimento(follower_id)
        registar_novo_seguidor(followed_id)

        db.session.commit()
        _aeron_atualizar_selo_verificado(followed)

        return jsonify({
            "following": True,
            "moedas": follower.moedas or 0
        }), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao seguir utilizador")

        return jsonify(
            error="Não foi possível atualizar o seguimento"
        ), 500

#================= BLOQUEAR UTILIZADOR =================
@app.route("/users/<user_id>/block", methods=["POST"])
def block_user(user_id):
    data = request.get_json(silent=True) or {}
    try:
        target_id = int(user_id)
        blocker_id = int(data.get("user_id"))
    except (TypeError, ValueError):
        return jsonify(error="IDs de utilizador inválidos."), 400

    autenticado = mobile_user_atual() if "mobile_user_atual" in globals() else None
    if not autenticado:
        return jsonify(error="Inicia sessão para bloquear utilizadores."), 401
    if int(autenticado.id) != blocker_id:
        return jsonify(error="Não podes bloquear em nome de outro utilizador."), 403
    if not db.session.get(User, target_id):
        return jsonify(error="Utilizador não encontrado."), 404

    # Não pode bloquear a si próprio.
    if blocker_id == target_id:
        return jsonify(error="Não podes bloquear a ti próprio"), 400

    user_id = target_id

    # 🔎 Já existe bloqueio?
    existente = Block.query.filter_by(
        blocker_id=blocker_id,
        blocked_id=user_id
    ).first()

    if existente:
        return jsonify(status="already_blocked")

    # 🚫 Criar bloqueio
    block = Block(
        id=str(uuid.uuid4()),
        blocker_id=blocker_id,
        blocked_id=user_id
    )
    db.session.add(block)

    # 🧹 REMOVER FOLLOWS (mantido)
    Follow.query.filter(
        db.or_(
            db.and_(Follow.follower_id == blocker_id, Follow.followed_id == user_id),
            db.and_(Follow.follower_id == user_id, Follow.followed_id == blocker_id)
        )
    ).delete(synchronize_session=False)

    # 🧹 REMOVER NOTIFICAÇÕES ENTRE AMBOS
    Notification.query.filter(
        db.or_(
            db.and_(Notification.user_id == blocker_id, Notification.origem_id == user_id),
            db.and_(Notification.user_id == user_id, Notification.origem_id == blocker_id)
        )
    ).delete(synchronize_session=False)

    # 🧹 REMOVER LIKES ENTRE AMBOS
    Like.query.filter(
        db.or_(
            db.and_(Like.user_id == blocker_id, Like.post_id.in_(
                db.session.query(Post.id).filter(Post.autor_id == user_id)
            )),
            db.and_(Like.user_id == user_id, Like.post_id.in_(
                db.session.query(Post.id).filter(Post.autor_id == blocker_id)
            ))
        )
    ).delete(synchronize_session=False)

    # 🧹 REMOVER COMENTÁRIOS ENTRE AMBOS
    Comment.query.filter(
        db.or_(
            db.and_(Comment.autor_id == blocker_id, Comment.post_id.in_(
                db.session.query(Post.id).filter(Post.autor_id == user_id)
            )),
            db.and_(Comment.autor_id == user_id, Comment.post_id.in_(
                db.session.query(Post.id).filter(Post.autor_id == blocker_id)
            ))
        )
    ).delete(synchronize_session=False)

    # 🧹 REMOVER MENSAGENS ENTRE AMBOS
    Message.query.filter(
        db.or_(
            db.and_(Message.from_user_id == blocker_id, Message.to_user_id == user_id),
            db.and_(Message.from_user_id == user_id, Message.to_user_id == blocker_id)
        )
    ).delete(synchronize_session=False)

    db.session.commit()
    return jsonify(status="ok")

# ================= DESBLOQUEAR =================
@app.route("/users/<int:user_id>/unblock", methods=["POST"])
def unblock_user(user_id):
    data = request.get_json(force=True)
    blocker_id = data["user_id"]

    # 🔎 Verificar se o bloqueio existe
    bloqueio = Block.query.filter_by(
        blocker_id=blocker_id,
        blocked_id=user_id
    ).first()

    if not bloqueio:
        return jsonify(status="not_blocked")

    # 🧱 Remover bloqueio
    db.session.delete(bloqueio)
    db.session.commit()

    return jsonify(status="ok")


#================= EDITAR POST =================
@app.route("/posts/<post_id>", methods=["PUT"])
def editar_post(post_id):
    data = request.get_json(force=True)

    post = Post.query.get(post_id)
    if not post or post.autor_id != data["user_id"]:
        return jsonify(error="Sem permissão"), 403

    post.texto = data.get("texto", post.texto)
    post.imagem = data.get("imagem", post.imagem)

    db.session.commit()
    return jsonify(status="ok")

#================= LISTAR COMENTÁRIOS (COM RESPOSTAS) =================
@app.route("/posts/<post_id>/comments", methods=["GET", "POST"])
def listar_comentarios(post_id):

    if request.method == "POST":
        user = mobile_user_atual()
        if not user:
            return jsonify(error="Inicia sessão para comentar."), 401
        post = db.session.get(Post, post_id)
        if not post:
            return jsonify(error="Publicação não encontrada."), 404
        if existe_bloqueio(user.id, post.autor_id):
            return jsonify(error="Não podes comentar esta publicação."), 403
        dados = request.get_json(silent=True) or {}
        texto = str(dados.get("texto") or "").strip()
        if not texto or len(texto) > 4000:
            return jsonify(error="O comentário deve ter entre 1 e 4000 caracteres."), 400
        decisao = _aeron_moderar_conteudo(user, texto, "comentário")
        if decisao and not decisao.get("allowed", True):
            return jsonify(error=decisao.get("message", "Comentário bloqueado pela moderação."), moderation=decisao), 422
        parent_id = str(dados.get("parent_id") or "").strip() or None
        if parent_id:
            pai = db.session.get(Comment, parent_id)
            if not pai or pai.post_id != post_id:
                return jsonify(error="Comentário original inválido."), 400
        try:
            comentario = Comment(id=str(uuid.uuid4()), post_id=post_id, autor_id=user.id,
                                 texto=texto, parent_id=parent_id)
            db.session.add(comentario)
            if post.autor_id != user.id:
                criar_notificacao(user_id=post.autor_id, tipo="comment", origem_id=user.id,
                    mensagem=f"{user.username} comentou a tua publicação.", post_id=post_id,
                    comment_id=comentario.id)
            db.session.commit()
            return jsonify(status="ok", id=comentario.id, texto=comentario.texto,
                           data=comentario.data.isoformat() if comentario.data else None), 201
        except Exception:
            db.session.rollback()
            app.logger.exception("Erro ao criar comentário")
            return jsonify(error="Não foi possível publicar o comentário."), 500

    viewer_id = request.args.get("viewer_id", type=int)

    comments = Comment.query.filter_by(
        post_id=post_id
    ).order_by(Comment.data).all()

    res = []

    for c in comments:

        if viewer_id and existe_bloqueio(
            viewer_id,
            c.autor_id
        ):
            continue

        autor = User.query.get(c.autor_id)

        imagem_url = None

        if c.imagem:
            imagem_url = request.host_url[:-1] + c.imagem

        res.append({

            # 🔥 ID COMENTÁRIO
            "id": c.id,

            "texto": c.texto,

            # 🔥 IMAGEM
            "imagem": imagem_url,

            "data": c.data.strftime("%d/%m/%Y %H:%M"),

            "likes": CommentLike.query.filter_by(
                comment_id=c.id
            ).count(),

            "autor": {
                "id": autor.id,
                "username": autor.username,
                "avatar": autor.avatar
            }

        })

    return jsonify(res)
    
@app.route("/notifications/<int:user_id>", methods=["GET"])
def listar_notificacoes(user_id):
    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    if user.id != user_id:
        return jsonify(error="Sem permissão."), 403
    notifs = (
        Notification.query
        .filter(Notification.user_id == user_id, Notification.tipo != "message")
        .order_by(Notification.data.desc())
        .limit(100)
        .all()
    )

    resultado = []

    for n in notifs:
        origem = db.session.get(User, n.origem_id) if n.origem_id else None

        # Não mostrar notificações de utilizadores bloqueados
        if origem and existe_bloqueio(user_id, origem.id):
            continue

        resultado.append({
            "id": n.id,
            "tipo": n.tipo,
            "origem_id": n.origem_id,
            "origem": origem.username if origem else None,
            "nome": origem.nome if origem else None,
            "avatar": origem.avatar if origem else None,
            "mensagem": n.mensagem,
            "post_id": n.post_id,
            "comment_id": n.comment_id,
            "lida": bool(n.lida),
            "data": n.data.strftime("%d/%m/%Y %H:%M") if n.data else None
        })

    return jsonify(resultado)


# ================= MARCAR NOTIFICAÇÃO COMO LIDA =================
@app.route("/notifications/<notif_id>/read", methods=["POST"])
def marcar_notificacao_lida(notif_id):
    data = request.get_json(silent=True)

    if not isinstance(data, dict):
        return jsonify(error="Pedido inválido"), 400

    user_id = data.get("user_id")

    if user_id is None:
        return jsonify(error="ID do utilizador em falta"), 400

    try:
        user_id = int(user_id)
    except (TypeError, ValueError):
        return jsonify(error="ID do utilizador inválido"), 400

    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    if user.id != user_id:
        return jsonify(error="Sem permissão."), 403
    notif = db.session.get(Notification, notif_id)

    if not notif:
        return jsonify(error="Notificação não encontrada"), 404

    # Garantir que a notificação pertence ao utilizador
    if notif.user_id != user_id:
        return jsonify(error="Sem permissão"), 403

    if not notif.lida:
        notif.lida = True

        try:
            db.session.commit()
        except Exception:
            db.session.rollback()
            app.logger.exception(
                "Erro ao marcar notificação como lida"
            )
            return jsonify(error="Não foi possível atualizar a notificação"), 500

    return jsonify(
        status="ok",
        id=notif.id,
        lida=True
    ), 200


# ================= PERFIL COMPLETO =================


# ================= PERFIL COMPLETO =================

@app.route("/users/<int:user_id>/profile", methods=["GET"])
def perfil_completo(user_id):

    viewer_id = request.args.get("viewer_id", type=int)

    user = User.query.get(user_id)

    if not user or user.apagado:
        return jsonify(
            error="Utilizador não encontrado"
        ), 404

    # ================= VERIFICAR BLOQUEIO =================

    if viewer_id and viewer_id != user_id:
        if existe_bloqueio(viewer_id, user_id):
            return jsonify(
                error="Perfil indisponível"
            ), 403

    
    # ================= PRIVACIDADE =================

    # Considera a conta privada se qualquer um dos campos
    # indicar que o utilizador ativou a privacidade.
    perfil_privado_ativo = bool(
        getattr(user, "perfil_privado", False)
    )

    mostrar_publicamente_valor = getattr(
        user, "mostrar_jpublicamente", None
    )

    # Mantém os perfis antigos públicos quando o campo
    # mostrar_jpublicamente ainda não tem valor.
    conta_publica = (
        mostrar_publicamente_valor
        if mostrar_publicamente_valor is not None
        else True
    )

    conta_privada = perfil_privado_ativo or not conta_publica
    conta_publica = not conta_privada


    # ================= ESTATÍSTICAS =================

    seguidores = Follow.query.filter_by(
        followed_id=user_id
    ).count()

    seguindo = Follow.query.filter_by(
        follower_id=user_id
    ).count()

    # ================= VERIFICAR SE SEGUE =================

    segue = False

    if viewer_id:
        segue = Follow.query.filter_by(
            follower_id=viewer_id,
            followed_id=user_id
        ).first() is not None

    # ================= VERIFICAR PEDIDO PENDENTE =================

    pending_request = False

    if viewer_id and viewer_id != user_id and not segue:
        pedido = FollowRequest.query.filter_by(
            sender_id=viewer_id,
            receiver_id=user_id,
            status="pending"
        ).first()

        pending_request = pedido is not None

    # ================= AUTORIZAÇÃO DAS PUBLICAÇÕES =================

    e_dono_do_perfil = viewer_id == user_id

    pode_ver_publicacoes = (
        not conta_privada
        or e_dono_do_perfil
        or segue
    )

    # ================= DADOS ADICIONAIS DO PERFIL AERON =================

    profile_extra = UserProfileExtra.query.filter_by(user_id=user_id).first() if "UserProfileExtra" in globals() else None
    mostrar_garagem = (not conta_privada or e_dono_do_perfil or segue)
    garagem_publica = []
    if mostrar_garagem and "GarageVehicle" in globals():
        garagem_publica = GarageVehicle.query.filter_by(user_id=user_id, collection="owned", is_public=True).order_by(GarageVehicle.created_at.desc()).limit(30).all()

    # ================= DEVOLVER PERFIL =================

    return jsonify({
        "id": user.id,
        "nome": user.nome,
        "username": user.username,
        "avatar": user.avatar,
        "banner": user.banner,
        "bio": user.bio or "",

        "seguidores": seguidores,
        "seguindo": seguindo,
        "verified": _aeron_atualizar_selo_verificado(user),

        "seguindo_este_user": segue,

        "mostrar_jpublicamente": bool(conta_publica),
        "is_private": conta_privada,
        "pending_request": pending_request,
        "pode_ver_publicacoes": pode_ver_publicacoes,
        "profession": profile_extra.profession if profile_extra else None,
        "groups_count": (AeronCommunityGroupMember.query.filter_by(user_id=user_id, status="member").count() if "AeronCommunityGroupMember" in globals() else 0),
        "created_at": user.created_at.isoformat() if getattr(user, "created_at", None) else None,
        "website": profile_extra.website if profile_extra else None,
        "interests": profile_extra.interests if profile_extra else None,
        "activity_status": profile_extra.activity_status if profile_extra else None,
        "custom_status": profile_extra.custom_status if profile_extra else None,
        "vacation_until": profile_extra.vacation_until.isoformat() if profile_extra and profile_extra.vacation_until else None,
        "garage": [{"id":v.id,"make":v.make,"model":v.model,"year":v.year,"version":v.version,"photo_url":v.photo_url,"photo_source_url":v.photo_source_url,"description":v.description} for v in garagem_publica]

    }), 200

#================= POSTS DO PERFIL =================

# ================= PUBLICAÇÕES DO PERFIL =================

@app.route("/users/<int:user_id>/posts", methods=["GET"])
def posts_perfil(user_id):

    viewer_id = request.args.get("viewer_id", type=int)

    # ================= VERIFICAR UTILIZADOR =================

    user = User.query.get(user_id)

    if not user or user.apagado:
        return jsonify(
            error="Utilizador não encontrado"
        ), 404

    # ================= VERIFICAR BLOQUEIO =================

    if viewer_id and viewer_id != user_id:
        if existe_bloqueio(viewer_id, user_id):
            return jsonify(
                error="Conteúdo indisponível"
            ), 403

    # ================= VERIFICAR PRIVACIDADE =================

    conta_publica = (
        user.mostrar_jpublicamente
        if user.mostrar_jpublicamente is not None
        else True
    )

    e_dono_do_perfil = viewer_id == user_id

    segue = False

    if viewer_id and not e_dono_do_perfil:
        segue = Follow.query.filter_by(
            follower_id=viewer_id,
            followed_id=user_id
        ).first() is not None

    # Impedir acesso às publicações de uma conta privada
    # quando o visitante não é o dono nem um seguidor aceite.
    if not conta_publica and not e_dono_do_perfil and not segue:
        return jsonify({
            "error": "Esta conta é privada",
            "is_private": True,
            "pode_ver_publicacoes": False
        }), 403

    # ================= CARREGAR PUBLICAÇÕES =================

    posts = Post.query.filter_by(
        autor_id=user_id
    ).order_by(Post.data.desc()).all()

    res = []

    for p in posts:
        res.append({
            "id": p.id,
            "autor_id": user.id,
            "autor": {"id": user.id, "username": user.username, "avatar": user.avatar, "nome": user.nome},
            "texto": p.texto,
            "formatacao": p.formatacao or [],
            "imagem": p.imagem,
            "imagens": ([request.host_url.rstrip("/") + "/" + (img.caminho or "").lstrip("/") if img.caminho and not img.caminho.startswith(("http://", "https://")) else img.caminho for img in PostImage.query.filter_by(post_id=p.id).all()] + ([p.imagem] if p.imagem else [])),
            "data": p.data.strftime("%d/%m/%Y %H:%M") if p.data else "",
            "likes": Like.query.filter_by(
                post_id=p.id
            ).count(),
            "comentarios": Comment.query.filter_by(
                post_id=p.id
            ).count(),
            "pode_editar": e_dono_do_perfil,
            "pode_apagar": e_dono_do_perfil
        })

    return jsonify(res), 200

# ================= ENVIAR MENSAGEM =================

@app.route("/messages/send", methods=["POST"])
def enviar_mensagem():

    data = request.get_json(silent=True) or {}

    try:
        from_user = int(data.get("from_user_id"))
        to_user = int(data.get("to_user_id"))
    except (TypeError, ValueError):
        return jsonify(error="IDs de utilizadores inválidos"), 400

    utilizador_autenticado = mobile_user_atual() if "mobile_user_atual" in globals() else None
    if utilizador_autenticado is None:
        return jsonify(error="Inicia sessão para enviar mensagens."), 401
    if int(utilizador_autenticado.id) != from_user:
        return jsonify(error="Não podes enviar mensagens em nome de outro utilizador."), 403

    texto = (data.get("texto") or "").strip()
    reply_to_id = data.get("reply_to_id")
    mensagem_original = None

    if not texto:
        return jsonify(error="Mensagem vazia"), 400

    if from_user == to_user:
        return jsonify(
            error="Não podes enviar mensagens a ti próprio."
        ), 400

    remetente = db.session.get(User, from_user)
    destinatario = db.session.get(User, to_user)

    if not remetente or not destinatario:
        return jsonify(error="Utilizador não encontrado"), 404

    # ================= VERIFICAR ESTADO DAS CONTAS =================

    if getattr(remetente, "apagado", False):
        return jsonify(error="A tua conta não está disponível."), 403

    if getattr(destinatario, "apagado", False):
        return jsonify(error="Este utilizador não está disponível."), 404

    if getattr(remetente, "banido", False):
        return jsonify(
            error="A tua conta está suspensa de enviar mensagens."
        ), 403

    if getattr(remetente, "bloqueado", False):
        return jsonify(
            error="A tua conta está bloqueada e não podes enviar mensagens."
        ), 403

    if getattr(destinatario, "bloqueado", False):
        return jsonify(
            error="Este utilizador não pode receber mensagens."
        ), 403

    # ================= VERIFICAR BLOQUEIOS =================

    if existe_bloqueio(from_user, to_user):
        return jsonify(
            error="Não é possível enviar mensagens a este utilizador."
        ), 403

    # ================= VERIFICAR PRIVACIDADE DA CONTA =================

    conta_publica = (
        destinatario.mostrar_jpublicamente
        if destinatario.mostrar_jpublicamente is not None
        else True
    )

    if not conta_publica:
        # O remetente tem de ser um seguidor aceite da conta privada.
        seguimento_aceite = Follow.query.filter_by(
            follower_id=from_user,
            followed_id=to_user
        ).first()

        if not seguimento_aceite:
            return jsonify({
                "error": (
                    "Esta conta é privada. "
                    "Tens de enviar um pedido para seguir e aguardar "
                    "que seja aceite antes de poderes enviar mensagens."
                ),
                "is_private": True,
                "requires_follow_approval": True
            }), 403

    # ================= VALIDAR RESPOSTA =================

    if reply_to_id is not None:
        reply_to_id = str(reply_to_id).strip()

        if not reply_to_id:
            return jsonify(
                error="Mensagem original inválida."
            ), 400

        mensagem_original = db.session.get(Message, reply_to_id)

        if mensagem_original is None:
            return jsonify(
                error="A mensagem a que queres responder já não existe."
            ), 404

        participantes = {
            mensagem_original.from_user_id,
            mensagem_original.to_user_id
        }

        if participantes != {from_user, to_user}:
            return jsonify(
                error="Só podes responder a mensagens desta conversa."
            ), 403

        original_apagada = MessageDeletedForEveryone.query.filter_by(
            message_id=mensagem_original.id
        ).first()

        if original_apagada:
            return jsonify(
                error="Não podes responder a uma mensagem apagada."
            ), 400

    # ================= MODERAÇÃO AERON AI =================
    decisao = _aeron_moderar_conteudo(remetente, texto, "mensagem privada")
    if decisao and not decisao.get("allowed", True):
        return jsonify(status="blocked", error=decisao.get("message", "A mensagem viola as regras da comunidade."), moderation=decisao), 422

    # ================= OBTER OU CRIAR CONVERSA =================

    menor, maior = sorted((from_user, to_user))

    try:
        conversa = MessageConversation.query.filter_by(
            user1_id=menor,
            user2_id=maior
        ).with_for_update().first()

        if conversa is None:

            mensagem_antiga = Message.query.filter(
                db.or_(
                    db.and_(
                        Message.from_user_id == from_user,
                        Message.to_user_id == to_user
                    ),
                    db.and_(
                        Message.from_user_id == to_user,
                        Message.to_user_id == from_user
                    )
                )
            ).first()

            if mensagem_antiga:
                conversa = MessageConversation(
                    user1_id=menor,
                    user2_id=maior,
                    requested_by_id=mensagem_antiga.from_user_id,
                    status="accepted",
                    accepted_at=datetime.utcnow()
                )
            else:
                conversa = MessageConversation(
                    user1_id=menor,
                    user2_id=maior,
                    requested_by_id=from_user,
                    status="pending"
                )

            db.session.add(conversa)
            db.session.flush()

        # ================= VERIFICAR ESTADO DA CONVERSA =================

        if conversa.status == "blocked":
            db.session.rollback()

            return jsonify(
                error="Esta conversa está bloqueada."
            ), 403

        if conversa.status == "pending":

            if conversa.requested_by_id != from_user:
                db.session.rollback()

                return jsonify(
                    error="Tens de aceitar o pedido antes de responder."
                ), 403

            ja_enviou = Message.query.filter_by(
                from_user_id=from_user,
                to_user_id=to_user
            ).first()

            if ja_enviou:
                db.session.rollback()

                return jsonify(
                    error=(
                        "O teu pedido já foi enviado. "
                        "Aguarda que o destinatário o aceite."
                    )
                ), 403

        # ================= CRIAR MENSAGEM =================

        mensagem = Message(
            id=str(uuid.uuid4()),
            from_user_id=from_user,
            to_user_id=to_user,
            texto=texto,
            lida=False
        )

        db.session.add(mensagem)
        db.session.flush()

        # ================= GUARDAR RESPOSTA =================

        if mensagem_original is not None:
            db.session.add(
                MessageReply(
                    message_id=mensagem.id,
                    reply_to_message_id=mensagem_original.id
                )
            )

        # ================= CRIAR NOTIFICAÇÃO =================

        db.session.add(Notification(
            id=str(uuid.uuid4()),
            user_id=to_user,
            tipo="message",
            origem_id=from_user
        ))

        db.session.commit()

        return jsonify(
            status="ok",
            message_id=mensagem.id,
            conversation_status=conversa.status,
            requested_by_id=conversa.requested_by_id
        ), 201

    except Exception:
        db.session.rollback()

        app.logger.exception(
            "Erro ao enviar mensagem"
        )

        return jsonify(
            error="Não foi possível enviar a mensagem."
        ), 500

#================= CONVERSA =================
# ============================================================
# CONVERSA — HISTÓRICO, ELIMINAÇÕES E REAÇÕES
# ============================================================

# ============================================================
# CONVERSA — HISTÓRICO, ELIMINAÇÕES, REAÇÕES E RESPOSTAS
# ============================================================

@app.route("/messages/<int:user1>/<int:user2>", methods=["GET"])
def conversa(user1, user2):

    utilizador = mobile_user_atual()
    if not utilizador:
        return jsonify(error="Inicia sessão para consultar mensagens."), 401
    if int(utilizador.id) != user1:
        return jsonify(error="Só podes abrir a conversa na tua própria conta."), 403
    if user1 == user2:
        return jsonify(error="Conversa inválida."), 400
    if existe_bloqueio(user1, user2):
        return jsonify(error="Esta conversa está bloqueada."), 403

    if not db.session.get(User, user1) or not db.session.get(User, user2):
        return jsonify(error="Utilizador não encontrado"), 404

    try:
        # Abrir o histórico é o evento de entrega/leitura: receber no servidor
        # ou aparecer apenas na lista de conversas não marca como visto.
        agora_leitura = datetime.utcnow()
        Message.query.filter_by(to_user_id=user1, from_user_id=user2, lida=False).update(
            {"lida": True, "read_at": agora_leitura, "delivered_at": agora_leitura},
            synchronize_session=False
        )
        Message.query.filter_by(to_user_id=user1, from_user_id=user2, delivered_at=None).update(
            {"delivered_at": agora_leitura}, synchronize_session=False
        )
        db.session.commit()
        msgs = Message.query.filter(
            db.or_(
                db.and_(
                    Message.from_user_id == user1,
                    Message.to_user_id == user2
                ),
                db.and_(
                    Message.from_user_id == user2,
                    Message.to_user_id == user1
                )
            )
        ).order_by(Message.data.asc()).all()

        ocultadas = {
            row.message_id
            for row in MessageHidden.query.filter_by(
                user_id=user1
            ).all()
        }

        apagadas_todos = {
            row.message_id
            for row in MessageDeletedForEveryone.query.all()
        }

        # Só precisamos das mensagens visíveis para este utilizador.
        ids_mensagens = [
            m.id for m in msgs if m.id not in ocultadas
        ]

        # ---------------- REAÇÕES ----------------

        reacoes_por_mensagem = {}

        if ids_mensagens:
            reacoes = MessageReaction.query.filter(
                MessageReaction.message_id.in_(ids_mensagens)
            ).all()

            for reacao in reacoes:
                if reacao.message_id in apagadas_todos:
                    continue

                agrupamento = reacoes_por_mensagem.setdefault(
                    reacao.message_id, {}
                )

                agrupamento[reacao.emoji] = (
                    agrupamento.get(reacao.emoji, 0) + 1
                )

        # ---------------- RESPOSTAS ----------------

        respostas = {}

        if ids_mensagens:
            registos_resposta = MessageReply.query.filter(
                MessageReply.message_id.in_(ids_mensagens)
            ).all()

            respostas = {
                r.message_id: r.reply_to_message_id
                for r in registos_resposta
            }

        mensagens_por_id = {m.id: m for m in msgs}

        res = []

        for m in msgs:

            if m.id in ocultadas:
                continue

            apagada = m.id in apagadas_todos

            # Mensagem original citada, caso exista.
            original_id = respostas.get(m.id)
            original = mensagens_por_id.get(original_id)
            reply_to = None

            if original is not None:
                original_apagada = original.id in apagadas_todos

                reply_to = {
                    "id": original.id,
                    "from": original.from_user_id,
                    "texto": (
                        "ⓘ Esta mensagem foi apagada!"
                        if original_apagada
                        else original.texto
                    )
                }

            res.append({
                "id": m.id,
                "from": m.from_user_id,
                "to": m.to_user_id,
                "texto": (
                    "ⓘ Esta mensagem foi apagada!"
                    if apagada
                    else m.texto
                ),
                "data": (
                    m.data.strftime("%d/%m/%Y %H:%M")
                    if m.data
                    else ""
                ),
                "lida": bool(m.lida),
                "read_at": m.read_at.isoformat() if getattr(m, "read_at", None) else None,
                "delivered_at": m.delivered_at.isoformat() if getattr(m, "delivered_at", None) else None,
                "status": "vista" if m.lida else ("entregue" if m.delivered_at else "enviada"),
                "tipo": getattr(m, "tipo", "text") or "text",
                "media_url": ("/messages/media/" + m.id if getattr(m, "media_url", None) and not (getattr(m, "view_once", False) and m.opened_at and user1 == m.to_user_id) else None),
                "view_once": bool(getattr(m, "view_once", False)),
                "opened_at": m.opened_at.isoformat() if getattr(m, "opened_at", None) else None,
                "deleted_for_everyone": apagada,
                "reactions": [
                    {
                        "emoji": emoji,
                        "count": quantidade
                    }
                    for emoji, quantidade
                    in reacoes_por_mensagem.get(m.id, {}).items()
                ],
                "reply_to": reply_to
            })

        return jsonify(res), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao carregar histórico de mensagens")

        return jsonify(
            error="Não foi possível carregar a conversa."
        ), 500

#================= MENSAGENS NÃO LIDAS =================
@app.route("/messages/unread/<int:user_id>", methods=["GET"])
def mensagens_nao_lidas(user_id):

    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    if user.id != user_id:
        return jsonify(error="Sem permissão."), 403

    # Buscar mensagens não lidas
    msgs = Message.query.filter_by(
        to_user_id=user_id,
        lida=False
    ).all()

    total = 0
    for m in msgs:
        # 🔒 ignora mensagens de utilizadores bloqueados
        if not existe_bloqueio(user_id, m.from_user_id):
            total += 1

    return jsonify(total=total)

#================= MARCAR COMO LIDAS =================
@app.route("/messages/read/<int:user_id>/<int:from_user>", methods=["POST"])
def marcar_lidas(user_id, from_user):

    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    if user.id != user_id:
        return jsonify(error="Sem permissão."), 403

    # 🔒 BLOQUEIO → não mexe nas mensagens
    if existe_bloqueio(user_id, from_user):
        return jsonify(status="bloqueado")

    agora = datetime.utcnow()
    Message.query.filter_by(
        to_user_id=user_id,
        from_user_id=from_user,
        lida=False
    ).update({"lida": True, "read_at": agora, "delivered_at": agora})

    db.session.commit()
    return jsonify(status="ok")

# ================= OBTER PERFIL =================
@app.route("/users/<int:user_id>", methods=["GET"])
def obter_user(user_id):

    user = User.query.get(user_id)

    if not user or user.apagado:
        return jsonify(error="Utilizador não encontrado"), 404

    return jsonify({
        "id": user.id,
        "username": user.username,
        "apelido": user.nome,
        "avatar": user.avatar,
        "banner": user.banner,
        "moedas": user.moedas,
        "bio": user.bio
    })
# ================= ATUALIZAR PERFIL =================
# ================= ATUALIZAR PERFIL =================
@app.route("/users/update", methods=["POST"])
def atualizar_perfil():
    data = request.get_json(silent=True)

    if not isinstance(data, dict):
        return jsonify(error="Dados inválidos"), 400

    # O Tkinter envia user_id, não id
    user_id = data.get("user_id") or data.get("id")

    if user_id is None:
        return jsonify(error="ID do utilizador em falta"), 400

    user = db.session.get(User, user_id)

    if not user or user.apagado:
        return jsonify(error="Utilizador não encontrado"), 404

    # ================= USERNAME =================
    if "username" in data:
        username = (data.get("username") or "").strip().lower()

        if not username:
            return jsonify(error="Username inválido"), 400

        existente = User.query.filter(
            User.username == username,
            User.id != user.id
        ).first()

        if existente:
            return jsonify(error="Username já em uso"), 409

        user.username = username

    # ================= APELIDO =================
    if "apelido" in data:
        user.nome = (data.get("apelido") or "").strip()

    # ================= BIOGRAFIA =================
    if "bio" in data:
        bio = data.get("bio")

        if not isinstance(bio, str):
            return jsonify(error="Biografia inválida"), 400

        bio = bio.strip()

        if len(bio) > 175:
            return jsonify(error="Máximo de 175 caracteres"), 400

        user.bio = bio

    # ================= AVATAR =================
    if data.get("avatar"):
        user.avatar = data["avatar"]

    # ================= BANNER =================
    if data.get("banner"):
        user.banner = data["banner"]

    # ================= GUARDAR NA BASE DE DADOS =================
    try:
        db.session.commit()

        # Confirmar o valor efetivamente guardado
        db.session.refresh(user)

        return jsonify(
            status="ok",
            user_id=user.id,
            bio=user.bio or "",
            username=user.username,
            apelido=user.nome or ""
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao guardar perfil")

        return jsonify(
            error="Erro ao guardar o perfil na base de dados"
        ), 500
# ================= LOJA DE AVATARES =================

AVATARES_LOJA = [
    "1000135271",
    "1000135272",
    "1000135273",
    "1000135282",
    "1000135288",
    "1000135289",
    "1000135290"
]

PRECO_AVATAR = 250  # moedas por avatar

# ================= BANNERS LOJA =================
BANNERS_LOJA = [
    "1000135250",
    "1000135255",
    "1000135291",
    "1000135292"
]

PRECO_BANNER = 500

@app.route("/avatars/loja", methods=["GET"])
def listar_loja_avatares():
    return jsonify({
        "avatares": AVATARES_LOJA,
        "preco": PRECO_AVATAR
    })

@app.route("/banners/loja", methods=["GET"])
def listar_loja_banners():
    return jsonify({
        "banners": BANNERS_LOJA,
        "preco": PRECO_BANNER
    })


@app.route("/avatars/comprar", methods=["POST"])
def comprar_avatar():
    data = request.get_json(force=True)

    user_id = data.get("user_id")
    avatar_id = data.get("avatar")

    if not user_id or not avatar_id:
        return jsonify(error="Dados inválidos"), 400

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="Utilizador não encontrado"), 404

    # 🔥 buscar comprados
    comprados = json.loads(user.avatares_comprados or "[]")

    # ✅ já comprou → só equipa
    if avatar_id in comprados:
        user.avatar = avatar_id
        db.session.commit()

        return jsonify(
            status="equipado",
            novo_avatar=user.avatar,
            moedas_restantes=user.moedas
        )

    # 💰 PREÇO DINÂMICO
    if len(comprados) == 0:
        preco = 250
    else:
        preco = 500

    # ❌ dinheiro insuficiente
    if user.moedas < preco:
        return jsonify(error="Moedas insuficientes"), 403

    # 💸 descontar moedas
    user.moedas -= preco

    # 🧠 guardar compra
    comprados.append(avatar_id)
    user.avatares_comprados = json.dumps(comprados)

    # 🖼️ equipar automaticamente
    user.avatar = avatar_id

    db.session.commit()

    return jsonify(
        status="comprado",
        novo_avatar=user.avatar,
        moedas_restantes=user.moedas
    )


@app.route("/banners/comprar", methods=["POST"])
def comprar_banner():
    data = request.get_json(force=True)

    user_id = data.get("user_id")
    banner_id = data.get("banner")

    if not user_id or not banner_id:
        return jsonify(error="Dados inválidos"), 400

    if banner_id not in BANNERS_LOJA:
        return jsonify(error="Banner inválido"), 400

    user = User.query.get(user_id)
    if not user or user.apagado:
        return jsonify(error="Utilizador não encontrado"), 404

    # 📦 Lista de banners comprados
    import json
    comprados = json.loads(user.banners_comprados or "[]")

    # ===============================
    # ✅ JÁ COMPROU → só equipa
    # ===============================
    if banner_id in comprados:
        user.banner = banner_id
        db.session.commit()

        return jsonify(
            status="equipado",
            novo_banner=user.banner,
            moedas_restantes=user.moedas
        )

    # ===============================
    # 💰 PREÇO DINÂMICO
    # ===============================
    if len(comprados) == 0:
        preco = 250
    else:
        preco = 500

    print("PREÇO:", preco)
    print("MOEDAS:", user.moedas)

    # ===============================
    # ❌ MOEDAS INSUFICIENTES
    # ===============================
    if int(user.moedas) < int(preco):
        return jsonify(error="Moedas insuficientes"), 403

    # ===============================
    # 💸 DESCONTAR + GUARDAR
    # ===============================
    user.moedas -= preco
    comprados.append(banner_id)

    user.banners_comprados = json.dumps(comprados)

    # 🎯 EQUIPAR AUTOMATICAMENTE
    user.banner = banner_id

    db.session.commit()

    return jsonify(
        status="comprado",
        novo_banner=user.banner,
        moedas_restantes=user.moedas
    )
# ================= ATUALIZAR MOEDAS =================
@app.route("/users/moedas", methods=["POST"])
def atualizar_moedas():

    data = request.get_json(force=True)

    user_id = data.get("user_id")
    moedas = data.get("moedas")

    if user_id is None or moedas is None:
        return jsonify(error="Dados inválidos"), 400

    user = User.query.get(user_id)

    if not user or user.apagado:
        return jsonify(error="Utilizador não encontrado"), 404

    print("ATUALIZAR MOEDAS:", user_id, "->", moedas)

    user.moedas = int(moedas)
    db.session.commit()

    return jsonify(
        status="ok",
        moedas=user.moedas
    )

@app.route("/users/add-moedas", methods=["POST"])
def adicionar_moedas():
    data = request.get_json()

    user_id = data.get("user_id")
    moedas = data.get("moedas", 0)

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    user.moedas += int(moedas)

    db.session.commit()

    return jsonify({
        "status": "ok",
        "moedas": user.moedas
    })

@app.route('/banner/<path:filename>')
def servir_banner(filename):
    """Serve banners quer a BD guarde o nome com extensão quer sem ela."""
    pasta = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'static', 'banners')
    filename = os.path.basename(filename.replace('\\', '/'))
    print("A SERVIR BANNER:", filename)

    candidatos = [filename] if os.path.splitext(filename)[1] else [filename + ext for ext in ('.png', '.jpg', '.jpeg', '.webp')]
    for nome in candidatos:
        caminho = os.path.join(pasta, nome)
        if os.path.isfile(caminho):
            return send_from_directory(pasta, nome, conditional=True, max_age=300)

    return "Banner não encontrado", 404

# =========================================================
# ADMIN
# =========================================================

@app.route("/admin/promote", methods=["POST"])
def promote_user():
    
    data = request.get_json(force=True)
    
    admin_id = data.get("admin_id")
    
    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403
    
    target = data.get("user_id")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    # 🔥 FORÇAR INT SEMPRE
    try:
        user_id = int(target)
    except:
        return jsonify(error="ID inválido"), 400

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    user.role = "admin"
    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="promote",
        target_type="user",
        target_id=user.id,
        description=f"Utilizador {user.username} promovido a administrador"
    )

    return jsonify(status="ok", msg=f"{user.username} agora é admin")
    
# =========================================================
# REMOVER ADMIN
# =========================================================

@app.route("/admin/demote", methods=["POST"])
def demote_user():

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")
    target_id = data.get("user_id")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(target_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    # impedir remover a si próprio
    if user.id == int(admin_id):
        return jsonify(
            error="Não podes remover o teu próprio admin"
        ), 403

    user.role = "user"
    
    db.session.commit()
    
    registar_acao_admin(
        admin_id=admin_id,
        action="demote",
        target_type="user",
        target_id=user.id,
        description=f"Administrador {user.username} deixou de ser administrador"
        )
        
    return jsonify(status="ok")
# =========================================================
# LOGS ADMIN
# =========================================================

class AdminLog(db.Model):

    __tablename__ = "admin_logs"

    id = db.Column(db.String, primary_key=True)

    admin_id = db.Column(db.Integer)
    alvo_id = db.Column(db.Integer)

    acao = db.Column(db.String(100))
    motivo = db.Column(db.String(255))

    data = db.Column(
        db.DateTime,
        default=datetime.utcnow
    )


# =========================================================
# SISTEMA IA
# =========================================================

IA_SUSPENSOES = {
    1: timedelta(hours=3),
    2: timedelta(hours=12),
    3: timedelta(days=1),
    4: timedelta(days=3),
    5: timedelta(days=7),
}

def verificar_ban_ia(user):

    # 🔴 BANIMENTO PERMANENTE
    if user.ia_banido:
        return {
            "status": "banido",
            "remaining": None
        }

    # 🟡 SUSPENSÃO TEMPORÁRIA
    if user.ia_suspenso_ate:

        remaining = (user.ia_suspenso_ate - datetime.utcnow()).total_seconds()

        if remaining > 0:
            return {
                "status": "suspenso",
                "remaining": int(remaining)
            }

        # auto unlock
        user.ia_suspenso_ate = None
        db.session.commit()

    # 🟢 LIBERADO
    return {
        "status": "ativo",
        "remaining": 0
    }
# =========================================================
# ADMIN APAGAR POST
# =========================================================

@app.route("/admin/posts/<post_id>", methods=["DELETE"])
def admin_delete_post(post_id):

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    post = Post.query.get(post_id)

    if not post:
        return jsonify(error="Post não encontrado"), 404

    # apagar likes
    Like.query.filter_by(
        post_id=post.id
    ).delete()

    # apagar comentários
    Comment.query.filter_by(
        post_id=post.id
    ).delete()

    # apagar notificações
    Notification.query.filter_by(
        post_id=post.id
    ).delete()

    post_id_registo = post.id
    db.session.delete(post)
    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="post_removed",
        target_type="post",
        target_id=post_id_registo,
        description=f"Post {post_id_registo} removido pelo administrador"
    )

    return jsonify(status="ok")
    
# =========================================================
# ADMIN APAGAR COMENTÁRIO
# =========================================================

@app.route("/admin/comments/<comment_id>", methods=["DELETE"])
def admin_delete_comment(comment_id):

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    comment = Comment.query.get(comment_id)

    if not comment:
        return jsonify(error="Comentário não encontrado"), 404

    comment_id_registo = comment.id
    CommentLike.query.filter_by(comment_id=comment.id).delete()

    db.session.delete(comment)
    db.session.commit()
    
    registar_acao_admin(
        admin_id=admin_id,
        action="comment_removed",
        target_type="comment",
        target_id=comment_id_registo,
        description=f"Comentário {comment_id_registo} removido pelo administrador"
    )
    
    return jsonify(status="ok")
    
# =========================================================
# BANIR USER
# =========================================================

@app.route("/admin/ban/<int:user_id>", methods=["POST"])
def admin_ban_user(user_id):

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")
    motivo = data.get("motivo", "Violação das regras")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    
    if user.role == "admin":
        return jsonify(
            error="Não podes banir outro admin"
        ), 403

    # =========================================
    # BANIMENTO
    # =========================================

    user.banido = True
    user.email_banido = True
    user.ban_reason = motivo

    # =========================================
    # APAGAR POSTS
    # =========================================

    posts = Post.query.filter_by(
        autor_id=user.id
    ).all()

    for p in posts:

        Like.query.filter_by(
            post_id=p.id
        ).delete()

        Comment.query.filter_by(
            post_id=p.id
        ).delete()

        Notification.query.filter_by(
            post_id=p.id
        ).delete()

        db.session.delete(p)

    # =========================================
    # APAGAR COMENTÁRIOS
    # =========================================

    Comment.query.filter_by(
        autor_id=user.id
    ).delete()

    # =========================================
    # APAGAR LIKES
    # =========================================

    Like.query.filter_by(
        user_id=user.id
    ).delete()

    CommentLike.query.filter_by(
        user_id=user.id
    ).delete()

    # =========================================
    # APAGAR MENSAGENS
    # =========================================

    Message.query.filter(
        db.or_(
            Message.from_user_id == user.id,
            Message.to_user_id == user.id
        )
    ).delete()

    # =========================================
    # APAGAR FOLLOWS
    # =========================================

    Follow.query.filter(
        db.or_(
            Follow.follower_id == user.id,
            Follow.followed_id == user.id
        )
    ).delete()

    # =========================================
    # APAGAR NOTIFICAÇÕES
    # =========================================

    Notification.query.filter(
        db.or_(
            Notification.user_id == user.id,
            Notification.origem_id == user.id
        )
    ).delete()

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="ban",
        target_type="user",
        target_id=user.id,
        description=f"Utilizador {user.username} banido. Motivo: {motivo}"
    )

    return jsonify(status="ok")


# =========================================================
# DESBANIR USER
# =========================================================

@app.route("/admin/unban/<int:user_id>", methods=["POST"])
def admin_unban_user(user_id):

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    user.banido = False
    user.email_banido = False
    user.ban_reason = None

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="unban",
        target_type="user",
        target_id=user.id,
        description=f"Utilizador {user.username} desbanido"
    )

    return jsonify(status="ok")
    
# =========================================================
# BLOQUEAR USER
# =========================================================

@app.route("/admin/block/<int:user_id>", methods=["POST"])
def admin_block_user(user_id):

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")
    dias = int(data.get("dias", 7))

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    user.bloqueado = True
    user.bloqueado_ate = (
        datetime.utcnow() + timedelta(days=dias)
    )

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="block_user",
        target_type="user",
        target_id=user.id,
        description=f"Utilizador {user.username} bloqueado durante {dias} dias"
    )

    return jsonify(status="ok")
    
# =========================================================
# DESBLOQUEAR USER
# =========================================================

@app.route("/admin/unblock/<int:user_id>", methods=["POST"])
def admin_unblock_user(user_id):

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    user.bloqueado = False
    user.bloqueado_ate = None

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="unblock_user",
        target_type="user",
        target_id=user.id,
        description=f"Utilizador {user.username} desbloqueado"
    )

    return jsonify(status="ok")
    
# =========================================================
# SUSPENDER IA
# =========================================================

@app.route("/admin/suspend-ia/<int:user_id>", methods=["POST"])
def suspend_ia(user_id):

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")
    tempo = data.get("horas")  # vem tipo "3 horas"

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    # 🔥 CONVERSOR DO TEU COMBOBOX
    def converter_tempo(txt):

        if not txt:
            return 0

        txt = txt.lower().strip()

        if "permanente" in txt:
            return -1

        if "semana" in txt:
            return int(txt.split()[0]) * 24 * 7

        if "dia" in txt:
            return int(txt.split()[0]) * 24

        if "hora" in txt:
            return int(txt.split()[0])

        return 0

    horas = converter_tempo(tempo)

    # ⛔ validação
    if horas == 0:
        return jsonify(error="Tempo inválido"), 400

    # ♾ permanente
    if horas == -1:
        user.ia_banido = True
        user.ia_suspenso_ate = None

        db.session.commit()
        
        registar_acao_admin(
            admin_id=admin_id,
            action="ban_ia",
            target_type="user",
            target_id=user.id,
            description=f"IA banida permanentemente para {user.username}"
        )

        return jsonify(status="banido")

    # ⏳ suspensão normal
    user.ia_banido = False
    user.ia_suspenso_ate = datetime.utcnow() + timedelta(hours=horas)

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="suspension",
        target_type="user",
        target_id=user.id,
        description=f"IA suspensa para {user.username} durante {horas} horas"
    )

    return jsonify(
        status="suspenso",
        horas=horas,
        remaining=horas * 3600
    )
# =========================================================
# DESSUSPENDER IA
# =========================================================

@app.route("/admin/unsuspend-ia/<int:user_id>", methods=["POST"])
def admin_unsuspend_ia(user_id):

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    user.ia_suspenso_ate = None

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="unsuspend",
        target_type="user",
        target_id=user.id,
        description=f"Suspensão da IA removida para {user.username}"
    )

    return jsonify(status="ok")
    
# =========================================================
# BANIR IA PERMANENTE
# =========================================================
@app.route("/admin/ban-ia/<int:user_id>", methods=["POST"])
def ban_ia(user_id):

    data = request.get_json(force=True)
    admin_id = session.get("user_id")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    # 🔴 BAN PERMANENTE
    user.ia_banido = True
    user.ia_suspenso_ate = None

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="ban_ia",
        target_type="user",
        target_id=user.id,
        description=f"IA banida permanentemente para {user.username}"
    )

    return jsonify(status="banido")

# =========================================================
# DESBANIR IA
# =========================================================

@app.route("/admin/unban-ia/<int:user_id>", methods=["POST"])
def admin_unban_ia(user_id):

    data = request.get_json(force=True)

    admin_id = data.get("admin_id")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    user.ia_banido = False
    user.warning_count = 0
    user.ia_ban_reason = None

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="unban_ia",
        target_type="user",
        target_id=user.id,
        description=f"Banimento da IA removido para {user.username}"
    )

    return jsonify(status="ok")

@app.route("/admin/add-moedas", methods=["POST"])
def admin_add_moedas():

    data = request.get_json(force=True)

    admin_id = session.get("user_id")
    user_id = data.get("user_id")
    try:
        moedas = int(data.get("moedas", 0))
        user_id = int(user_id)
    except (TypeError, ValueError):
        return jsonify(error="Indica um ID e uma quantidade de moedas válidos"), 400
    if moedas <= 0 or moedas > 100000000:
        return jsonify(error="A quantidade de moedas deve ser superior a zero e não pode ultrapassar 100.000.000"), 400

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    user.moedas += moedas

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="coins_adjusted",
        target_type="user",
        target_id=user.id,
        description=f"Saldo de moedas de {user.username} ajustado em {moedas}"
    )

    return jsonify(
        status="ok",
        moedas=user.moedas
    )

@app.route("/admin/toggle-public", methods=["POST"])
def toggle_public_admin():

    data = request.get_json(force=True)

    admin_id = session.get("user_id")
    visible = bool(data.get("visible"))

    user = User.query.get(admin_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user.mostrar_publicamente = visible

    db.session.commit()

    return jsonify(
        status="ok",
        visible=user.mostrar_publicamente
    )

@app.route("/users/list", methods=["GET"])
def listar_users():

    users = User.query.filter_by(
        apagado=False
    ).all()

    res = []

    for u in users:

        res.append({
            "id": u.id,
            "username": u.username,
            "avatar": u.avatar,
            "role": u.role
        })

    return jsonify(res)

# =========================================================
# LISTAR ADMINISTRADORES
# =========================================================

@app.route("/admin/admins", methods=["GET"])
def listar_admins_admin():
    requester = mobile_user_atual()
    if not requester or not _aeron_is_admin(requester):
        return "Acesso reservado a administradores.", 403

    try:
        admins = (User.query.filter_by(role="admin")
                  .order_by(User.id.asc()).all())
        linhas = []
        for admin in admins:
            total_tickets = Ticket.query.filter_by(admin_id=admin.id).count()
            rating = db.session.query(
                func.avg(Ticket.rating), func.count(Ticket.rating)
            ).filter(Ticket.admin_id == admin.id,
                     Ticket.rating.isnot(None)).first()
            media = float(rating[0]) if rating and rating[0] is not None else 0
            avaliacoes = int(rating[1] or 0) if rating else 0
            codigo = escape(str(getattr(admin, "admin_code", None) or "—"))
            username = escape(str(admin.username or "Sem nome"))
            linhas.append(
                f"<tr><td>#{admin.id}</td><td>{username}</td><td>{codigo}</td>"
                f"<td>{total_tickets}</td><td>{media:.2f} / 5 ({avaliacoes})</td>"
                f"<td><a href='/admin/stats?admin_id={admin.id}'>Ver estatísticas</a></td></tr>"
            )
        tabela = "".join(linhas) or "<tr><td colspan='6'>Ainda não existem administradores.</td></tr>"
        return f'''<!doctype html><html lang="pt"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>AERON · Administradores</title>
<style>*{{box-sizing:border-box}}body{{margin:0;padding:28px;background:#0f172a;color:#e5e7eb;font-family:Arial}}main{{max-width:1100px;margin:auto}}h1{{color:#f87171}}.panel{{background:#111827;border:1px solid #334155;border-radius:16px;padding:20px;overflow:auto}}table{{width:100%;border-collapse:collapse;min-width:650px}}th,td{{padding:13px;text-align:left;border-bottom:1px solid #334155}}th{{color:#fca5a5}}a{{color:#fbbf24}}.back{{display:inline-block;margin-bottom:20px}}</style></head><body><main><a class="back" href="/admin">← Voltar ao painel</a><h1>👮 Administradores AERON</h1><p>Olá, {escape(str(requester.username or 'Administrador'))}. Esta lista utiliza a tua sessão autenticada.</p><div class="panel"><table><thead><tr><th>ID</th><th>Utilizador</th><th>Código</th><th>Tickets</th><th>Avaliação</th><th>Detalhes</th></tr></thead><tbody>{tabela}</tbody></table></div></main></body></html>'''
    except Exception as exc:
        app.logger.exception("Erro ao abrir /admin/admins")
        return "Não foi possível carregar os administradores. Consulta os logs do servidor.", 500

@app.route("/admins", methods=["GET"])
def listar_admins_publico():

    admins = User.query.filter_by(
        role="admin",
        mostrar_publicamente=True
    ).all()

    res = []

    for u in admins:
        res.append({
            "id": u.id,
            "username": u.username,
            "nome": u.nome,
            "avatar": u.avatar,
            "banner": u.banner,
            "bio": u.bio
        })

    return jsonify(res)

def is_admin(user_id=None):

    if user_id is None:
        user_id = session.get("user_id")

    if not user_id:
        return False

    try:
        user_id = int(user_id)
    except:
        return False

    user = User.query.get(user_id)

    if not user:
        return False

    # 👑 OWNER FIXO POR ID
    if user.id == 1:
        return True

    return user.role == "admin"
                
@app.route("/admin/delete-user/<int:user_id>", methods=["DELETE"])
def admin_delete_user(user_id):

    data = request.get_json(force=True)
    admin_id = session.get("user_id")

    # 🔒 só admin
    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    # 🚫 impedir apagar outro admin (opcional)
    if user.role == "admin":
        return jsonify(error="Não podes apagar outro admin"), 403

    # ===============================
    # 🧹 LIMPEZA COMPLETA (igual ao ban)
    # ===============================

    Post.query.filter_by(autor_id=user.id).delete()

    Comment.query.filter_by(autor_id=user.id).delete()

    Like.query.filter_by(user_id=user.id).delete()

    CommentLike.query.filter_by(user_id=user.id).delete()

    Message.query.filter(
        db.or_(
            Message.from_user_id == user.id,
            Message.to_user_id == user.id
        )
    ).delete()

    Follow.query.filter(
        db.or_(
            Follow.follower_id == user.id,
            Follow.followed_id == user.id
        )
    ).delete()

    Notification.query.filter(
        db.or_(
            Notification.user_id == user.id,
            Notification.origem_id == user.id
        )
    ).delete()

    # 🗑 apagar user e registar a ação antes de perder o nome de utilizador.
    username_apagado = user.username or f"utilizador #{user.id}"
    db.session.delete(user)
    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="user_deleted",
        target_type="user",
        target_id=user_id,
        description=f"Conta {username_apagado} apagada pelo administrador"
    )

    return jsonify(status="ok")

@app.route("/admin/avisar-user", methods=["POST"])
def avisar_user():

    data = request.get_json(force=True)

    admin_id = session.get("user_id")
    user_id = data.get("user_id")
    motivo = (data.get("motivo") or "").strip()

    # 🔒 valida admin
    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    if not motivo:
        return jsonify(error="Motivo obrigatório"), 400

    # ===============================
    # 📌 incrementar contador de avisos
    # ===============================
    user.avisos += 1

    # ===============================
    # 🔔 criar notificação
    # ===============================
    db.session.add(Notification(
        id=str(uuid.uuid4()),
        user_id=user.id,
        tipo="admin_warning",
        origem_id=admin_id,
        post_id=None,
        comment_id=None
    ))

    db.session.commit()

    registar_acao_admin(
        admin_id=admin_id,
        action="warning",
        target_type="user",
        target_id=user.id,
        description=f"Aviso enviado a {user.username}. Motivo: {motivo}"
    )

    return jsonify(
        status="ok",
        msg="Aviso enviado"
    )

@app.route("/ia/status/<int:user_id>", methods=["GET"])
def ia_status(user_id):

    user = User.query.get(user_id)

    if not user:
        return jsonify(error="User não encontrado"), 404

    if user.ia_banido:
        return jsonify(status="banido")

    if user.ia_suspenso_ate:
        remaining = (user.ia_suspenso_ate - datetime.utcnow()).total_seconds()

        if remaining > 0:
            return jsonify(
                status="suspenso",
                remaining=int(remaining)
            )

    return jsonify(status="ativo")

@app.route("/comments/<comment_id>", methods=["DELETE"])
def apagar_comentario(comment_id):

    data = request.get_json(force=True)

    user_id = data.get("user_id")

    if not user_id:
        return jsonify(error="User inválido"), 400

    comment = Comment.query.get(comment_id)

    if not comment:
        return jsonify(error="Comentário não encontrado"), 404

    # 🔒 Apenas autor ou admin
    if comment.autor_id != user_id and not is_admin(user_id):
        return jsonify(error="Sem permissão"), 403

    # apagar likes
    CommentLike.query.filter_by(
        comment_id=comment.id
    ).delete()

    # apagar notificações
    Notification.query.filter_by(
        comment_id=comment.id
    ).delete()

    db.session.delete(comment)

    db.session.commit()

    return jsonify(status="ok")

@app.route("/login/google")
def login_google():
    if not os.environ.get("GOOGLE_CLIENT_ID") or not os.environ.get("GOOGLE_CLIENT_SECRET"):
        return "O login Google ainda não está configurado. Define GOOGLE_CLIENT_ID e GOOGLE_CLIENT_SECRET nas variáveis de ambiente do Render.", 503
    next_url = request.args.get("next", "/desktop/home")
    session["google_next"] = next_url if next_url in ("/desktop/home", "/mobile/home") else "/desktop/home"
    redirect_uri = url_for("google_callback", _external=True)
    return google.authorize_redirect(redirect_uri)
    
@app.route("/auth/google/callback")
def google_callback():

    google.authorize_access_token()

    resp = google.get("https://openidconnect.googleapis.com/v1/userinfo")
    info = resp.json()

    email = info["email"]
    google_name = info.get("name")
    google_picture = info.get("picture")

    if not info.get("email_verified"):
        return "A Google não confirmou este endereço de email.", 403

    user = User.query.filter_by(email=email).first()

    session_token = None
    next_url = session.get("google_next", "/desktop/home")

    if user and (user.apagado or user.banido):
        return "Esta conta não pode iniciar sessão.", 403

    if user and user.username:

        # Sessão Flask
        session.clear()
        session["user_id"] = user.id
        session["security_user"] = user.id
        session["google_next"] = next_url
        session.permanent = True

        # Atualizar último login
        user.last_login = datetime.utcnow()

        # Registar atividade
        adicionar_atividade(
            user.id,
            "login",
            "Novo início de sessão com Google",
            "",
            "",
            "user"
        )

        # Criar sessão
        session_token = secrets.token_hex(32)

        nova_sessao = UserSession(
            user_id=user.id,
            session_token=session_token,
            platform="Google",
            ip_address=request.remote_addr,
            location="Desconhecida",
            remember_me=True,
            active=True
        )

        db.session.add(nova_sessao)
        db.session.commit()

    # 🔥 TOKEN ÚNICO PARA TKINTER
    global google_login_state

    google_login_state = {
        "logged": True,
        "exists": (
            user is not None
            and user.username is not None
        ),
        "id": (
            user.id
            if user and user.username
            else None
        ),
        "email": email,
        "username": (
            user.username
            if user else None
        ),
        "picture": google_picture,
        "google_name": google_name,
        "session_token": session_token
    }

    if not (user and user.username):
        session["google_pending_email"] = email
        session["google_pending_name"] = google_name or ""
        session["google_pending_picture"] = google_picture or ""
        return redirect("/google/complete")

    return redirect(next_url)

    return f"""
<!DOCTYPE html>
<html lang="pt">
<head>
<meta charset="UTF-8">
<title>Login concluído</title>

<style>
body {{
    margin:0;
    height:100vh;
    display:flex;
    justify-content:center;
    align-items:center;
    font-family:Arial;
    background:linear-gradient(135deg,#7dd3fc,#2563eb,#000);
    color:white;
}}

.card {{
    background:rgba(255,255,255,0.08);
    padding:40px;
    border-radius:20px;
    text-align:center;
}}

.btn {{
    padding:12px 22px;
    border:none;
    border-radius:12px;
    background:linear-gradient(90deg,#38bdf8,#1d4ed8);
    color:white;
    font-weight:bold;
    cursor:pointer;
}}
</style>
</head>

<body>

<div class="card">
    <h1>Login concluído</h1>
    <p>Enviar dados para o AERON?</p>

    <button class="btn">
    Já podes voltar ao AERON
</button>

</body>
</html>
"""
    
@app.route("/google/complete", methods=["GET", "POST"])
def google_complete():
    email = session.get("google_pending_email")
    if not email:
        return redirect("/desktop")
    if request.method == "POST":
        username = (request.form.get("username") or "").strip().lower()
        password = request.form.get("password") or ""
        if not re.fullmatch(r"(?=.{4,15}$)(?=(?:.*[a-z]){4,})[a-z0-9._]+", username):
            error = "O nome deve ter 4 a 15 caracteres e pelo menos 4 letras."
        elif not re.search(r"[A-Z]", password) or not re.search(r"[a-z]", password) or not re.search(r"\d", password) or not re.search(r"[^A-Za-z0-9]", password) or not 8 <= len(password) <= 30:
            error = "A password deve ter 8-30 caracteres, maiúscula, minúscula, número e símbolo."
        elif User.query.filter_by(username=username).first():
            error = "Esse nome de utilizador já está ocupado."
        elif User.query.filter_by(email=email).first():
            error = "Já existe uma conta com este email. Tenta iniciar sessão."
        else:
            user = User(username=username, email=email, password=hash_password(password), provider="google", google_name=session.get("google_pending_name"), google_picture=session.get("google_pending_picture"), avatar="default", banner="bannerdefault", avatares_comprados=json.dumps([]), banners_comprados=json.dumps([]), moedas=0, role="user")
            db.session.add(user); db.session.commit()
            if user.id == 1:
                user.role = "admin"; db.session.commit()
            next_url = session.get("google_next", "/desktop/home")
            session.clear(); session["user_id"] = user.id; session["security_user"] = user.id; session.permanent = True
            return redirect(next_url if next_url in ("/desktop/home", "/mobile/home") else "/desktop/home")
    else:
        error = ""
    return f'''<!doctype html><html lang="pt"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Concluir registo | AERON</title><body style="margin:0;min-height:100vh;display:grid;place-items:center;background:linear-gradient(135deg,#102d52,#071326,#02040a);font-family:Arial;color:#eef6ff"><form method="post" style="width:min(420px,90vw);padding:32px;background:#0d1b30;border:1px solid #38577b;border-radius:20px;box-shadow:0 25px 80px #0009"><h1 style="color:#a9d2ff">Concluir registo AERON</h1><p>Google confirmou o email <b>{escape(email)}</b>. Escolhe apenas o teu nome de utilizador e uma password para a AERON.</p><label>Nome de utilizador</label><input name="username" required minlength="4" maxlength="15" style="width:100%;padding:13px;margin:8px 0 16px;box-sizing:border-box"><label>Password</label><input name="password" type="password" required minlength="8" maxlength="30" style="width:100%;padding:13px;margin:8px 0 16px;box-sizing:border-box"><p style="color:#ffb4b4">{escape(error)}</p><button style="width:100%;padding:14px;background:#357bc2;color:white;border:0;border-radius:10px;font-weight:bold">REGISTAR NA AERON</button></form></body></html>'''

@app.route("/google-login/status")
def google_login_status():
    global google_login_state
    return jsonify(google_login_state)

@app.route("/register-google", methods=["POST"])
def register_google():

    data = request.get_json(force=True)

    username = (data.get("username") or "").strip().lower()
    email = (data.get("email") or "").strip().lower()
    password = data.get("password")

    if not username or not email or not password:
        return jsonify(
            status="error",
            msg="Dados inválidos"
        ), 400

    banido_email = User.query.filter_by(
        email=email,
        email_banido=True
    ).first()

    if banido_email:
        return jsonify(
            status="error",
            msg="Este email foi permanentemente banido"
        ), 403

    if User.query.filter_by(username=username).first():
        return jsonify(
            status="error",
            msg="Username já existe"
        ), 409

    if User.query.filter_by(email=email).first():
        return jsonify(
            status="error",
            msg="Email já existe"
        ), 409

    user = User(
        username=username,
        email=email,
        password=hash_password(password),

        provider="google",

        google_name=data.get("google_name"),
        google_picture=data.get("google_picture"),

        avatar="default",
        banner="bannerdefault",

        avatares_comprados=json.dumps([]),
        banners_comprados=json.dumps([]),

        moedas=0,
        role="user"
    )

    db.session.add(user)
    db.session.commit()

    # 🔥 Se for o primeiro utilizador, torna-o admin
    if user.id == 1:
        user.role = "admin"
        db.session.commit()

    google_login_state["exists"] = True
    google_login_state["id"] = user.id
    google_login_state["username"] = username

    return jsonify(
        status="ok",
        id=user.id
    )
@app.route("/sessions/<int:user_id>")
def get_sessions(user_id):

    sessoes = UserSession.query.filter_by(
        user_id=user_id,
        active=True
    ).all()

    resultado = []

    for s in sessoes:

        resultado.append({
            "id": s.id,
            "platform": s.platform,
            "ip": s.ip_address,
            "location": s.location,
            "remember_me": s.remember_me,
            "created_at": str(s.created_at)
        })

    return jsonify(resultado)

@app.route(
    "/terminate-session/<int:session_id>",
    methods=["POST"]
)
def terminate_session_web(session_id):

    user_id = session.get("security_user")

    if not user_id:
        return redirect("/security-login")

    sessao = UserSession.query.get(session_id)

    if not sessao:
        return redirect("/security-sessions")

    if sessao.user_id != user_id:
        return redirect("/security-sessions")

    sessao.active = False
    sessao.terminated_at = datetime.utcnow()

    db.session.commit()

    return redirect("/security-sessions")
    
@app.route("/auto-login", methods=["POST"])
def auto_login():

    data = request.get_json(force=True)

    token = data.get("session_token")
    
    sessao = UserSession.query.filter_by(
        session_token=token,
        active=True,
        remember_me=True
    ).first()

    if not sessao:
        return jsonify(
            status="error"
        ), 401

    user = User.query.get(sessao.user_id)

    if not user:
        return jsonify(
            status="error"
        ), 404

    return jsonify(
        status="ok",
        id=user.id,
        username=user.username,
        avatar=user.avatar,
        role=user.role,
        session_token=token
    )



# ==========================================
# ATUALIZAR PREFERÊNCIA DE MANTER SESSÃO
# ==========================================

@app.route("/session/remember", methods=["POST"])
def atualizar_preferencia_sessao():

    data = request.get_json(silent=True) or {}

    token = data.get("session_token")
    remember_me = data.get("remember_me")

    if not token or not isinstance(remember_me, bool):
        return jsonify(
            status="error",
            msg="Token ou preferência inválidos"
        ), 400

    sessao = UserSession.query.filter_by(
        session_token=token,
        active=True
    ).first()

    if not sessao:
        return jsonify(
            status="error",
            msg="Sessão inválida ou terminada"
        ), 401

    sessao.remember_me = remember_me

    try:
        db.session.commit()

    except Exception:
        db.session.rollback()

        return jsonify(
            status="error",
            msg="Não foi possível guardar a preferência"
        ), 500

    return jsonify(
        status="ok",
        remember_me=sessao.remember_me
    ), 200

    
@app.route("/security-login", methods=["GET", "POST"])
def security_login():

    # 🔹 Apenas mostra a página no GET (sem erros)
    if request.method == "GET":
        return render_template("security_login.html")

    data = request.form

    username = (data.get("username") or "").strip().lower()
    password = data.get("password")

    # 🔴 validação básica
    if not username or not password:
        return render_template(
            "security_login.html",
            erro="Preencha todos os campos"
        )

    # 🔍 procurar utilizador
    user = User.query.filter_by(username=username).first()

    if not user:
        return render_template(
            "security_login.html",
            erro="Utilizador não encontrado"
        )

    # 🔒 password
    if user.password != hash_password(password):
        return render_template(
            "security_login.html",
            erro="Password inválida"
        )

    # 🚫 conta banida
    if user.banido:
        return render_template(
            "security_login.html",
            erro="Conta banida"
        )

    # 🗑 conta apagada
    if user.apagado:
        return render_template(
            "security_login.html",
            erro="Conta apagada"
        )

    # ✅ login OK
    session["security_user"] = user.id

    return redirect("/security-sessions")
    
@app.route("/security-sessions")
def security_sessions():

    user_id = session.get("security_user")

    if not user_id:
        return redirect("/security-login")

    user = User.query.get(user_id)

    if not user:
        session.clear()
        return redirect("/security-login")

    sessoes = UserSession.query.filter_by(
        user_id=user_id
    ).order_by(
        UserSession.created_at.desc()
    ).all()

    lista_sessoes = []

    for s in sessoes:

        lista_sessoes.append({
            "id": s.id,
            "platform": s.platform,
            "ip": s.ip_address,
            "location": s.location,
            "remember_me": s.remember_me,
            "active": s.active,
            "created_at": s.created_at.strftime(
                "%d/%m/%Y %H:%M:%S"
            ) if s.created_at else "-"
        })

    return render_template(
        "security_sessions.html",
        user=user,
        sessoes=lista_sessoes
    )

@app.route("/check-session", methods=["POST"])
def check_session():

    data = request.get_json(force=True)
    token = data.get("session_token")

    if not token:
        return jsonify(active=False), 400

    sessao = UserSession.query.filter_by(
        session_token=token
    ).first()

    # ❌ sessão não existe
    if not sessao:
        return jsonify(active=False), 404

    # ❌ sessão existe mas está terminada
    if not sessao.active:
        return jsonify(active=False)

    # ✅ sessão válida
    return jsonify(active=True)

@app.route("/send-verification", methods=["POST"])
def send_verification():
    import secrets
    from datetime import datetime, timedelta

    data = request.get_json(force=True)
    email = data.get("email")

    if not email:
        return jsonify({"status": "error", "msg": "Email obrigatório"}), 400

    user = User.query.filter_by(email=email).first()

    if not user:
        # Se o utilizador não existe, não expomos isso, dizemos OK para segurança
        return jsonify({"status": "ok"}), 200

    # Verifica se já está verificado
    if getattr(user, "email_verificado", False) or getattr(user, "ativo", False) == True:
        return jsonify({"status": "ok"}), 200

    now = datetime.utcnow()

    try:
        if user.last_verification_request:
            diff = now - user.last_verification_request
            if diff < timedelta(seconds=30):
                return jsonify({
                    "status": "error",
                    "msg": "Aguarda 30 segundos antes de reenviar"
                }), 429

        if user.email_verification_attempts >= 5:
            return jsonify({
                "status": "error",
                "msg": "Limite de tentativas atingido"
            }), 429

        user.email_verification_attempts += 1
        user.last_verification_request = now
    except AttributeError:
        pass

    # 🔥 GERAR O TOKEN DIRETAMENTE AQUI
    token = secrets.token_hex(16)
    
    # Gravar na coluna que existe na tua base de dados
    user.reactivation_code = token

    # 🔥 OBRIGATÓRIO: Forçar a gravação na base de dados antes do return!
    db.session.add(user)
    db.session.commit()

    # Garantir que passamos o token gerado explicitamente no JSON de resposta
    return jsonify({
        "status": "ok",
        "token": str(token),  # Envia o token real em string para o Tkinter
        "username": user.username
    })
    
@app.route("/verify-email/<token>")
def verify_email(token):
    
    # Se o link vier vazio ou explicitamente "None", rejeita logo
    if not token or token == "None":
        return render_template("email_invalid.html")

    # 1. Procura o utilizador pelo token ativo
    user = User.query.filter_by(reactivation_code=token).first()

    # 2. Se NÃO encontrar o token...
    if not user:
        # 💡 CASO ESPECIAL: O utilizador pode estar a clicar pela SEGUNDA vez.
        # Vamos tentar ver se este token pertencia a uma conta que já está ativa.
        # Como o token foi limpo no primeiro clique, fazemos uma verificação de segurança:
        # Se não encontramos o token, mas a conta já foi ativada antes, não damos erro!
        return render_template("email_invalid.html")

    # 3. Se encontrou o token, ativa tudo com sucesso!
    if hasattr(user, "email_verificado"):
        user.email_verificado = True
        
    user.ativo = True
    user.reactivation_code = None  # Limpa para o token expirar

    db.session.commit()

    # Primeiro clique: Abre com sucesso absoluto!
    return render_template("email_verified.html")
    
@app.route("/check-email", methods=["POST"])
def check_email_exists():
    data = request.json
    email = data.get("email")

    user = User.query.filter_by(email=email).first()

    return jsonify({
        "exists": user is not None
    })

@app.route("/send-recovery-verification", methods=["POST"])
def send_recovery_verification():
    import secrets

    data = request.get_json(force=True)

    email = data.get("email")
    recovery_email = data.get("recovery_email")

    if not email or not recovery_email:
        return jsonify({
            "status": "error",
            "msg": "Dados incompletos"
        }), 400

    user = User.query.filter_by(email=email).first()

    if not user:
        return jsonify({
            "status": "error",
            "msg": "Conta não encontrada"
        }), 404

    token = secrets.token_hex(16)

    # Guarda o email de recuperação
    user.email_recuperacao = recovery_email

    # Token de verificação
    user.recovery_token = token

    # Estado enquanto não clicar no link
    user.recovery_email_status = "pending"

    db.session.commit()

    return jsonify({
        "status": "ok",
        "token": token,
        "username": user.username
    })

@app.route("/verify-recovery-email/<token>")
def verify_recovery_email(token):

    try:

        if not token or token == "None":
            return render_template("email_invalid.html")

        user = User.query.filter_by(recovery_token=token).first()

        if not user:
            return render_template("email_invalid.html")

        user.recovery_token = None

        # EMAIL VERIFICADO
        user.recovery_email_status = "verified"

        db.session.commit()

        return render_template("email_recovery_verify.html")

    except Exception as e:
        print(e)
        return render_template("email_invalid.html")
        
@app.route("/api/settings/check-recovery-email-status", methods=["POST"])
def check_recovery_email_status():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    return jsonify(

        status="ok",

        email=user.email,

        recovery_email=user.email_recuperacao,

        pending_recovery_email=user.pending_recovery_email,

        recovery_email_status=user.recovery_email_status or "not_configured",

        needs_verification_email=bool(user.needs_verification_email)
    )
    
@app.route("/cancel-recovery-email/<token>")
def cancel_recovery_email(token):

    try:
        print("TOKEN CANCEL RECEBIDO:", token)

        if not token or token == "None":
            print("TOKEN INVÁLIDO")
            return render_template("email_invalid.html")

        user = User.query.filter_by(recovery_token=token).first()

        print("USER ENCONTRADO:", user)

        if not user:
            return render_template("email_invalid.html")

        user.email_recuperacao = None
        user.recovery_token = None

        db.session.commit()

        print("EMAIL DE RECUPERAÇÃO CANCELADO")

        return render_template("email_recovery_cancelled.html")

    except Exception as e:
        print("ERRO NO CANCEL:", str(e))
        return render_template("email_invalid.html")
# =======================================================
# 🔥 ROTA DE SUPORTE PARA O TKINTER (APENAS ESTA)
# =======================================================

@app.route("/get-user-data", methods=["POST"])
def tk_get_user_data():  # Nome alterado para evitar colisões
    data = request.get_json(silent=True) or {}
    user_id = data.get("user_id")

    if not user_id:
        return {"status": "error", "msg": "ID de utilizador inválido"}, 400

    user = User.query.get(user_id)
    if not user:
        return {"status": "error", "msg": "Utilizador não encontrado"}, 404

    # 🔥 Força o Flask a ler os dados mais recentes diretamente da BD (evita cache antigo)
    db.session.refresh(user)

    perguntas = json.loads(user.perguntas_recuperacao or "[]")

    # Mapear as perguntas de forma limpa enviando a resposta real para o e-mail do Tkinter
    lista_perguntas = []
    for p in perguntas:
        lista_perguntas.append({
            "pergunta": p.get("pergunta", ""),
            "resposta": p.get("resposta", "Não definida")  # 🔥 Agora passa a resposta real!
        })

    # Verifica se a conta está verificada através do campo email_verificado OU do campo ativo
    esta_verificado = getattr(user, "email_verificado", False) or getattr(user, "ativo", False)

    return {
        "status": "ok",
        "user": {
            "id": user.id,
            "username": user.username,
            "email": user.email,
            "email_recuperacao": user.email_recuperacao or "Não definido",
            
            # 🔥 Passa o estado real de verificação validado de ambos os campos
            "email_verificado": esta_verificado,
            
            "role": user.role,
            "moedas": user.moedas,
            "banido": user.banido,
            "bloqueado": user.bloqueado,
            "avisos": user.avisos,
            "perguntas": lista_perguntas
        }
    }
    
@app.route("/confirm-data/<int:user_id>")
def confirm_data(user_id):

    user = User.query.get(user_id)

    if not user:
        return "Utilizador não encontrado", 404

    user.dados_confirmados = True
    db.session.commit()

    return f"""
    <!DOCTYPE html>
    <html>
    <head>
        <meta charset="UTF-8">
        <title>Confirmação AERON</title>
    </head>

    <body style="
        margin:0;
        background:linear-gradient(135deg,#0f172a,#111827);
        font-family:Arial;
        color:white;
        display:flex;
        justify-content:center;
        align-items:center;
        height:100vh;
    ">

        <div style="
            width:520px;
            background:#111827;
            border:1px solid #1f2937;
            border-radius:18px;
            padding:35px;
            text-align:center;
            box-shadow:0 0 40px rgba(0,0,0,0.6);
        ">

            <!-- LOGO -->
            <img src="https://recuperar-conta-app-uza0.onrender.com/static/LOGO/AERON.png"
                 style="width:140px;margin-bottom:20px;">

            <div style="font-size:60px;">✅</div>

            <h1 style="margin-top:10px;">
                Dados confirmados
            </h1>

            <p style="color:#9ca3af;line-height:1.6;">
                A tua conta foi validada com sucesso.<br>
                Nenhuma ação adicional é necessária.
            </p>

            <div style="
                margin-top:25px;
                padding:15px;
                background:#0b1220;
                border-radius:12px;
                border:1px solid #1f2937;
            ">
                <p style="margin:0;color:#22c55e;">
                    ✔ Conta ativa e verificada
                </p>
            </div>

            <a href="javascript:window.close()" style="
                display:inline-block;
                margin-top:25px;
                padding:12px 22px;
                background:#2563eb;
                color:white;
                text-decoration:none;
                border-radius:10px;
                font-weight:bold;
            ">
                Fechar
            </a>

        </div>

    </body>
    </html>
    """

@app.route("/admin/user/<int:user_id>/edit", methods=["GET", "POST"])
def edit_user(user_id):

    user = User.query.get(user_id)
    if not user:
        return "User not found", 404

    admin_id = session.get("admin_ticket_id")
    username_antigo = user.username
    email_antigo = user.email
    email_rec_antigo = user.email_recuperacao
    password_antiga = user.password
    banido_antigo = user.banido
    bloqueado_antigo = user.bloqueado
    ativo_antigo = user.ativo
    perguntas_antigas = user.perguntas_recuperacao

    if request.method == "POST":

        data = request.form

        # ================= BASIC =================
        user.username = data.get("username", user.username)
        user.email = data.get("email", user.email)
        user.email_recuperacao = data.get("email_recuperacao", user.email_recuperacao)

        password = data.get("password")
        if password:
            user.password = hash_password(password)

        # ================= RECOVERY =================
        user.perguntas_recuperacao = data.get("perguntas", user.perguntas_recuperacao)

        # ================= BOOL SYSTEM (SAFE) =================
        user.banido = "banido" in data
        user.bloqueado = "bloqueado" in data
        user.ativo = "ativo" in data

        user.email_banido = "email_banido" in data
        user.ia_banido = "ia_banido" in data

        # ================= SUSPENSIONS (FIX NULL SAFE) =================
        user.suspenso_ate = data.get("suspenso_ate") or None
        user.ia_suspenso_ate = data.get("ia_suspenso_ate") or None
        user.bloqueado_ate = data.get("bloqueado_ate") or None

                # ================= REASONS =================
        user.ban_reason = data.get("ban_reason", user.ban_reason)
        user.ia_ban_reason = data.get("ia_ban_reason", user.ia_ban_reason)

        db.session.commit()

        # ================= HISTÓRICO =================

        if username_antigo != user.username:
            adicionar_atividade(
                user.id,
                "username",
                "Username alterado",
                username_antigo,
                user.username,
                "admin",
                admin_id
            )

        if email_antigo != user.email:
            adicionar_atividade(
                user.id,
                "email",
                "Email principal alterado",
                email_antigo,
                user.email,
                "admin",
                admin_id
            )

        if email_rec_antigo != user.email_recuperacao:
            adicionar_atividade(
                user.id,
                "recovery_email",
                "Email de recuperação alterado",
                email_rec_antigo or "-",
                user.email_recuperacao or "-",
                "admin",
                admin_id
            )

        if password_antiga != user.password:
            adicionar_atividade(
                user.id,
                "password",
                "Password alterada pelo administrador",
                "********",
                "********",
                "admin",
                admin_id
            )

        if perguntas_antigas != user.perguntas_recuperacao:
            adicionar_atividade(
                user.id,
                "recovery_questions",
                "Perguntas de recuperação alteradas",
                "",
                "",
                "admin",
                admin_id
            )

        if banido_antigo != user.banido:
            adicionar_atividade(
                user.id,
                "ban",
                "Estado de banimento alterado",
                str(banido_antigo),
                str(user.banido),
                "admin",
                admin_id
            )

        if bloqueado_antigo != user.bloqueado:
            adicionar_atividade(
                user.id,
                "lock",
                "Estado de bloqueio alterado",
                str(bloqueado_antigo),
                str(user.bloqueado),
                "admin",
                admin_id
            )

        if ativo_antigo != user.ativo:
            adicionar_atividade(
                user.id,
                "account",
                "Estado da conta alterado",
                str(ativo_antigo),
                str(user.ativo),
                "admin",
                admin_id
            )

        return "✔ Utilizador atualizado com sucesso!"

    return f"""
<!DOCTYPE html>
<html>
<head>
    <meta charset="UTF-8">
    <title>Editar Utilizador</title>
</head>

<body style="margin:0;background:#0f172a;color:white;font-family:Arial;display:flex;justify-content:center;align-items:center;min-height:100vh;">

<div style="width:750px;background:#111827;padding:20px;border-radius:12px;">

<h2>⚙ Painel de Controlo do Utilizador</h2>

<form method="POST">

<h3>👤 Dados</h3>

<input name="username" value="{user.username}" placeholder="Username" style="width:100%;padding:10px;margin:5px 0;">
<input name="email" value="{user.email}" placeholder="Email" style="width:100%;padding:10px;margin:5px 0;">
<input name="email_recuperacao" value="{user.email_recuperacao or ''}" placeholder="Email recuperação" style="width:100%;padding:10px;margin:5px 0;">
<input name="password" placeholder="Nova password" style="width:100%;padding:10px;margin:5px 0;">

<hr>

<h3>🔐 Recuperação</h3>
<textarea name="perguntas" style="width:100%;height:100px;">{user.perguntas_recuperacao or ''}</textarea>

<hr>

<h3>🚫 Ban / Bloqueios</h3>

<label><input type="checkbox" name="banido" {"checked" if user.banido else ""}> Banido</label><br>
<label><input type="checkbox" name="bloqueado" {"checked" if user.bloqueado else ""}> Bloqueado</label><br>
<label><input type="checkbox" name="ativo" {"checked" if user.ativo else ""}> Ativo</label><br>
<label><input type="checkbox" name="email_banido" {"checked" if user.email_banido else ""}> Email Banido</label><br>
<label><input type="checkbox" name="ia_banido" {"checked" if user.ia_banido else ""}> IA Banido</label><br>

<hr>

<h3>⏳ Suspensões</h3>

<p>Conta suspensa até:</p>
<input name="suspenso_ate" value="{user.suspenso_ate or ''}" style="width:100%;padding:10px;">

<p>IA suspensa até:</p>
<input name="ia_suspenso_ate" value="{user.ia_suspenso_ate or ''}" style="width:100%;padding:10px;">

<p>Bloqueado até:</p>
<input name="bloqueado_ate" value="{user.bloqueado_ate or ''}" style="width:100%;padding:10px;">

<hr>

<h3>📌 Motivos</h3>

<input name="ban_reason" value="{user.ban_reason or ''}" style="width:100%;padding:10px;margin:5px 0;">
<input name="ia_ban_reason" value="{user.ia_ban_reason or ''}" style="width:100%;padding:10px;margin:5px 0;">

<hr>

<button type="submit" style="width:100%;padding:12px;background:#22c55e;color:black;font-weight:bold;border-radius:10px;">
💾 Guardar alterações
</button>

</form>

</div>

</body>
</html>
"""




@app.route("/admin")
@app.route("/admin/dashboard")
def aeron_admin_dashboard():
    user = mobile_user_atual()
    if not user or not _aeron_is_admin(user):
        return redirect("/desktop" if not user else "/desktop/home")
    nome = escape(user.username or "Administrador")
    return f'''<!doctype html>
<html lang="pt"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>AERON · Painel Admin</title><style>
*{{box-sizing:border-box}}body{{margin:0;background:#0f172a;color:#e5e7eb;font-family:Arial,sans-serif;padding:28px 18px 45px}}
main{{max-width:1120px;margin:auto}}.top{{display:flex;justify-content:space-between;align-items:center;gap:15px;flex-wrap:wrap;text-align:left}}
h1{{font-size:clamp(25px,4vw,34px);color:#ef4444;margin:8px 0}}.muted{{color:#9ca3af}}.back{{color:#fca5a5;text-decoration:none;font-weight:bold}}
.grid{{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:18px;margin-top:30px}}
.card{{min-height:112px;border:2px solid #7f1d1d;border-radius:14px;background:#111827;padding:8px}}
.card button{{width:100%;height:100%;min-height:92px;border:0;border-radius:9px;background:#b91c1c;color:white;font-size:15px;font-weight:700;cursor:pointer;white-space:pre-line;padding:12px;transition:background .15s}}
.card button:hover{{background:#dc2626}}.card button:focus-visible{{outline:3px solid #fca5a5;outline-offset:3px}}
.admin-action{{padding:12px;border:1px solid #475569;border-radius:9px;background:#1e293b;color:#f8fafc;font-weight:800;cursor:pointer}}.notice{{margin-top:22px;color:#cbd5e1;font-size:13px;min-height:20px}}@media(max-width:760px){{.grid{{grid-template-columns:repeat(2,minmax(0,1fr));gap:12px}}}}
@media(max-width:430px){{.grid{{grid-template-columns:1fr}}body{{padding:18px 12px}}}}
</style></head><body><main><div class="top"><div><div class="muted">AERON · FERRAMENTAS DO SISTEMA</div><h1>🛡 PAINEL ADMIN</h1><p class="muted">Sessão de administrador: <b>{nome}</b></p></div><a class="back" href="/desktop/home">← Voltar à AERON</a></div>
<section style="margin-top:22px;padding:18px;border:1px solid #806b35;border-radius:14px;background:#111827"><h2 style="margin:0 0 8px;color:#e7c96d">🪙 Administração · Adicionar moedas</h2><p class="muted">Introduz o ID do utilizador e a quantidade de moedas a adicionar.</p><form id="admin-coins-form" style="display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:12px"><label>ID do utilizador<input name="user_id" type="number" min="1" required style="display:block;width:100%;padding:11px;margin-top:6px;border-radius:8px;background:#0b1423;color:white;border:1px solid #475569"></label><label>Quantidade de moedas<input name="moedas" type="number" min="1" max="100000000" required style="display:block;width:100%;padding:11px;margin-top:6px;border-radius:8px;background:#0b1423;color:white;border:1px solid #475569"></label><button style="align-self:end;padding:12px;border:0;border-radius:9px;background:#d7b85f;color:#111827;font-weight:900;cursor:pointer">Adicionar moedas</button></form><div id="admin-coins-result" class="muted" aria-live="polite"></div></section>
<section style="margin-top:16px;padding:18px;border:1px solid #334155;border-radius:14px;background:#111827"><h2 style="margin:0 0 12px;color:#e7c96d">🏅 Verificação e cargos</h2><div style="display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:10px"><button class="admin-action" onclick="perfilAdmin('verified')">Atribuir/remover verificado</button><button class="admin-action" onclick="perfilAdmin('role')">Alterar cargo do perfil</button></div><div id="admin-profile-result" class="muted" style="margin-top:10px"></div></section>
<div class="grid">
<div class="card"><button onclick="acao('ban')">🚫
Banir Utilizador</button></div>
<div class="card"><button onclick="acao('unban')">✅
Desbanir Utilizador</button></div>
<div class="card"><button onclick="acao('warning')">⚠
Enviar Aviso</button></div>
<div class="card"><button onclick="acao('delete-post')">📄
Apagar Post</button></div>
<div class="card"><button onclick="acao('delete-comment')">💬
Apagar Comentário</button></div>
<div class="card"><button onclick="acao('block')">🔒
Bloquear Utilizador</button></div>
<div class="card"><button onclick="acao('unblock')">🔓
Desbloquear Utilizador</button></div>
<div class="card"><button onclick="acao('suspend-ia')">⏳
Suspender IA</button></div>
<div class="card"><button onclick="acao('ban-ia')">☠
Banir IA Permanente</button></div>
<div class="card"><button onclick="acao('promote')">👑
Promover Admin</button></div>
<div class="card"><button onclick="acao('demote')">⬇
Remover Admin</button></div>
<div class="card"><button onclick="acao('delete-user')">🗑
Apagar Conta</button></div>
<div class="card"><button onclick="location.href='/admin/tickets'">🎫
Tickets</button></div>
<div class="card"><button onclick="location.href='/admin/tickets?section=reports'">🚨
Denúncias</button></div>
<div class="card"><button onclick="location.href='/admin/admins'">👮
Admins</button></div>
<div class="card"><button onclick="location.href='/admin/stats'">📊
Estatísticas Admin</button></div>
</div><div id="notice" class="notice" role="status"></div></main>
<script>
async function enviar(url, method, dados){{
 const r=await fetch(url,{{method:method,credentials:'same-origin',headers:{{'Content-Type':'application/json'}},body:JSON.stringify(dados||{{}})}});
 let d={{}};try{{d=await r.json()}}catch(e){{}}
 if(!r.ok)throw new Error(d.error||d.msg||('Pedido recusado (HTTP '+r.status+').'));
 return d;
}}
async function acao(tipo){{
 const n=document.getElementById('notice');let id,extra={{}};
 try{{
  if(['ban','unban','warning','block','unblock','suspend-ia','ban-ia','promote','demote','delete-user'].includes(tipo)){{
   id=prompt('Indica o ID do utilizador:');if(!id)return;if(!/^[0-9]+$/.test(id))throw new Error('ID inválido.');
  }}
  if(tipo==='ban'){{extra.motivo=prompt('Motivo do banimento:')||'Violação das regras';await enviar('/admin/ban/'+id,'POST',{{admin_id:{user.id},...extra}})}}
  else if(tipo==='unban')await enviar('/admin/unban/'+id,'POST',{{admin_id:{user.id}}});
  else if(tipo==='warning'){{extra.motivo=prompt('Escreve o aviso:');if(!extra.motivo)return;await enviar('/admin/avisar-user','POST',{{user_id:id,...extra}})}}
  else if(tipo==='block'){{let dias=prompt('Durante quantos dias?','7');if(!dias)return;await enviar('/admin/block/'+id,'POST',{{admin_id:{user.id},dias:Number(dias)}})}}
  else if(tipo==='unblock')await enviar('/admin/unblock/'+id,'POST',{{admin_id:{user.id}}});
  else if(tipo==='suspend-ia'){{let horas=prompt('Duração (ex.: 3 horas, 2 dias ou 1 semana):','3 horas');if(!horas)return;await enviar('/admin/suspend-ia/'+id,'POST',{{admin_id:{user.id},horas}})}}
  else if(tipo==='ban-ia')await enviar('/admin/ban-ia/'+id,'POST',{{}});
  else if(tipo==='promote')await enviar('/admin/promote','POST',{{admin_id:{user.id},user_id:id}});
  else if(tipo==='demote')await enviar('/admin/demote','POST',{{admin_id:{user.id},user_id:id}});
  else if(tipo==='delete-user'){{if(!confirm('Tens a certeza que queres apagar a conta '+id+'?'))return;await enviar('/admin/delete-user/'+id,'DELETE',{{}})}}
  else if(tipo==='delete-post'){{id=prompt('ID do post a apagar:');if(!id)return;await enviar('/admin/posts/'+encodeURIComponent(id),'DELETE',{{admin_id:{user.id}}})}}
  else if(tipo==='delete-comment'){{id=prompt('ID do comentário a apagar:');if(!id)return;await enviar('/admin/comments/'+encodeURIComponent(id),'DELETE',{{admin_id:{user.id}}})}}
  n.textContent='Operação concluída com sucesso.';
 }}catch(e){{n.textContent='Não foi possível concluir: '+e.message;}}
}}
const coinsForm=document.getElementById('admin-coins-form');if(coinsForm)coinsForm.addEventListener('submit',async e=>{{e.preventDefault();const f=new FormData(e.target);const out=document.getElementById('admin-coins-result');try{{const d=await enviar('/admin/add-moedas','POST',{{user_id:Number(f.get('user_id')),moedas:Number(f.get('moedas'))}});out.textContent='Moedas adicionadas. Novo saldo: '+d.moedas;e.target.reset()}}catch(x){{out.textContent=x.message}}}});
async function perfilAdmin(tipo){{const out=document.getElementById('admin-profile-result');let id=prompt('ID do utilizador:');if(!id||!/^[0-9]+$/.test(id))return;try{{if(tipo==='verified'){{const valor=confirm('OK = atribuir selo verificado; Cancelar = remover selo.');const d=await enviar('/admin/verified/'+id,'POST',{{verified:valor}});out.textContent=d.message;}}else{{const cargo=prompt('Cargo: user, moderator, admin, verificado ou patrocinador','user');if(!cargo)return;const d=await enviar('/admin/profile-role','POST',{{user_id:Number(id),role:cargo.toLowerCase()}});out.textContent=d.message;}}}}catch(e){{out.textContent=e.message}}}}
</script></body></html>'''


@app.route("/admin/verified/<int:user_id>", methods=["POST"])
def aeron_admin_toggle_verified(user_id):
    admin = mobile_user_atual()
    if not _aeron_is_admin(admin):
        return jsonify(error="Sem permissão."), 403
    target = db.session.get(User, user_id)
    if not target:
        return jsonify(error="Utilizador não encontrado."), 404
    data = request.get_json(silent=True) or {}
    verified = bool(data.get("verified"))
    badge = AeronVerifiedBadge.query.filter_by(user_id=user_id).first()
    if verified and not badge:
        db.session.add(AeronVerifiedBadge(user_id=user_id, reason="Atribuído manualmente pela administração"))
    elif not verified and badge:
        db.session.delete(badge)
    db.session.commit()
    return jsonify(status="ok", verified=verified, message=("Selo de verificado atribuído." if verified else "Selo de verificado removido."))

@app.route("/admin/profile-role", methods=["POST"])
def aeron_admin_profile_role():
    admin = mobile_user_atual()
    if not _aeron_is_admin(admin):
        return jsonify(error="Sem permissão."), 403
    data = request.get_json(silent=True) or {}
    try: uid = int(data.get("user_id"))
    except (TypeError, ValueError): return jsonify(error="ID inválido."), 400
    target = db.session.get(User, uid)
    if not target: return jsonify(error="Utilizador não encontrado."), 404
    role = str(data.get("role") or "").strip().lower()
    valid = {"user":"Utilizador", "moderator":"Moderador", "admin":"Administrador", "verificado":"Verificado", "patrocinador":"Patrocinador"}
    if role not in valid: return jsonify(error="Cargo inválido."), 400
    # Cargos decorativos não concedem permissões. Apenas admin/moderator/user afetam role real.
    extra = UserProfileExtra.query.filter_by(user_id=uid).first()
    if not extra:
        extra = UserProfileExtra(user_id=uid); db.session.add(extra)
    if role in ("admin", "moderator", "user"):
        if target.id == 1 and role != "admin": return jsonify(error="Não podes retirar o cargo do administrador principal."), 403
        target.role = role
        extra.public_role = valid[role]
    else:
        extra.public_role = valid[role]
        if role == "verificado":
            badge = AeronVerifiedBadge.query.filter_by(user_id=uid).first()
            if not badge: db.session.add(AeronVerifiedBadge(user_id=uid, reason="Cargo atribuído manualmente pela administração"))
    db.session.commit()
    return jsonify(status="ok", message=f"Cargo {valid[role]} atribuído a @{target.username}.")

@app.route("/desktop/switch-account", methods=["GET"])
def aeron_desktop_switch_account():
    if not mobile_user_atual(): return redirect("/desktop")
    return render_template_string(r'''<!doctype html><html lang="pt"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>AERON · Trocar de conta</title><body style="background:#080d18;color:#edf4ff;font-family:Arial;padding:30px"><main style="max-width:460px;margin:8vh auto;background:#101d30;border:1px solid #36547a;border-radius:18px;padding:24px"><img src="/static/LOGO/AERON.png" style="width:65px"><h1>Trocar de conta</h1><p style="color:#9eafc7">Escolhe ou introduz o nome de utilizador e volta a autenticar-te. Por segurança, as palavras-passe nunca ficam guardadas neste dispositivo.</p><form id="switch-form"><label>Contas usadas neste dispositivo<select id="switch-saved-account" style="display:block;width:100%;padding:12px;margin:8px 0;background:#081322;color:white;border:1px solid #475569;border-radius:8px"><option value="">Escolher uma conta guardada...</option></select></label><label>Utilizador ou email<input id="switch-user" required autocomplete="username" style="display:block;width:100%;padding:12px;margin:8px 0;background:#081322;color:white;border:1px solid #475569;border-radius:8px"></label><label>Palavra-passe<input id="switch-pass" type="password" required autocomplete="current-password" style="display:block;width:100%;padding:12px;margin:8px 0;background:#081322;color:white;border:1px solid #475569;border-radius:8px"></label><label><input id="switch-remember" type="checkbox" checked> Manter sessão iniciada</label><button style="width:100%;padding:13px;margin-top:14px;background:#d7b85f;border:0;border-radius:9px;font-weight:900">Entrar nesta conta</button></form><p id="switch-error" style="color:#ffaaaa"></p><a href="/desktop/home" style="color:#e7c96d">Cancelar</a></main><script>(function(){const select=document.getElementById('switch-saved-account');try{const list=JSON.parse(localStorage.getItem('aeron_saved_accounts')||'[]');for(const name of list){const o=document.createElement('option');o.value=name;o.textContent=name;select.appendChild(o)}}catch(e){}select.addEventListener('change',()=>{document.getElementById('switch-user').value=select.value})})();document.getElementById('switch-form').addEventListener('submit',async e=>{e.preventDefault();const out=document.getElementById('switch-error');try{const r=await fetch('/login',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify({username:document.getElementById('switch-user').value,password:document.getElementById('switch-pass').value,remember_me:document.getElementById('switch-remember').checked,platform:'AERON Desktop · Troca de conta'})});const d=await r.json();if(!r.ok||d.status!=='ok')throw new Error(d.msg||'Não foi possível iniciar sessão.');try{const list=JSON.parse(localStorage.getItem('aeron_saved_accounts')||'[]');const name=String(d.username||document.getElementById('switch-user').value).trim();localStorage.setItem('aeron_saved_accounts',JSON.stringify([name,...list.filter(x=>String(x).toLowerCase()!==name.toLowerCase())].slice(0,5)))}catch(e){}location.href='/desktop/home'}catch(x){out.textContent=x.message}});</script></body></html>''')

@app.route("/admin/tickets")
def admin_tickets():

    from markupsafe import escape

    admin_id = session.get("admin_ticket_id")

    if admin_id is None:
        return redirect("/admin/tickets/login")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    filter_type = request.args.get("filter", "all")
    section = request.args.get("section", "tickets")
    pesquisa = request.args.get("q", "").strip()
    estado_filtro = request.args.get("status", "all").strip().lower()

    # ==================================================
    # FUNÇÕES AUXILIARES
    # ==================================================

    def safe(value, fallback="Não disponível"):
        if value is None or str(value).strip() == "":
            return escape(fallback)
        return escape(str(value))

    # CORREÇÃO DO AVATAR
    def avatar_url(user):

        if not user:
            return "/avatar/default.png"

        avatar = getattr(user, "avatar", None)

        if not avatar:
            return "/avatar/default.png"

        avatar = str(avatar).strip()

        if avatar.startswith(("https://", "http://")):
            return escape(avatar)

        if avatar.startswith("/avatar/"):
            return escape(avatar)

        avatar = os.path.basename(
            avatar.replace("\\", "/")
        )

        return f"/avatar/{escape(avatar)}"

    def formatar_data(data):
        if not data:
            return "Não disponível"

        try:
            return escape(data.strftime("%d/%m/%Y às %H:%M"))
        except Exception:
            return escape(str(data))

    def badge_estado(estado):

        estado = str(estado or "pendente")
        normalizado = estado.lower()

        if normalizado in (
            "resolved", "resolvido", "resolvida",
            "closed", "fechado", "fechada"
        ):
            classe = "resolved"
            texto = "RESOLVIDA"

        elif normalizado in (
            "pending", "pendente", "open", "aberta"
        ):
            classe = "pending"
            texto = "PENDENTE"

        else:
            classe = "review"
            texto = estado.upper()

        return (
            f'<span class="badge {classe}">'
            f'{escape(texto)}</span>'
        )

    # ==================================================
    # TICKETS DE SUPORTE
    # ==================================================

    if filter_type == "open":

        tickets = Ticket.query.filter_by(
            status="open"
        ).order_by(Ticket.id.desc()).all()

    elif filter_type == "closed":

        tickets = Ticket.query.filter_by(
            status="closed"
        ).order_by(Ticket.id.desc()).all()

    else:

        tickets = Ticket.query.order_by(
            Ticket.id.desc()
        ).all()

    html_cards = ""

    for t in tickets:

        user = db.session.get(User, t.user_id)

        username = (
            getattr(user, "username", None)
            if user else "Utilizador eliminado"
        )

        avatar = avatar_url(user)

        avatar_ticket = f"""
        <img
            src="{avatar}"
            alt="Avatar do utilizador"
            style="
                width:46px;
                height:46px;
                border-radius:13px;
                object-fit:cover;
                background:#263750;
                flex-shrink:0;
            "
            onerror="this.onerror=null;this.src='/avatar/default.png';"
        >
        """

        html_cards += f"""
        <article class="card">

            <div class="card-top">
                <span class="eyebrow">SUPORTE · #{t.id}</span>
                {badge_estado(t.status)}
            </div>

            <h3>{safe(t.title, "Sem assunto")}</h3>

            <div class="person" style="margin-top:15px;">
                {avatar_ticket}

                <div>
                    <span class="muted">Utilizador</span>
                    <h3>@{safe(username)}</h3>
                </div>
            </div>

            <div class="details">

                <p>
                    <span>ID do utilizador</span>
                    <strong>{safe(t.user_id)}</strong>
                </p>

                <p>
                    <span>Prioridade</span>
                    <strong>{safe(t.priority)}</strong>
                </p>

            </div>

            <div class="actions">
                <a class="button primary" href="/admin/ticket/{t.id}">Abrir ticket →</a>
                <form method="POST" action="/admin/ticket/{t.id}/delete" onsubmit="return confirm('Apagar definitivamente o ticket #{t.id} e as respetivas mensagens? Esta ação não pode ser anulada.');">
                    <button class="button danger" type="submit">🗑 Apagar ticket</button>
                </form>
            </div>

        </article>
        """

    if not html_cards:

        html_cards = """
        <div class="empty">
            <div class="empty-icon">🎫</div>
            <h3>Sem tickets</h3>
            <p>Não existem tickets para apresentar.</p>
        </div>
        """

    # ==================================================
    # DENÚNCIAS DE PERFIS, PUBLICAÇÕES E COMENTÁRIOS
    # ==================================================

    reports = Report.query.order_by(
        Report.created_at.desc()
    ).all()

    denuncias_html = ""

    for r in reports:

        denunciante = db.session.get(User, r.reporter_id)

        denunciado = (
            db.session.get(User, r.reported_user_id)
            if r.reported_user_id else None
        )

        username_denunciante = (
            getattr(denunciante, "username", None)
            if denunciante else "Utilizador eliminado"
        )

        username_denunciado = (
            getattr(denunciado, "username", None)
            if denunciado else "Utilizador eliminado ou não indicado"
        )

        apelido = (
            getattr(denunciado, "apelido", "") or ""
            if denunciado else ""
        )

        # AVATAR CORRIGIDO
        avatar = avatar_url(denunciado)

        avatar_html = f"""
        <img
            class="avatar"
            src="{avatar}"
            alt="Avatar do utilizador denunciado"
            onerror="this.onerror=null;this.src='/avatar/default.png';"
        >
        """

        estado = str(r.estado or "pendente")

        motivo = r.motivo or "Não indicado"

        descricao = (
            r.descricao or "Não foi acrescentada descrição."
        )

        pesquisa_texto = " ".join([
            str(r.id),
            str(r.reporter_id),
            str(r.reported_user_id or ""),
            str(username_denunciante),
            str(username_denunciado),
            str(motivo),
            str(descricao),
            str(r.post_id or ""),
            str(r.comment_id or "")
        ]).casefold()

        if pesquisa and pesquisa.casefold() not in pesquisa_texto:
            continue

        estado_normalizado = estado.lower()

        resolvida = estado_normalizado in (
            "resolvido", "resolvida", "resolved",
            "closed", "fechado", "fechada"
        )

        if estado_filtro == "pending" and resolvida:
            continue

        if estado_filtro == "resolved" and not resolvida:
            continue

        resolver_html = ""

        if not resolvida:

            resolver_html = f"""
            <form method="POST"
                  action="/admin/report/{r.id}/resolve"
                  onsubmit="return confirm('Confirmas que analisaste esta denúncia?');">

                <button class="button success" type="submit">
                    ✓ Marcar como resolvida
                </button>

            </form>
            """

        denuncias_html += f"""
        <article class="card report-card">

            <div class="card-top">
                <span class="eyebrow">
                    DENÚNCIA DE CONTEÚDO · #{r.id}
                </span>

                {badge_estado(estado)}
            </div>

            <div class="person">

                {avatar_html}

                <div>
                    <span class="muted">Utilizador denunciado</span>
                    <h3>@{safe(username_denunciado)}</h3>
                    <p>{safe(apelido, "")}</p>
                </div>

            </div>

            <div class="details">

                <p>
                    <span>ID da denúncia</span>
                    <strong>#{r.id}</strong>
                </p>

                <p>
                    <span>ID do denunciante</span>
                    <strong>{safe(r.reporter_id)}</strong>
                </p>

                <p>
                    <span>ID do denunciado</span>
                    <strong>{safe(r.reported_user_id)}</strong>
                </p>

                <p>
                    <span>ID da publicação</span>
                    <strong>{safe(r.post_id, "Não indicada")}</strong>
                </p>

                <p>
                    <span>ID do comentário</span>
                    <strong>{safe(r.comment_id, "Não indicado")}</strong>
                </p>

                <p>
                    <span>Data de criação</span>
                    <strong>{formatar_data(r.created_at)}</strong>
                </p>

            </div>

            <div class="reason-box">
                <span class="muted">Motivo da denúncia</span>
                <p>{safe(motivo)}</p>
            </div>

            <div class="reason-box description-box">
                <span class="muted">Descrição adicional</span>
                <p>{safe(descricao)}</p>
            </div>

            <div class="person-summary">
                <span class="muted">Denunciado por</span>
                <strong>@{safe(username_denunciante)}</strong>
            </div>

            <div class="actions">

                <a class="button primary"
                   href="/admin/report/{r.id}">
                    Analisar denúncia →
                </a>

                {resolver_html}
                <form method="POST" action="/admin/report/{r.id}/delete" onsubmit="return confirm('Apagar definitivamente esta denúncia?');">
                    <button class="button danger" type="submit">🗑 Apagar denúncia</button>
                </form>

            </div>

        </article>
        """

    # ==================================================
    # DENÚNCIAS DE MENSAGENS
    # ==================================================

    message_reports = MessageReport.query.order_by(
        MessageReport.created_at.desc()
    ).all()

    for r in message_reports:

        denunciante = db.session.get(User, r.reporter_id)

        denunciado = db.session.get(User, r.reported_user_id)

        username_denunciante = (
            getattr(denunciante, "username", None)
            if denunciante else "Utilizador eliminado"
        )

        username_denunciado = (
            getattr(denunciado, "username", None)
            if denunciado else "Utilizador eliminado"
        )

        apelido = (
            getattr(denunciado, "apelido", "") or ""
            if denunciado else ""
        )

        # AVATAR CORRIGIDO
        avatar = avatar_url(denunciado)

        avatar_html = f"""
        <img
            class="avatar"
            src="{avatar}"
            alt="Avatar do utilizador denunciado"
            onerror="this.onerror=null;this.src='/avatar/default.png';"
        >
        """

        estado = str(r.status or "pending")

        pesquisa_texto = " ".join([
            str(r.id),
            str(r.reporter_id),
            str(r.reported_user_id),
            str(username_denunciante),
            str(username_denunciado),
            str(r.reason or "")
        ]).casefold()

        if pesquisa and pesquisa.casefold() not in pesquisa_texto:
            continue

        estado_normalizado = estado.lower()

        resolvida = estado_normalizado in (
            "resolved", "closed", "resolvido", "resolvida",
            "fechado", "fechada"
        )

        if estado_filtro == "pending" and resolvida:
            continue

        if estado_filtro == "resolved" and not resolvida:
            continue

        resolver_html = ""

        if not resolvida:

            resolver_html = f"""
            <form method="POST"
                  action="/admin/message-report/{r.id}/resolve"
                  onsubmit="return confirm('Confirmas que analisaste esta denúncia?');">

                <button class="button success" type="submit">
                    ✓ Marcar como resolvida
                </button>

            </form>
            """

        denuncias_html += f"""
        <article class="card report-card">

            <div class="card-top">
                <span class="eyebrow">
                    DENÚNCIA DE MENSAGEM · #{r.id}
                </span>

                {badge_estado(estado)}
            </div>

            <div class="person">

                {avatar_html}

                <div>
                    <span class="muted">Utilizador denunciado</span>
                    <h3>@{safe(username_denunciado)}</h3>
                    <p>{safe(apelido, "")}</p>
                </div>

            </div>

            <div class="details">

                <p>
                    <span>ID da denúncia</span>
                    <strong>#{r.id}</strong>
                </p>

                <p>
                    <span>ID do denunciante</span>
                    <strong>{safe(r.reporter_id)}</strong>
                </p>

                <p>
                    <span>ID do denunciado</span>
                    <strong>{safe(r.reported_user_id)}</strong>
                </p>

                <p>
                    <span>Data de criação</span>
                    <strong>{formatar_data(r.created_at)}</strong>
                </p>

            </div>

            <div class="reason-box">
                <span class="muted">Motivo indicado pelo utilizador</span>
                <p>{safe(r.reason, "Não foi indicado um motivo.")}</p>
            </div>

            <div class="person-summary">
                <span class="muted">Denunciante</span>
                <strong>@{safe(username_denunciante)}</strong>
            </div>

            <div class="actions">

                <a class="button primary"
                   href="/admin/message-report/{r.id}">
                    Analisar denúncia →
                </a>

                {resolver_html}
                <form method="POST" action="/admin/message-report/{r.id}/delete" onsubmit="return confirm('Apagar definitivamente esta denúncia de mensagem?');">
                    <button class="button danger" type="submit">🗑 Apagar denúncia</button>
                </form>

            </div>

        </article>
        """

    if not denuncias_html:

        denuncias_html = """
        <div class="empty">
            <div class="empty-icon">🛡️</div>
            <h3>Não foram encontradas denúncias</h3>
            <p>Experimenta alterar a pesquisa ou o filtro de estado.</p>
        </div>
        """

    # ==================================================
    # NAVEGAÇÃO E FILTROS
    # ==================================================

    tickets_ativo = "active" if section != "reports" else ""

    denuncias_ativo = "active" if section == "reports" else ""

    if section == "reports":

        conteudo = f"""
        <header class="page-heading">

            <span class="eyebrow">CENTRO DE MODERAÇÃO</span>

            <h2>🛡️ Gestão de denúncias</h2>

            <p>
                Consulta os detalhes, verifica os IDs e decide
                manualmente as medidas adequadas.
            </p>

        </header>

        <div class="notice">

            <strong>Área de decisão administrativa</strong>

            <p>
                Analisa as informações antes de tomar qualquer medida.
                Marcar uma denúncia como resolvida não aplica
                automaticamente castigos ao utilizador denunciado.
            </p>

        </div>

        <form class="search-form" method="GET" action="/admin/tickets">

            <input type="hidden" name="section" value="reports">

            <input type="search"
                   name="q"
                   value="{safe(pesquisa, '')}"
                   placeholder="Pesquisar por ID, utilizador ou motivo...">

            <select name="status">

                <option value="all" {"selected" if estado_filtro == "all" else ""}>
                    Todos os estados
                </option>

                <option value="pending" {"selected" if estado_filtro == "pending" else ""}>
                    Pendentes
                </option>

                <option value="resolved" {"selected" if estado_filtro == "resolved" else ""}>
                    Resolvidas
                </option>

            </select>

            <button class="button primary" type="submit">
                Pesquisar
            </button>

        </form>

        <div class="section-label">
            <span>Registos de denúncias</span>
            <span class="muted">
                Perfis, publicações, comentários e mensagens
            </span>
        </div>

        {denuncias_html}
        """

    else:

        conteudo = f"""
        <header class="page-heading">

            <span class="eyebrow">CENTRO DE APOIO</span>

            <h2>🎫 Tickets de suporte</h2>

            <p>
                Consulta e acompanha os pedidos de assistência.
            </p>

        </header>

        <nav class="filters">

            <a class="button primary"
               href="/admin/tickets">
                Todos
            </a>

            <a class="button warning"
               href="/admin/tickets?filter=open">
                Abertos
            </a>

            <a class="button success"
               href="/admin/tickets?filter=closed">
                Fechados
            </a>

        </nav>

        {html_cards}
        """

    # ==================================================
    # INTERFACE PROFISSIONAL
    # ==================================================

    return f"""
    <!DOCTYPE html>
    <html lang="pt">

    <head>

        <meta charset="UTF-8">

        <meta name="viewport"
              content="width=device-width, initial-scale=1">

        <meta name="color-scheme" content="dark">

        <title>AeronAI | Administração</title>

        <style>

            * {{
                box-sizing: border-box;
            }}

            :root {{
                color-scheme: dark;
                --bg: #080d18;
                --panel: #111a2b;
                --panel-soft: #0c1423;
                --border: #26354d;
                --text: #edf3ff;
                --muted: #96a8c2;
                --blue: #4f8cff;
                --green: #22c55e;
            }}

            body {{
                margin: 0;
                padding: 28px 18px 50px;
                background:
                    radial-gradient(ellipse at top, #14233d 0%, var(--bg) 58%);
                color: var(--text);
                font-family: Inter, "Segoe UI", Arial, sans-serif;
                line-height: 1.55;
            }}

            .container {{
                width: 100%;
                max-width: 1040px;
                margin: 0 auto;
            }}

            .brand {{
                display: flex;
                align-items: center;
                gap: 12px;
                padding-bottom: 22px;
                border-bottom: 1px solid var(--border);
            }}

            .brand-icon {{
                width: 46px;
                height: 46px;
                display: grid;
                place-items: center;
                border-radius: 14px;
                background: #1e3a66;
                font-size: 23px;
            }}

            .brand h1 {{
                margin: 0;
                font-size: 21px;
                letter-spacing: -.4px;
            }}

            .brand p {{
                margin: 3px 0 0;
                color: var(--muted);
                font-size: 13px;
            }}

            .tabs {{
                display: flex;
                gap: 8px;
                margin: 22px 0 30px;
                padding: 6px;
                background: #0b1322;
                border: 1px solid var(--border);
                border-radius: 13px;
            }}

            .tabs a {{
                flex: 1;
                text-align: center;
                padding: 12px 10px;
                border-radius: 9px;
                color: #aebed5;
                text-decoration: none;
                font-weight: 650;
                font-size: 14px;
                transition: background .15s ease;
            }}

            .tabs a:hover {{
                background: #19263c;
                color: white;
            }}

            .tabs a.active {{
                color: white;
                background: #2457a8;
            }}

            .page-heading {{
                margin-bottom: 22px;
            }}

            .eyebrow {{
                color: #7daeff;
                font-size: 11px;
                font-weight: 800;
                letter-spacing: 1.4px;
            }}

            h2 {{
                margin: 6px 0;
                font-size: clamp(23px, 4vw, 30px);
                letter-spacing: -.6px;
            }}

            .page-heading p {{
                color: var(--muted);
                margin: 7px 0;
            }}

            .notice {{
                padding: 17px 19px;
                margin: 20px 0 24px;
                background: #172238;
                border: 1px solid #314a70;
                border-left: 4px solid var(--blue);
                border-radius: 12px;
            }}

            .notice strong {{
                color: #d8e7ff;
            }}

            .notice p {{
                color: #bdcbe0;
                margin: 6px 0 0;
                font-size: 14px;
            }}

            .search-form {{
                display: flex;
                gap: 9px;
                margin: 22px 0;
                flex-wrap: wrap;
            }}

            .search-form input,
            .search-form select {{
                min-width: 0;
                flex: 1 1 220px;
                padding: 12px 13px;
                color: var(--text);
                background: var(--panel);
                border: 1px solid var(--border);
                border-radius: 9px;
                outline: none;
                font-size: 14px;
            }}

            .search-form input:focus,
            .search-form select:focus {{
                border-color: var(--blue);
            }}

            .section-label {{
                display: flex;
                justify-content: space-between;
                gap: 12px;
                flex-wrap: wrap;
                margin: 27px 0 14px;
                font-size: 13px;
                font-weight: 700;
            }}

            .muted {{
                color: var(--muted);
                font-size: 12px;
            }}

            .card {{
                padding: 21px;
                margin: 0 0 15px;
                background: linear-gradient(145deg, #121d30, #0d1626);
                border: 1px solid var(--border);
                border-radius: 15px;
                box-shadow: 0 8px 24px #00000012;
                overflow-wrap: anywhere;
            }}

            .card-top {{
                display: flex;
                align-items: center;
                justify-content: space-between;
                flex-wrap: wrap;
                gap: 10px;
                margin-bottom: 17px;
            }}

            .badge {{
                display: inline-flex;
                align-items: center;
                padding: 5px 9px;
                border-radius: 7px;
                font-size: 10px;
                font-weight: 850;
                letter-spacing: .7px;
            }}

            .badge.pending {{
                color: #ffdf93;
                background: #4a3514;
                border: 1px solid #73531c;
            }}

            .badge.resolved {{
                color: #9af2b6;
                background: #123b2a;
                border: 1px solid #216443;
            }}

            .badge.review {{
                color: #c6d9ff;
                background: #20385f;
                border: 1px solid #36588d;
            }}

            .person {{
                display: flex;
                align-items: center;
                gap: 14px;
                padding: 0 0 18px;
                border-bottom: 1px solid var(--border);
            }}

            .avatar,
            .avatar-placeholder {{
                width: 60px;
                height: 60px;
                flex-shrink: 0;
                border-radius: 15px;
                object-fit: cover;
                background: #263750;
            }}

            .avatar-placeholder {{
                display: grid;
                place-items: center;
                font-size: 25px;
            }}

            .person h3 {{
                margin: 3px 0;
                font-size: 17px;
                overflow-wrap: anywhere;
            }}

            .person p {{
                margin: 0;
                color: var(--muted);
                font-size: 13px;
            }}

            .details {{
                display: grid;
                grid-template-columns: repeat(2, minmax(0, 1fr));
                gap: 10px;
                margin: 17px 0;
            }}

            .details p {{
                display: flex;
                flex-direction: column;
                gap: 4px;
                min-width: 0;
                margin: 0;
                padding: 11px 12px;
                background: #0a1220;
                border: 1px solid #202e44;
                border-radius: 9px;
            }}

            .details p span {{
                color: var(--muted);
                font-size: 11px;
            }}

            .details p strong {{
                font-size: 13px;
                font-weight: 650;
                overflow-wrap: anywhere;
            }}

            .reason-box {{
                margin-top: 12px;
                padding: 14px;
                background: #0a1425;
                border: 1px solid #263954;
                border-radius: 10px;
            }}

            .reason-box p {{
                margin: 7px 0 0;
                white-space: pre-wrap;
                overflow-wrap: anywhere;
                font-size: 14px;
            }}

            .description-box {{
                background: #101a2a;
            }}

            .person-summary {{
                display: flex;
                justify-content: space-between;
                align-items: center;
                gap: 10px;
                flex-wrap: wrap;
                margin-top: 15px;
                padding-top: 14px;
                border-top: 1px solid var(--border);
            }}

            .person-summary strong {{
                font-size: 13px;
            }}

            .actions,
            .filters {{
                display: flex;
                gap: 9px;
                flex-wrap: wrap;
                align-items: center;
                margin-top: 18px;
            }}

            .actions form {{
                margin: 0;
            }}

            .button {{
                display: inline-flex;
                align-items: center;
                justify-content: center;
                gap: 6px;
                min-height: 39px;
                padding: 10px 14px;
                border: 1px solid transparent;
                border-radius: 9px;
                color: #fff;
                text-decoration: none;
                font-family: inherit;
                font-size: 13px;
                font-weight: 750;
                cursor: pointer;
                transition: filter .15s ease, transform .15s ease;
            }}

            .button:hover {{
                filter: brightness(1.13);
                transform: translateY(-1px);
            }}

            .primary {{
                background: #245cc1;
            }}

            .success {{
                background: #147d4a;
            }}

            .warning {{
                background: #b77912;
                color: #fff;
            }}

            .empty {{
                padding: 42px 18px;
                text-align: center;
                background: var(--panel);
                border: 1px dashed #34465f;
                border-radius: 14px;
            }}

            .empty-icon {{
                font-size: 34px;
            }}

            .empty h3 {{
                margin: 10px 0 5px;
            }}

            .empty p {{
                color: var(--muted);
                margin: 0;
                font-size: 13px;
            }}

            @media (max-width: 600px) {{

                body {{
                    padding: 16px 11px 35px;
                }}

                .tabs {{
                    gap: 4px;
                }}

                .tabs a {{
                    padding: 11px 5px;
                    font-size: 12px;
                }}

                .card {{
                    padding: 15px;
                    border-radius: 12px;
                }}

                .details {{
                    grid-template-columns: minmax(0, 1fr);
                }}

                .actions,
                .actions form,
                .actions .button {{
                    width: 100%;
                }}

                .search-form .button {{
                    width: 100%;
                }}
            }}

        </style>

    </head>

    <body>

        <main class="container">

            <header class="brand">

                <div class="brand-icon">🛡️</div>

                <div>
                    <h1>AeronAI</h1>
                    <p>Painel de administração e moderação</p>
                </div>

            </header>

            <nav class="tabs">

                <a class="{tickets_ativo}"
                   href="/admin/tickets">
                    🎫 Tickets de suporte
                </a>

                <a class="{denuncias_ativo}"
                   href="/admin/tickets?section=reports">
                    🛡️ Denúncias
                </a>

            </nav>

            {conteudo}

        </main>

    </body>
    </html>
    """

@app.route("/admin/ticket/<int:ticket_id>/delete", methods=["POST"])
def aeron_admin_delete_ticket(ticket_id):
    admin_id = session.get("admin_ticket_id")
    if not admin_id or not is_admin(admin_id):
        return redirect("/admin/tickets/login")
    ticket = db.session.get(Ticket, ticket_id)
    if not ticket:
        return "Ticket não encontrado.", 404
    try:
        # Remover primeiro as mensagens para respeitar a chave estrangeira.
        TicketMessage.query.filter_by(ticket_id=ticket.id).delete(synchronize_session=False)
        ticket_title = str(ticket.title or "")
        db.session.delete(ticket)
        db.session.commit()
        try:
            registar_acao_admin(admin_id=int(admin_id), action="ticket_deleted", target_type="ticket", target_id=ticket_id, description=f"Ticket #{ticket_id} apagado ({ticket_title[:100]})")
        except Exception:
            app.logger.exception("Não foi possível registar a eliminação do ticket %s", ticket_id)
        return redirect("/admin/tickets")
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao apagar ticket %s", ticket_id)
        return "Não foi possível apagar o ticket. Verifica se existem outros registos associados.", 500


@app.route("/admin/report/<int:report_id>/delete", methods=["POST"])
def aeron_admin_delete_report(report_id):
    admin_id = session.get("admin_ticket_id")
    if not admin_id or not is_admin(admin_id):
        return redirect("/admin/tickets/login")
    report = db.session.get(Report, report_id)
    if not report:
        return "Denúncia não encontrada.", 404
    try:
        db.session.delete(report)
        db.session.commit()
        try:
            registar_acao_admin(admin_id=int(admin_id), action="report_deleted", target_type="report", target_id=report_id, description=f"Denúncia #{report_id} apagada")
        except Exception:
            app.logger.exception("Não foi possível registar a eliminação da denúncia %s", report_id)
        return redirect("/admin/tickets?section=reports")
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao apagar denúncia %s", report_id)
        return "Não foi possível apagar a denúncia.", 500


@app.route("/admin/message-report/<int:report_id>/delete", methods=["POST"])
def aeron_admin_delete_message_report(report_id):
    admin_id = session.get("admin_ticket_id")
    if not admin_id or not is_admin(admin_id):
        return redirect("/admin/tickets/login")
    report = db.session.get(MessageReport, report_id)
    if not report:
        return "Denúncia de mensagem não encontrada.", 404
    try:
        db.session.delete(report)
        db.session.commit()
        try:
            registar_acao_admin(admin_id=int(admin_id), action="message_report_deleted", target_type="message_report", target_id=report_id, description=f"Denúncia de mensagem #{report_id} apagada")
        except Exception:
            app.logger.exception("Não foi possível registar a eliminação da denúncia de mensagem %s", report_id)
        return redirect("/admin/tickets?section=reports")
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao apagar denúncia de mensagem %s", report_id)
        return "Não foi possível apagar a denúncia de mensagem.", 500


@app.route("/admin/report/<int:report_id>/resolve", methods=["POST"])
def resolver_denuncia_report(report_id):
    admin_id = session.get("admin_ticket_id") or session.get("user_id")
    if not is_admin(admin_id):
        return jsonify(status="error", error="Sem permissão."), 403

    denuncia = db.session.get(Report, report_id)
    if not denuncia:
        return "Denúncia não encontrada.", 404

    estado_atual = str(denuncia.estado or "").strip().lower()
    if estado_atual in ("resolvido", "resolvida", "resolved", "closed", "fechado", "fechada"):
        return redirect("/admin/tickets?section=reports")

    try:
        denuncia.estado = "resolvido"
        denuncia.resolvido_por = int(admin_id)
        denuncia.resolvido_em = datetime.utcnow()
        db.session.commit()

        registar_acao_admin(
            admin_id=admin_id,
            action="report_resolved",
            target_type="report",
            target_id=denuncia.id,
            description=f"Denúncia de conteúdo #{denuncia.id} resolvida"
        )
        return redirect("/admin/tickets?section=reports")
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao resolver denúncia %s", report_id)
        return "Não foi possível resolver a denúncia.", 500


def _render_admin_login_page(error_title=None, error_message=None, status_code=200, username=""):
    """Ecrã de login e mensagens de acesso do painel AERON."""
    titulo = escape(error_title or "Acesso administrativo")
    mensagem = escape(error_message or "Inicia sessão para gerir os tickets de suporte.")
    nome = escape(username or "")
    erro_html = ""
    if error_title:
        erro_html = f"""
        <section class="error-card" role="alert">
            <div class="warning">⚠️</div>
            <h1>{titulo}</h1>
            <p>{mensagem}</p>
            <a class="retry" href="/admin/tickets/login">Voltar ao login</a>
        </section>
        """
    else:
        erro_html = f"""
        <section class="login-card">
            <h1>Área administrativa</h1>
            <p class="subtitle">Entra com a tua conta AERON de administrador.</p>
            <form method="POST" action="/admin/tickets/login">
                <label for="username">Nome de utilizador</label>
                <input id="username" name="username" autocomplete="username"
                       value="{nome}" placeholder="O teu username" required>
                <label for="password">Palavra-passe</label>
                <input id="password" name="password" type="password"
                       autocomplete="current-password" placeholder="A tua palavra-passe" required>
                <button type="submit">Entrar no painel</button>
            </form>
            <a class="back" href="/">← Voltar ao início</a>
        </section>
        """
    html = f"""<!doctype html>
<html lang="pt">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#0b1224">
<title>AERON · {titulo if error_title else 'Login administrativo'}</title>
<style>
*{{box-sizing:border-box}}
body{{margin:0;min-height:100vh;font-family:Arial,Helvetica,sans-serif;color:#f8fafc;
background:linear-gradient(90deg,#080d1b 0%,#101a32 24%,#101a32 75%,#2455b7 100%);
display:flex;align-items:center;justify-content:center;padding:24px}}
.shell{{width:min(700px,100%);min-height:590px;background:#0e172c;
border-left:1px solid rgba(245,190,65,.2);border-right:1px solid rgba(245,190,65,.2);
display:flex;flex-direction:column;align-items:center;justify-content:center;
padding:34px 28px;text-align:center;box-shadow:0 24px 80px #0008}}
.logo{{width:150px;height:150px;object-fit:contain;margin:0 auto 28px}}
h1{{font-size:clamp(25px,4vw,36px);margin:0 0 18px;font-weight:800}}
.subtitle{{color:#cbd5e1;line-height:1.7;margin:0 0 25px}}
.login-card,.error-card{{width:min(100%,440px)}}
.login-card form{{display:flex;flex-direction:column;text-align:left;gap:10px}}
label{{font-size:13px;color:#cbd5e1;font-weight:700;margin-top:8px}}
input{{width:100%;padding:14px 15px;border-radius:10px;border:1px solid #334155;
background:#091225;color:white;outline:none;font-size:15px}}
input:focus{{border-color:#eabf43;box-shadow:0 0 0 3px #eabf4322}}
button,.retry{{display:inline-block;margin-top:18px;padding:14px 20px;border:0;border-radius:10px;
background:linear-gradient(135deg,#f6cf55,#e7a92b);color:#111827;font-weight:800;
font-size:15px;text-decoration:none;cursor:pointer}}
.back{{display:inline-block;margin-top:22px;color:#cbd5e1;text-decoration:none;font-size:14px}}
.warning{{font-size:58px;margin-bottom:20px}}
.error-card p{{font-size:16px;line-height:1.7;color:#cbd5e1;margin:0}}
.error-card .retry{{margin-top:28px}}
@media(max-width:600px){{body{{padding:0;background:#0e172c}}.shell{{min-height:100vh;border:0;padding:28px 22px;box-shadow:none}}.logo{{width:125px;height:125px}}}}
</style>
</head>
<body><main class="shell">
<img class="logo" src="/static/LOGO/AERON.png" alt="Logótipo AERON"
     onerror="this.style.display='none'">
{erro_html}
</main></body></html>"""
    return html, status_code


@app.route("/admin/tickets/login", methods=["GET", "POST"])
def admin_ticket_login():
    if request.method == "POST":
        username = (request.form.get("username") or "").strip()
        password = request.form.get("password") or ""

        user = User.query.filter(
            func.lower(User.username) == username.lower()
        ).first()

        if not user:
            html, code = _render_admin_login_page(
                "Conta inexistente",
                "Não encontrámos nenhuma conta AERON com esse nome de utilizador. Confirma os dados e tenta novamente.",
                404,
                username
            )
            return html, code

        if not user.password or not hmac.compare_digest(
            str(user.password), str(hash_password(password))
        ):
            html, code = _render_admin_login_page(
                "Dados de acesso inválidos",
                "A palavra-passe introduzida não está correta. Verifica os teus dados e tenta novamente.",
                401,
                username
            )
            return html, code

        if not is_admin(user.id):
            html, code = _render_admin_login_page(
                "Acesso restrito",
                "Esta conta existe, mas não possui permissões de administrador para aceder ao painel de tickets.",
                403,
                username
            )
            return html, code

        session["admin_ticket_id"] = user.id
        return redirect("/admin/tickets")

    html, code = _render_admin_login_page()
    return html, code


@app.route("/ticket/<int:ticket_id>/request-close/user", methods=["POST"])
def request_close_user(ticket_id):

    ticket = Ticket.query.get(ticket_id)
    if not ticket:
        return "Ticket não encontrado", 404
    try:
        viewer_id = int(session.get("user_id") or 0)
    except (TypeError, ValueError):
        viewer_id = 0
    if not viewer_id or viewer_id != int(ticket.user_id):
        return "Não tens autorização para pedir o fecho deste ticket.", 403
    if str(ticket.status or "").lower() in ("closed", "fechado", "fechada", "resolved", "resolvido", "resolvida"):
        return "Este ticket já está fechado.", 409

    ticket.close_requested_by = "user"
    ticket.close_pending = True

    db.session.commit()

    return redirect(f"/ticket/{ticket_id}")
    
@app.route("/get-user-by-email", methods=["POST"])
def get_user_by_email():

    data = request.get_json(silent=True) or {}

    email = data.get("email")

    if not email:
        return {
            "status": "error",
            "msg": "Email required"
        }, 400

    user = User.query.filter_by(email=email).first()

    if not user:
        return {
            "status": "error",
            "msg": "User not found"
        }, 404

    return {
        "status": "ok",

        # 🔥 para poderes usar data["user_id"]
        "user_id": user.id,

        "user": {
            "id": user.id,
            "username": user.username,
            "email": user.email,
            "email_recuperacao": user.email_recuperacao,

            "account_status": getattr(user, "account_status", "active"),
            "ia_status": getattr(user, "ia_status", "ok"),
            "email_status": getattr(user, "email_status", "ok"),
            "status_reason": getattr(user, "status_reason", "")
        }
    }

@app.route("/ticket/<int:ticket_id>/request-close/admin", methods=["POST"])
def request_close_admin(ticket_id):
    # O pedido de fecho é uma ação exclusiva do titular do ticket.
    return "Apenas o utilizador pode pedir o fecho do ticket.", 403

@app.route("/ticket/<int:ticket_id>/confirm-close", methods=["POST"])
def confirm_close(ticket_id):

    ticket = Ticket.query.get(ticket_id)
    if not ticket:
        return "Ticket não encontrado", 404
    try:
        viewer_id = int(session.get("user_id") or 0)
    except (TypeError, ValueError):
        viewer_id = 0
    if not viewer_id or viewer_id != int(ticket.user_id):
        return "Apenas o utilizador que criou o ticket pode confirmar o fecho.", 403
    if not bool(getattr(ticket, "close_pending", False)) or str(getattr(ticket, "close_requested_by", "") or "").lower() != "user":
        return "Não existe um pedido de fecho pendente do utilizador.", 409

    ja_estava_fechado = str(ticket.status or "").lower() in {
        "closed", "fechado", "fechada", "resolved", "resolvido", "resolvida"
    }
    actor = _aeron_current_user()
    if _aeron_is_admin(actor) and not ticket.admin_id:
        ticket.admin_id = actor.id

    ticket.status = "closed"
    ticket.close_pending = False

    try:
        db.session.commit()
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao fechar ticket %s", ticket_id)
        return "Não foi possível fechar o ticket.", 500

    if _aeron_is_admin(actor) and not ja_estava_fechado:
        registar_acao_admin(
            admin_id=actor.id,
            action="ticket_resolved",
            target_type="ticket",
            target_id=ticket.id,
            description=f"Ticket #{ticket.id} fechado pelo administrador"
        )

    return redirect(f"/ticket/{ticket_id}")

@app.route("/ticket/<int:ticket_id>/reopen", methods=["POST"])
def admin_reopen_ticket(ticket_id):
    """Reabre um ticket fechado, apenas para administradores autenticados."""
    admin_id = session.get("admin_ticket_id")
    if not admin_id or not is_admin(admin_id):
        return redirect("/admin/tickets/login")

    ticket = db.session.get(Ticket, ticket_id)
    if not ticket:
        return "Ticket não encontrado.", 404

    ticket.status = "open"
    ticket.close_pending = False
    if hasattr(ticket, "close_requested_by"):
        ticket.close_requested_by = None

    try:
        db.session.commit()
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao reabrir ticket %s", ticket_id)
        return "Não foi possível reabrir o ticket.", 500

    try:
        registar_acao_admin(
            admin_id=int(admin_id),
            action="ticket_reopened",
            target_type="ticket",
            target_id=ticket.id,
            description=f"Ticket #{ticket.id} reaberto pelo administrador"
        )
    except Exception:
        # A reabertura já foi guardada; uma falha no registo secundário
        # não deve fazer parecer que a operação principal falhou.
        app.logger.exception("Não foi possível registar a reabertura do ticket %s", ticket_id)

    return redirect(f"/admin/ticket/{ticket_id}")


@app.route("/ticket/<int:ticket_id>/rate", methods=["POST"])
def rate_admin(ticket_id):
    """
    Endpoint único de avaliação do cliente.
    Aceita application/x-www-form-urlencoded (form HTML) e JSON,
    valida sessão/propriedade/fecho/nota e impede avaliações duplicadas.
    """
    raw_user_id = session.get("user_id")
    if not raw_user_id:
        if request.is_json:
            return jsonify(status="error", error="Inicia sessão para avaliar este ticket."), 401
        return "Sessão não encontrada. Inicia sessão novamente.", 401

    try:
        user_id = int(raw_user_id)
    except (TypeError, ValueError):
        return jsonify(status="error", error="Sessão inválida."), 401

    user = db.session.get(User, user_id)
    if (
        not user
        or getattr(user, "apagado", False)
        or getattr(user, "banido", False)
        or getattr(user, "bloqueado", False)
        or not getattr(user, "ativo", True)
        or getattr(user, "desativado_em", None) is not None
    ):
        return jsonify(status="error", error="A sessão já não é válida."), 401

    ticket = db.session.get(Ticket, ticket_id)
    if not ticket:
        return ("Ticket não encontrado.", 404)

    if int(ticket.user_id) != user_id:
        return ("Não tens autorização para avaliar este ticket.", 403)

    # A avaliação só pode ser submetida depois de o atendimento estar fechado.
    if str(ticket.status or "").strip().lower() not in {
        "closed", "fechado", "fechada", "resolved", "resolvido", "resolvida"
    }:
        return ("Só podes avaliar um ticket depois de estar fechado.", 409)

    if ticket.rating is not None:
        return ("Este ticket já foi avaliado.", 409)

    data = request.get_json(silent=True) if request.is_json else request.form
    data = data or {}
    raw_rating = data.get("rating")

    try:
        # Não aceitar floats, strings vazias, booleanos nem valores fora do intervalo.
        if isinstance(raw_rating, bool) or raw_rating is None:
            raise ValueError
        rating = int(str(raw_rating).strip())
    except (TypeError, ValueError, OverflowError):
        if request.is_json:
            return jsonify(status="error", error="Avaliação inválida. Escolhe de 1 a 5 estrelas."), 400
        return ("Avaliação inválida. Escolhe de 1 a 5 estrelas.", 400)

    if rating < 1 or rating > 5:
        if request.is_json:
            return jsonify(status="error", error="A avaliação deve estar entre 1 e 5 estrelas."), 400
        return ("A avaliação deve estar entre 1 e 5 estrelas.", 400)

    # Só se contabilizam avaliações que possam ser associadas ao administrador
    # responsável. O ticket recebe admin_id quando um administrador o abre.
    if not ticket.admin_id:
        return ("Este ticket ainda não tem um administrador responsável atribuído.", 409)

    try:
        ticket.rating = rating
        ticket.rating_at = datetime.utcnow()
        ticket.updated_at = datetime.utcnow()
        db.session.commit()
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao guardar avaliação do ticket %s", ticket_id)
        return ("Não foi possível guardar a avaliação. Tenta novamente.", 500)

    if request.is_json:
        return jsonify(status="ok", rating=rating, ticket_id=ticket.id), 200
    return redirect("/suporte", code=303)


@app.route("/ticket/<int:ticket_id>/messages")
def get_messages(ticket_id):

    messages = TicketMessage.query.filter_by(ticket_id=ticket_id)\
        .order_by(TicketMessage.id.asc()).all()

    html = """
    <div style="display:flex;flex-direction:column;gap:10px;font-family:Arial;">
    """

    for m in messages:

        is_admin = (m.sender == "admin")

        align = "flex-end" if is_admin else "flex-start"
        bubble_color = "#2563eb" if is_admin else "#0b1220"
        text_color = "white"
        name_color = "#22c55e" if is_admin else "#60a5fa"

        html += f"""
        <div style="display:flex;justify-content:{align};">

            <div style="
                max-width:70%;
                background:{bubble_color};
                padding:10px 12px;
                border-radius:14px;
                color:{text_color};
                box-shadow:0 4px 12px rgba(0,0,0,0.25);
                position:relative;
            ">

                <div style="font-size:12px;color:{name_color};margin-bottom:4px;font-weight:bold;">
                    {m.sender.upper()}
                </div>

                <div style="font-size:14px;line-height:1.4;">
                    {m.message}
                </div>

            </div>

        </div>
        """

    html += "</div>"

    return html
    
@app.route("/admin/stats", methods=["GET"])
def admin_stats():
    requester = _aeron_current_user()
    if not requester or not _aeron_is_admin(requester):
        return redirect("/admin/tickets/login")

    html = r"""<!doctype html>
<html lang="pt">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="theme-color" content="#0b1224">
<title>AERON · Estatísticas administrativas</title>
<script src="https://cdn.jsdelivr.net/npm/chart.js"></script>
<style>
#aeron-splash{position:fixed;inset:0;z-index:3000;background:#050b14;display:flex;align-items:center;justify-content:center;animation:aeronSplashFade 3.1s ease forwards;pointer-events:none}#aeron-splash img{width:clamp(110px,18vw,220px);height:auto;opacity:0;transform:scale(.62);animation:aeronLogoIntro 2.8s ease forwards}@keyframes aeronLogoIntro{0%{opacity:0;transform:scale(.62)}18%{opacity:1;transform:scale(.82)}62%{opacity:1;transform:scale(1.38)}84%{opacity:.35;transform:scale(1.58)}100%{opacity:0;transform:scale(1.72)}}@keyframes aeronSplashFade{0%,78%{opacity:1}100%{opacity:0;visibility:hidden}}body.aeron-loading{overflow:hidden}
*{box-sizing:border-box}body{margin:0;background:radial-gradient(circle at top left,#172b55 0,#0b1224 48%,#070b15 100%);color:#e5e7eb;font-family:Arial,Helvetica,sans-serif;padding:26px}
main{max-width:1280px;margin:auto}.top{display:flex;align-items:center;justify-content:space-between;gap:18px;flex-wrap:wrap}
.back{color:#f5c84b;text-decoration:none;font-weight:700}.eyebrow{color:#f5c84b;font-size:12px;letter-spacing:2px;font-weight:800}
h1{font-size:clamp(25px,4vw,36px);margin:8px 0}.muted{color:#94a3b8;line-height:1.6}
.filters,.card,.panel{background:rgba(17,27,48,.94);border:1px solid #293953;border-radius:17px;box-shadow:0 12px 35px #0003}
.filters{display:flex;gap:12px;align-items:end;flex-wrap:wrap;padding:16px;margin:24px 0}
.filters label{display:flex;flex-direction:column;gap:7px;color:#aebbd0;font-size:12px;font-weight:700}
select{min-width:130px;padding:11px 12px;border:1px solid #3a4b67;border-radius:9px;background:#0b1426;color:white}
button{padding:12px 17px;border:0;border-radius:9px;background:linear-gradient(135deg,#f5d35f,#dba52b);font-weight:800;color:#111827;cursor:pointer}
.cards{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:14px;margin:18px 0}
.card{padding:18px}.metric-label{color:#9eabc0;font-size:13px}.metric{font-size:30px;font-weight:800;color:#f5c84b;margin-top:8px}
.grid{display:grid;grid-template-columns:minmax(0,1.7fr) minmax(280px,1fr);gap:16px;margin-top:16px}
.panel{padding:19px;min-width:0}.panel h2{font-size:18px;margin:0 0 7px}.chart-wrap{height:320px;position:relative;margin-top:14px}
.table-wrap{overflow:auto}table{width:100%;border-collapse:collapse;min-width:650px;margin-top:12px}
th,td{text-align:left;padding:12px;border-bottom:1px solid #293953;font-size:13px}th{color:#f5c84b}
.status{color:#93c5fd;font-size:13px;min-height:20px}.stars{color:#f5c84b;white-space:nowrap}
.empty{padding:24px;text-align:center;color:#94a3b8}
@media(max-width:850px){.cards{grid-template-columns:repeat(2,minmax(0,1fr))}.grid{grid-template-columns:1fr}}
@media(max-width:520px){body{padding:15px}.cards{gap:9px}.card{padding:14px}.metric{font-size:24px}.filters{align-items:stretch}.filters label,select,button{width:100%}.chart-wrap{height:280px}}
</style>
</head>
<body><main>
<div class="top"><div><div class="eyebrow">AERON · PAINEL DE CONTROLO</div><h1>Estatísticas dos administradores</h1><p class="muted">Atividade administrativa e avaliações reais dos tickets.</p></div><a class="back" href="/admin/dashboard">← Voltar ao painel</a></div>
<section class="filters">
<label>Mês<select id="month"></select></label>
<label>Ano<select id="year"></select></label>
<label>Administrador<select id="admin"><option value="">Todos os administradores</option></select></label>
<button id="apply">Atualizar estatísticas</button>
</section>
<div class="status" id="status" role="status"></div>
<section class="cards">
<div class="card"><div class="metric-label">Administradores</div><div class="metric" id="mAdmins">—</div></div>
<div class="card"><div class="metric-label">Ações concluídas no mês</div><div class="metric" id="mActions">—</div></div>
<div class="card"><div class="metric-label">Avaliações no mês</div><div class="metric" id="mRatings">—</div></div>
<div class="card"><div class="metric-label">Média de estrelas</div><div class="metric" id="mAverage">—</div></div>
</section>
<section class="grid">
<div class="panel"><h2>Atividade diária</h2><p class="muted">Cada dia do mês aparece no gráfico, incluindo dias sem ações.</p><div class="chart-wrap"><canvas id="activityChart"></canvas></div></div>
<div class="panel"><h2>Distribuição das avaliações</h2><p class="muted">Quantidade de avaliações por número de estrelas.</p><div class="chart-wrap"><canvas id="ratingChart"></canvas></div></div>
</section>
<section class="panel" style="margin-top:16px"><h2>Comparação dos administradores</h2><p class="muted">A média é calculada separadamente para cada administrador responsável pelo ticket.</p>
<div class="table-wrap"><table><thead><tr><th>Administrador</th><th>Ações no mês</th><th>Tickets atribuídos</th><th>Avaliações</th><th>Média</th><th>1★</th><th>2★</th><th>3★</th><th>4★</th><th>5★</th></tr></thead><tbody id="adminRows"><tr><td colspan="10" class="empty">A carregar…</td></tr></tbody></table></div></section>
</main>
<script>
const monthNames=['Janeiro','Fevereiro','Março','Abril','Maio','Junho','Julho','Agosto','Setembro','Outubro','Novembro','Dezembro'];
const monthEl=document.getElementById('month'),yearEl=document.getElementById('year'),adminEl=document.getElementById('admin');
const now=new Date();
monthNames.forEach((m,i)=>{const o=document.createElement('option');o.value=i+1;o.textContent=m;monthEl.appendChild(o)});
monthEl.value=now.getMonth()+1;
for(let y=2024;y<=2030;y++){const o=document.createElement('option');o.value=y;o.textContent=y;yearEl.appendChild(o)}
yearEl.value=(now.getFullYear()>=2024&&now.getFullYear()<=2030)?now.getFullYear():2024;
let activityChart=null,ratingChart=null,adminOptionsLoaded=false;
function number(v){return new Intl.NumberFormat('pt-PT').format(v||0)}
async function loadStats(){
 const status=document.getElementById('status');status.textContent='A carregar dados reais da base de dados…';
 const params=new URLSearchParams({month:monthEl.value,year:yearEl.value});
 if(adminEl.value)params.set('admin_id',adminEl.value);
 try{
  const response=await fetch('/admin/stats/data?'+params.toString(),{credentials:'same-origin'});
  const data=await response.json();
  if(!response.ok)throw new Error(data.error||'Não foi possível carregar as estatísticas.');
  if(!adminOptionsLoaded){
   data.admins.forEach(a=>{const o=document.createElement('option');o.value=a.id;o.textContent=a.username+' (#'+a.id+')';adminEl.appendChild(o)});
   adminOptionsLoaded=true;
  }
  document.getElementById('mAdmins').textContent=number(data.summary.admins);
  document.getElementById('mActions').textContent=number(data.summary.actions);
  document.getElementById('mRatings').textContent=number(data.summary.ratings);
  document.getElementById('mAverage').textContent=data.summary.average.toFixed(2)+' / 5';
  const labels=data.labels;
  const colors=['#60a5fa','#fbbf24','#34d399','#f472b6','#a78bfa','#fb923c','#22d3ee','#f87171'];
  const datasets=data.activity.map((a,i)=>({label:a.username,data:a.values,backgroundColor:colors[i%colors.length]+'bb',borderColor:colors[i%colors.length],borderWidth:1,borderRadius:4}));
  if(activityChart)activityChart.destroy();
  activityChart=new Chart(document.getElementById('activityChart'),{type:'bar',data:{labels,datasets},options:{responsive:true,maintainAspectRatio:false,interaction:{mode:'index',intersect:false},scales:{x:{ticks:{color:'#aebbd0'},grid:{color:'#26364f'}},y:{beginAtZero:true,ticks:{precision:0,color:'#aebbd0'},grid:{color:'#26364f'}}},plugins:{legend:{labels:{color:'#dbe5f4'}},tooltip:{enabled:true}}}});
  if(ratingChart)ratingChart.destroy();
  ratingChart=new Chart(document.getElementById('ratingChart'),{type:'bar',data:{labels:['1 estrela','2 estrelas','3 estrelas','4 estrelas','5 estrelas'],datasets:[{label:'Avaliações',data:data.summary.distribution,backgroundColor:['#ef4444','#f97316','#eab308','#84cc16','#22c55e']}]},options:{responsive:true,maintainAspectRatio:false,scales:{x:{ticks:{color:'#aebbd0'},grid:{display:false}},y:{beginAtZero:true,ticks:{precision:0,color:'#aebbd0'},grid:{color:'#26364f'}}},plugins:{legend:{display:false}}}});
  const body=document.getElementById('adminRows');body.replaceChildren();
  if(!data.admins.length){const tr=document.createElement('tr');const td=document.createElement('td');td.colSpan=10;td.className='empty';td.textContent='Ainda não existem administradores.';tr.appendChild(td);body.appendChild(tr)}
  data.admins.forEach(a=>{
   const tr=document.createElement('tr');
   [a.username+' (#'+a.id+')',number(a.actions),number(a.tickets),number(a.rating_count),a.average.toFixed(2)+' / 5',...a.distribution.map(number)].forEach((v,i)=>{const td=document.createElement('td');td.textContent=v;if(i===4)td.className='stars';tr.appendChild(td)});
   body.appendChild(tr);
  });
  status.textContent='Dados atualizados para '+monthNames[Number(monthEl.value)-1]+' de '+yearEl.value+'.';
 }catch(e){status.textContent=e.message}
}
document.getElementById('apply').addEventListener('click',loadStats);
loadStats();
</script>
</body></html>"""
    return html


@app.route("/admin/stats/data", methods=["GET"])
def admin_stats_data():
    requester = _aeron_current_user()
    if not requester or not _aeron_is_admin(requester):
        return jsonify(status="error", error="Acesso reservado a administradores."), 403

    try:
        now = datetime.utcnow()
        month = request.args.get("month", type=int) or now.month
        year = request.args.get("year", type=int) or now.year
        if month < 1 or month > 12 or year < 2024 or year > 2030:
            return jsonify(status="error", error="Mês ou ano inválido."), 400

        selected_admin_id = request.args.get("admin_id", type=int)
        start = datetime(year, month, 1)
        if month == 12:
            end = datetime(year + 1, 1, 1)
        else:
            end = datetime(year, month + 1, 1)

        import calendar
        days_in_month = calendar.monthrange(year, month)[1]
        labels = [str(day) for day in range(1, days_in_month + 1)]

        admins_query = User.query.filter(
            db.or_(User.role == "admin", User.id == 1)
        ).order_by(User.id.asc())
        admins = admins_query.all()
        if selected_admin_id is not None:
            selected = next((a for a in admins if a.id == selected_admin_id), None)
            if selected is None:
                return jsonify(status="error", error="Administrador não encontrado."), 404
            admins = [selected]

        result_admins = []
        activity_datasets = []
        total_actions = 0
        total_ratings = 0
        total_rating_sum = 0
        total_distribution = [0, 0, 0, 0, 0]
        total_tickets = 0

        for admin in admins:
            actions = (
                AdminAction.query
                .filter(
                    AdminAction.admin_id == admin.id,
                    AdminAction.created_at >= start,
                    AdminAction.created_at < end
                )
                .order_by(AdminAction.created_at.asc(), AdminAction.id.asc())
                .all()
            )

            daily = [0] * days_in_month
            for action in actions:
                if action.created_at:
                    day_index = action.created_at.day - 1
                    if 0 <= day_index < days_in_month:
                        daily[day_index] += 1

            rating_date = func.coalesce(Ticket.rating_at, Ticket.updated_at)
            rated_tickets = (
                Ticket.query
                .filter(
                    Ticket.admin_id == admin.id,
                    Ticket.rating.isnot(None),
                    rating_date >= start,
                    rating_date < end
                )
                .all()
            )

            distribution = [0, 0, 0, 0, 0]
            rating_sum = 0
            for ticket in rated_tickets:
                try:
                    value = int(ticket.rating)
                except (TypeError, ValueError):
                    continue
                if 1 <= value <= 5:
                    distribution[value - 1] += 1
                    rating_sum += value

            rating_count = sum(distribution)
            average = round(rating_sum / rating_count, 2) if rating_count else 0.0
            ticket_count = Ticket.query.filter_by(admin_id=admin.id).count()

            result_admins.append({
                "id": admin.id,
                "username": admin.username or ("Administrador #" + str(admin.id)),
                "actions": len(actions),
                "tickets": ticket_count,
                "rating_count": rating_count,
                "average": average,
                "distribution": distribution
            })
            activity_datasets.append({
                "id": admin.id,
                "username": admin.username or ("Administrador #" + str(admin.id)),
                "values": daily
            })

            total_actions += len(actions)
            total_ratings += rating_count
            total_rating_sum += rating_sum
            total_tickets += ticket_count
            total_distribution = [
                total_distribution[i] + distribution[i] for i in range(5)
            ]

        summary_average = (
            round(total_rating_sum / total_ratings, 2)
            if total_ratings else 0.0
        )

        return jsonify({
            "status": "ok",
            "month": month,
            "year": year,
            "selected_admin_id": selected_admin_id,
            "labels": labels,
            "admins": result_admins,
            "activity": activity_datasets,
            "summary": {
                "admins": len(result_admins),
                "actions": total_actions,
                "tickets": total_tickets,
                "ratings": total_ratings,
                "average": summary_average,
                "distribution": total_distribution
            }
        }), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao calcular estatísticas administrativas")
        return jsonify(status="error", error="Não foi possível carregar as estatísticas."), 500


@app.route("/ticket/<int:ticket_id>/messages/json")
def messages_json(ticket_id):

    messages = TicketMessage.query.filter_by(ticket_id=ticket_id)\
        .order_by(TicketMessage.id.asc()).all()

    return jsonify([
        {
            "sender": m.sender,
            "message": m.message,
            "id": m.id
        }
        for m in messages
    ])

@app.route("/ticket/<int:ticket_id>/messages/live")
def messages_live(ticket_id):

    last_id = request.args.get("last_id", 0)

    messages = TicketMessage.query.filter(
        TicketMessage.ticket_id == ticket_id,
        TicketMessage.id > last_id
    ).order_by(TicketMessage.id.asc()).all()

    return jsonify([
        {
            "id": m.id,
            "sender": m.sender,
            "message": m.message
        }
        for m in messages
    ])

@app.route("/notifications/<notif_id>/unread", methods=["POST"])
def aeron_notification_mark_unread(notif_id):
    user = mobile_user_atual()
    if not user: return jsonify(error="Inicia sessão."), 401
    notif = db.session.get(Notification, notif_id)
    if not notif: return jsonify(error="Notificação não encontrada."), 404
    if notif.user_id != user.id: return jsonify(error="Sem permissão."), 403
    notif.lida = False
    db.session.commit()
    return jsonify(status="ok", lida=False), 200

@app.route("/notifications/<notif_id>/delete", methods=["POST", "DELETE"])
def aeron_notification_delete(notif_id):
    user = mobile_user_atual()
    if not user: return jsonify(error="Inicia sessão."), 401
    notif = db.session.get(Notification, notif_id)
    if not notif: return jsonify(error="Notificação não encontrada."), 404
    if notif.user_id != user.id: return jsonify(error="Sem permissão."), 403
    db.session.delete(notif)
    db.session.commit()
    return jsonify(status="ok"), 200

@app.route("/notifications/<int:user_id>")
def notifications(user_id):
    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    if user.id != user_id:
        return jsonify(error="Sem permissão."), 403
    notifs = Notification.query.filter(
        Notification.user_id == user_id, Notification.tipo != "message"
    ).order_by(Notification.data.desc()).limit(50).all()

    return jsonify([
        {
            "id": n.id,
            "tipo": n.tipo,
            "from": n.origem_id,
            "post_id": n.post_id,
            "comment_id": n.comment_id,
            "lida": n.lida,
            "data": n.data.isoformat()
        }
        for n in notifs
    ])


@app.route("/follow/request", methods=["POST"])
def follow_request():
    data = request.get_json(silent=True) or {}

    from_user = data.get("from")
    to_user = data.get("to")

    if from_user is None or to_user is None:
        return jsonify(error="Falta identificar os utilizadores"), 400

    try:
        from_user = int(from_user)
        to_user = int(to_user)
    except (TypeError, ValueError):
        return jsonify(error="IDs inválidos"), 400

    if session.get("user_id") is not None and int(session.get("user_id")) != from_user:
        return jsonify(error="Não podes enviar pedidos em nome de outro utilizador."), 403

    if from_user == to_user:
        return jsonify(error="Não podes seguir a tua própria conta"), 400

    sender = db.session.get(User, from_user)
    receiver = db.session.get(User, to_user)

    if not sender or not receiver:
        return jsonify(error="Utilizador não encontrado"), 404

    # Não permitir pedidos entre utilizadores bloqueados.
    if existe_bloqueio(from_user, to_user):
        return jsonify(error="Não é possível enviar este pedido"), 403

    # Não criar pedidos duplicados pendentes.
    existing = FollowRequest.query.filter_by(
        sender_id=from_user,
        receiver_id=to_user,
        status="pending"
    ).first()

    if existing:
        return jsonify(status="already_pending"), 200

    pedido = FollowRequest(
        sender_id=from_user,
        receiver_id=to_user,
        status="pending"
    )

    try:
        db.session.add(pedido)
        db.session.commit()
        return jsonify(ok=True, status="pending"), 201
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao criar pedido para seguir")
        return jsonify(error="Não foi possível criar o pedido"), 500




@app.route("/follow/accept", methods=["POST"])
def accept_follow():
    data = request.get_json(silent=True) or {}

    pedido_id = data.get("id")
    user_id = data.get("user_id")

    if pedido_id is None or user_id is None:
        return jsonify(
            status="error",
            error="Falta o ID do pedido ou do utilizador."
        ), 400

    req = db.session.get(FollowRequest, pedido_id)

    if not req or req.status != "pending":
        return jsonify(
            status="error",
            error="Pedido inexistente ou já processado."
        ), 404

    # Converter para inteiro e validar o destinatário.
    try:
        user_id = int(user_id)
    except (TypeError, ValueError):
        return jsonify(
            status="error",
            error="ID de utilizador inválido."
        ), 400

    # Só quem recebeu o pedido pode aceitá-lo.
    if session.get("user_id") is not None and int(session.get("user_id")) != int(user_id):
        return jsonify(status="error", error="Sessão não autorizada."), 403

    if req.receiver_id != user_id:
        return jsonify(
            status="error",
            error="Não tens permissão para aceitar este pedido."
        ), 403

    try:
        # Verificar se a relação de seguimento já existe.
        follow_existente = Follow.query.filter_by(
            follower_id=req.sender_id,
            followed_id=req.receiver_id
        ).first()

        if not follow_existente:
            novo_follow = Follow(
                follower_id=req.sender_id,
                followed_id=req.receiver_id
            )
            db.session.add(novo_follow)

            # Notificar quem aceitou: ganhou um novo seguidor.
            notificacao = Notification(
                id=str(uuid.uuid4()),
                user_id=req.receiver_id,
                tipo="follow",
                origem_id=req.sender_id,
                mensagem="começou a seguir-te",
                lida=False,
                data=datetime.utcnow()
            )

            db.session.add(notificacao)

        # O pedido deixa de estar pendente.
        db.session.delete(req)

        # Guardar a relação e a notificação na mesma transação.
        db.session.commit()

        return jsonify(
            status="ok",
            message="Pedido aceite com sucesso."
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao aceitar pedido")
        return jsonify(
            status="error",
            error="Não foi possível aceitar o pedido."
        ), 500

@app.route("/follow/reject", methods=["POST"])
def reject_follow():

    data = request.get_json(force=True)

    req = FollowRequest.query.get(data["id"])
    if not req:
        return jsonify(error="Request não existe"), 404

    if session.get("user_id") is not None and int(session.get("user_id")) != int(req.receiver_id):
        return jsonify(error="Sem permissão para recusar este pedido."), 403

    if data.get("user_id") is not None and int(data.get("user_id")) != int(req.receiver_id):
        return jsonify(error="Sem permissão para recusar este pedido."), 403

    db.session.delete(req)
    db.session.commit()

    return jsonify(ok=True)
    
@app.route("/user/heartbeat", methods=["POST"])
def heartbeat():

    data = request.get_json(force=True)

    user = User.query.get(data["user_id"])

    if user:
        user.last_seen = datetime.utcnow()
        db.session.commit()

    return jsonify(ok=True)


@app.route("/follow/cancel", methods=["POST"])
def cancel_follow_request():
    data = request.get_json(silent=True) or {}

    from_user = data.get("from_user_id", data.get("from"))
    to_user = data.get("to_user_id", data.get("to"))

    if from_user is None or to_user is None:
        return jsonify(
            status="error",
            error="Falta identificar os utilizadores do pedido."
        ), 400

    try:
        from_user = int(from_user)
        to_user = int(to_user)
    except (TypeError, ValueError):
        return jsonify(
            status="error",
            error="IDs de utilizador inválidos."
        ), 400

    pedido = FollowRequest.query.filter_by(
        sender_id=from_user,
        receiver_id=to_user,
        status="pending"
    ).first()

    if not pedido:
        return jsonify(
            status="error",
            error="Não existe um pedido pendente para cancelar."
        ), 404

    try:
        db.session.delete(pedido)
        db.session.commit()

        return jsonify(
            status="ok",
            message="Pedido cancelado com sucesso."
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao cancelar pedido")
        return jsonify(
            status="error",
            error="Não foi possível cancelar o pedido."
        ), 500

@app.route("/follow/pending/count/<int:user_id>")
def pending_follow_count(user_id):

    count = FollowRequest.query.filter_by(
        to_user=user_id,
        status="pending"
    ).count()

    return jsonify(count=count)

@app.route("/follow/pending/<int:user_id>", methods=["GET"])
def pending_follow_list(user_id):
    try:
        # Confirmar que o utilizador destinatário existe.
        destinatario = db.session.get(User, user_id)

        if destinatario is None:
            return jsonify(error="Utilizador não encontrado"), 404

        # Obter apenas pedidos recebidos que ainda estão pendentes.
        pedidos = (
            FollowRequest.query
            .filter_by(
                receiver_id=user_id,
                status="pending"
            )
            .order_by(FollowRequest.created_at.desc())
            .all()
        )

        resultado = []

        for pedido in pedidos:
            remetente = db.session.get(User, pedido.sender_id)

            if remetente is None:
                continue

            # Não apresentar pedidos de contas bloqueadas.
            if existe_bloqueio(user_id, remetente.id):
                continue

            resultado.append({
                "id": pedido.id,
                "from_user": remetente.id,
                "sender_id": remetente.id,
                "receiver_id": pedido.receiver_id,
                "username": remetente.username,
                "nome": getattr(remetente, "nome", None),
                "avatar": getattr(remetente, "avatar", None),
                "created_at": (
                    pedido.created_at.strftime("%d/%m/%Y %H:%M")
                    if pedido.created_at else None
                ),
                "status": pedido.status
            })

        return jsonify(resultado), 200

    except Exception:
        app.logger.exception(
            "Erro ao carregar pedidos de seguimento do utilizador %s",
            user_id
        )
        return jsonify(error="Não foi possível carregar os pedidos"), 500


@app.route("/notifications/unread/<int:user_id>")
def unread_notifications(user_id):

    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    if user.id != user_id:
        return jsonify(error="Sem permissão."), 403
    total = Notification.query.filter(
        Notification.user_id == user_id,
        Notification.lida.is_(False),
        Notification.tipo != "message"
    ).count()

    return jsonify(total=total)

@app.route("/notifications/read-all", methods=["POST"])
def read_all_notifications():

    data = request.get_json(silent=True) or {}
    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    try:
        user_id = int(data.get("user_id", user.id))
    except (TypeError, ValueError):
        return jsonify(error="Utilizador inválido."), 400
    if user.id != user_id:
        return jsonify(error="Sem permissão."), 403
    Notification.query.filter(
        Notification.user_id == user_id,
        Notification.lida.is_(False),
        Notification.tipo != "message"
    ).update({"lida": True}, synchronize_session=False)
    db.session.commit()
    return jsonify(ok=True)

@app.route("/debug-admin")
def debug_admin():

    admin_id = session.get("admin_ticket_id")
    return {
        "session": dict(session),
        "user_id": admin_id,
        "is_admin": is_admin(admin_id)
    }

@app.route("/ping")
def ping():
    return "OK"
    
# ==========================================
# PAINEL DO UTILIZADOR - VISTA DO TICKET
# ==========================================
@app.route("/ticket/<int:ticket_id>")
def view_ticket(ticket_id):

    ticket = Ticket.query.get_or_404(ticket_id)
    try:
        viewer_id = int(session.get("user_id") or 0)
    except (TypeError, ValueError):
        viewer_id = 0
    if not viewer_id or viewer_id != int(ticket.user_id):
        return "Não tens autorização para consultar este ticket.", 403

    user = User.query.get(ticket.user_id)
    admin = User.query.get(ticket.admin_id) if ticket.admin_id else None

    messages = TicketMessage.query.filter_by(
        ticket_id=ticket.id
    ).order_by(TicketMessage.id.asc()).all()

    html_messages = ""

    for m in messages:

        if m.sender == "admin":
            nome = admin.username if admin else "Administrador"
            cor = "#2563eb"
            borda = "#60a5fa"
        else:
            nome = user.username if user else "Utilizador"
            cor = "#1e293b"
            borda = "#22c55e"

        html_messages += f"""

        <div style="
            margin-bottom:15px;
            padding:12px;
            background:{cor};
            border-left:5px solid {borda};
            border-radius:10px;
        ">

            <b>{nome}</b>

            <div style="margin-top:8px;white-space:pre-wrap;">
                {m.message}
            </div>

        </div>

        """

    is_closed = ticket.status == "closed"
    close_pending = getattr(ticket, "close_pending", False)

    html = f"""

<!DOCTYPE html>

<html>

<head>

<meta charset="UTF-8">

<title>Ticket #{ticket.id}</title>

</head>

<body style="margin:0;background:#0f172a;color:white;font-family:Arial;">

<div style="display:flex;height:100vh;">

<div style="
width:320px;
background:#111827;
padding:20px;
overflow:auto;
border-right:1px solid #1f2937;
">

<h2>🎫 Ticket #{ticket.id}</h2>

<hr>

<h3>Informações</h3>

<p><b>Status</b><br>{"🔴 FECHADO" if is_closed else "🟢 ABERTO"}</p>

<p><b>Prioridade</b><br>{ticket.priority.upper()}</p>

<p><b>Admin Responsável</b><br>{admin.username if admin else "Ainda não atribuído"}</p>

<hr>

<a href="/posts"
style="
display:block;
padding:12px;
background:#334155;
color:white;
text-align:center;
border-radius:8px;
text-decoration:none;
margin-bottom:10px;
">
⬅ Voltar ao Início
</a>

"""

    # ===========================
    # BOTÕES DO TICKET (PAINEL ESQUERDO)
    # ===========================

    if not is_closed:

        if close_pending:

            html += f"""

<form method="POST" action="/ticket/{ticket.id}/confirm-close">

<button
style="
width:100%;
padding:12px;
margin-top:10px;
background:#22c55e;
border:none;
border-radius:8px;
color:black;
font-weight:bold;
cursor:pointer;
">

✔ Confirmar Fecho

</button>

</form>

"""

        else:

            html += f"""

<form method="POST" action="/ticket/{ticket.id}/request-close/user">

<button
style="
width:100%;
padding:12px;
margin-top:10px;
background:#ef4444;
border:none;
border-radius:8px;
color:white;
cursor:pointer;
">

🔒 Pedir Fecho

</button>

</form>

"""

    # FECHA O PAINEL ESQUERDO
    html += """
</div>

<div
style="
flex:1;
display:flex;
flex-direction:column;
background:#0f172a;
">

<div
style="
padding:18px;
background:#111827;
border-bottom:1px solid #1f2937;
font-size:22px;
font-weight:bold;
">

💬 Conversa do Ticket

</div>

<div
id="chat"
style="
flex:1;
overflow:auto;
padding:20px;
">

"""

    html += html_messages

    html += """

</div>

"""
    # ===========================
    # FORMULÁRIO DE RESPOSTA OU AVALIAÇÃO
    # ===========================
    if not is_closed:

        html += f"""

<div style="
padding:20px;
background:#111827;
border-top:1px solid #1f2937;
">

<form id="form-resposta">

<input type="hidden" id="sender" value="user">

<textarea
id="message-text"
required
placeholder="Escreva uma resposta..."
style="
width:100%;
height:110px;
padding:12px;
border-radius:10px;
resize:none;
box-sizing:border-box;
background:#1e293b;
color:white;
border:1px solid #334155;
">
</textarea>

<button
type="submit"
style="
margin-top:10px;
width:100%;
padding:14px;
background:#2563eb;
border:none;
border-radius:10px;
color:white;
cursor:pointer;
font-weight:bold;
">
📨 Responder
</button>

</form>

</div>

"""

    else:

        html += f"""

<div style="
padding:20px;
background:#111827;
border-top:1px solid #1f2937;
">

<div style="
padding:15px;
background:#7f1d1d;
border-radius:10px;
text-align:center;
font-weight:bold;
margin-bottom:15px;
">
🔒 Este ticket encontra-se fechado.
</div>

<div style="
background:#1e293b;
padding:20px;
border-radius:10px;
text-align:center;
border:1px solid #334155;
">
<h3 style="margin-top:0;">⭐ Avaliação do Atendimento</h3>
<p style="color:#94a3b8;">Como classifica o suporte recebido neste ticket?</p>
<form method="POST" action="/ticket/{ticket.id}/rate">
    <select name="rating" style="padding:10px; border-radius:5px; background:#0f172a; color:white; border:1px solid #334155; width:200px; font-size:14px;">
        <option value="5">⭐⭐⭐⭐⭐ Excelente</option>
        <option value="4">⭐⭐⭐⭐ Bom</option>
        <option value="3">⭐⭐⭐ Regular</option>
        <option value="2">⭐⭐ Mau</option>
        <option value="1">⭐ Terrível</option>
    </select>
    <br><br>
    <button style="padding:12px 24px; background:#22c55e; color:black; border:none; border-radius:5px; cursor:pointer; font-weight:bold;">
        Submeter Avaliação
    </button>
</form>
</div>

</div>

"""

    html += f"""

</div>

</div>

<script>

function atualizarChat(){{

fetch("/ticket/{ticket.id}/messages")

.then(r=>r.text())

.then(html=>{{

const chatDiv = document.getElementById("chat");
const totalScroll = chatDiv.scrollHeight - chatDiv.clientHeight;
const estaNoFundo = (chatDiv.scrollTop >= totalScroll - 50);

chatDiv.innerHTML=html;

if(estaNoFundo || chatDiv.scrollTop === 0){{
    chatDiv.scrollTop = chatDiv.scrollHeight;
}}

}});

}}

// INTERCEPTAR SUBMISSÃO VIA AJAX
const form = document.getElementById("form-resposta");
if(form){{
    form.addEventListener("submit", function(e){{
        e.preventDefault();
        
        const msgInput = document.getElementById("message-text");
        const msgValor = msgInput.value;
        const senderValor = document.getElementById("sender").value;
        
        if(!msgValor.trim()) return;

        fetch("/ticket/{ticket.id}/reply", {{
            method: "POST",
            headers: {{ "Content-Type": "application/json" }},
            body: JSON.stringify({{ message: msgValor, sender: senderValor }})
        }})
        .then(r => r.json())
        .then(data => {{
            if(data.status === "ok"){{
                msgInput.value = "";
                atualizarChat();
            }}
        }});
    }});
}}

setInterval(atualizarChat,3000);

window.onload=function(){{
document.getElementById("chat").scrollTop = document.getElementById("chat").scrollHeight;
}};

</script>

</body>

</html>

"""

    return html
    
# ==========================================
# RETORNO DENTRO DO CHAT AUTOMÁTICO (USER)
# ==========================================
@app.route("/ticket/<int:ticket_id>/messages")
def ticket_messages(ticket_id):

    ticket = Ticket.query.get_or_404(ticket_id)

    user = User.query.get(ticket.user_id)
    admin = User.query.get(ticket.admin_id) if ticket.admin_id else None

    messages = TicketMessage.query.filter_by(
        ticket_id=ticket.id
    ).order_by(TicketMessage.id.asc()).all()

    html = ""

    for m in messages:

        if m.sender == "admin":
            nome = admin.username if admin else "Administrador"
            cor = "#2563eb"
            borda = "#60a5fa"
        else:
            nome = user.username if user else "Utilizador"
            cor = "#1e293b"
            borda = "#22c55e"

        html += f"""
<div style="
margin-bottom:15px;
padding:12px;
background:{cor};
border-left:5px solid {borda};
border-radius:10px;
">
<b>{nome}</b>
<div style="margin-top:8px;white-space:pre-wrap;">
{m.message}
</div>
</div>
"""

    return html

# ==========================================
# PROCESSAR ENVIO DE MENSAGENS (USER/ADMIN)
# ==========================================
@app.route("/ticket/<int:ticket_id>/reply", methods=["POST"])
def ticket_reply(ticket_id):
    ticket = Ticket.query.get_or_404(ticket_id)
    
    # Se o formulário vier via AJAX (JSON) ou formulário normal
    if request.is_json:
        data = request.get_json()
        message_text = data.get("message")
        sender = data.get("sender", "user")
    else:
        message_text = request.form.get("message")
        sender = request.form.get("sender", "user")

    if not message_text or not message_text.strip():
        return jsonify(status="error", message="Mensagem vazia"), 400

    sender = str(sender or "user").strip().lower()
    if sender not in ("user", "admin"):
        return jsonify(status="error", error="Remetente inválido."), 400

    actor = _aeron_current_user()
    if sender == "admin":
        if not _aeron_is_admin(actor):
            return jsonify(status="error", error="Apenas administradores podem responder como admin."), 403
        if not ticket.admin_id:
            ticket.admin_id = actor.id

    # Criar e guardar a nova mensagem.
    nova_msg = TicketMessage(
        ticket_id=ticket.id,
        sender=sender,
        message=message_text.strip()
    )
    db.session.add(nova_msg)
    try:
        db.session.commit()
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao guardar resposta do ticket %s", ticket_id)
        return jsonify(status="error", error="Não foi possível guardar a mensagem."), 500

    # Uma resposta administrativa concluída = uma única ação no histórico.
    if sender == "admin" and actor:
        registar_acao_admin(
            admin_id=actor.id,
            action="ticket_reply",
            target_type="ticket",
            target_id=ticket.id,
            description=f"Resposta administrativa enviada no ticket #{ticket.id}"
        )

    return jsonify(status="ok")

# ==========================================
# PROCESSAR PEDIDO DE FECHO (USER)
# ==========================================
@app.route("/ticket/<int:ticket_id>/request-close/user", methods=["POST"])
def ticket_request_close_user(ticket_id):
    ticket = Ticket.query.get_or_404(ticket_id)
    try:
        viewer_id = int(session.get("user_id") or 0)
    except (TypeError, ValueError):
        viewer_id = 0
    if not viewer_id or viewer_id != int(ticket.user_id):
        return "Não tens autorização para pedir o fecho deste ticket.", 403
    if str(ticket.status or "").lower() in ("closed", "fechado", "fechada", "resolved", "resolvido", "resolvida"):
        return "Este ticket já está fechado.", 409
    ticket.close_pending = True
    ticket.close_requested_by = "user"
    db.session.commit()
    return redirect(f"/ticket/{ticket.id}")

# ==========================================
# PROCESSAR CONFIRMAÇÃO DE FECHO
# ==========================================
@app.route("/ticket/<int:ticket_id>/confirm-close", methods=["POST"])
def ticket_confirm_close(ticket_id):
    ticket = Ticket.query.get_or_404(ticket_id)
    try:
        viewer_id = int(session.get("user_id") or 0)
    except (TypeError, ValueError):
        viewer_id = 0
    if not viewer_id or viewer_id != int(ticket.user_id):
        return "Apenas o utilizador que criou o ticket pode confirmar o fecho.", 403
    if not bool(getattr(ticket, "close_pending", False)) or str(getattr(ticket, "close_requested_by", "") or "").lower() != "user":
        return "Não existe um pedido de fecho pendente do utilizador.", 409
    ticket.status = "closed"
    ticket.close_pending = False
    db.session.commit()
    return redirect(f"/ticket/{ticket.id}")

# ==========================================
# PROCESSAR AVALIAÇÃO DO TICKET
# ==========================================
# Implementação antiga mantida como referência interna; a rota pública única
# está definida acima para evitar conflito de registo.
def _ticket_rate_legacy_form(ticket_id):
    ticket = Ticket.query.get_or_404(ticket_id)
    rating = request.form.get("rating", type=int)
    if rating:
        ticket.rating = rating
        db.session.commit()
    return redirect(f"/ticket/{ticket.id}")

@app.route("/api/settings/user-info", methods=["POST"])
def settings_user_info():

    data = request.get_json(force=True)

    user_id = data.get("user_id")

    user = User.query.get(user_id)

    if not user:
        return jsonify(status="error")

    return jsonify(
        status="ok",

        username=user.username,
        nome=user.nome,

        email=user.email,
        email_status=user.email_status,

        email_recuperacao=user.email_recuperacao,
        recovery_email_status=user.recovery_email_status,

        provider=user.provider,
        avatar=user.avatar,
        banner=user.banner,

        created_at=user.created_at.strftime("%d/%m/%Y %H:%M")
        if user.created_at else None,

        password_changed=user.password_changed.strftime("%d/%m/%Y %H:%M")
        if user.password_changed else None
    )
    
@app.route("/api/settings/privacy", methods=["POST"])
def settings_privacy():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(status="error")

    return jsonify(
        status="ok",
        perfil_privado=user.perfil_privado,
        mostrar_nome=user.mostrar_nome,
        mostrar_publicamente=user.mostrar_publicamente
    )


@app.route("/api/settings/update-privacy", methods=["POST"])
def update_privacy():
    data = request.get_json(silent=True) or {}

    user_id = data.get("user_id")
    user = db.session.get(User, user_id) if user_id else None

    if not user:
        return jsonify(status="error", error="Utilizador não encontrado"), 404

    privado = data.get("perfil_privado", False)
    mostrar_nome = data.get("mostrar_nome", True)
    mostrar_publicamente = data.get("mostrar_publicamente", True)

    if not all(isinstance(v, bool) for v in (
        privado, mostrar_nome, mostrar_publicamente
    )):
        return jsonify(status="error", error="Definições inválidas"), 400

    try:
        user.perfil_privado = privado
        user.mostrar_nome = mostrar_nome

        # Os dois campos passam a representar a mesma privacidade.
        user.mostrar_jpublicamente = not privado
        user.mostrar_publicamente = not privado

        db.session.commit()

        return jsonify(
            status="ok",
            perfil_privado=privado,
            mostrar_jpublicamente=not privado,
            mostrar_publicamente=not privado,
            mostrar_nome=mostrar_nome
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao guardar definições de privacidade")
        return jsonify(
            status="error",
            error="Não foi possível guardar as definições."
        ), 500


@app.route("/api/settings/change-password", methods=["POST"])
def settings_change_password():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(status="error", msg="Utilizador não encontrado")

    current_password = data.get("current_password", "")

    new_password = data.get("new_password", "")

    confirm_password = data.get("confirm_password", "")

    if hash_password(current_password) != user.password:
        return jsonify(
            status="error",
            msg="Password atual incorreta"
        )

    if new_password != confirm_password:
        return jsonify(
            status="error",
            msg="As passwords não coincidem"
        )

    if hash_password(new_password) == user.password:
        return jsonify(
            status="error",
            msg="A nova password não pode ser igual à atual"
        )

    historico = PasswordHistory.query.filter_by(
        user_id=user.id
    ).all()

    novo_hash = hash_password(new_password)

    for antiga in historico:

        if antiga.password_hash == novo_hash:

            return jsonify(
                status="error",
                msg="Esta password já foi utilizada anteriormente"
            )

    PasswordHistory.query.filter_by(user_id=user.id).delete()

    db.session.add(

        PasswordHistory(

            user_id=user.id,

            password_hash=user.password
        )

    )

    user.password = novo_hash

    user.password_changed = datetime.utcnow()

    db.session.commit()

    return jsonify(status="ok")

@app.route("/api/settings/logout-session", methods=["POST"])
def logout_session():

    data = request.get_json(force=True)

    session_id = data.get("session_id")

    s = UserSession.query.get(session_id)

    if not s:
        return jsonify(status="error")

    s.active = False

    db.session.commit()

    return jsonify(status="ok")

@app.route("/api/settings/logout-all", methods=["POST"])
def logout_all():

    data = request.get_json(force=True)

    user_id = data.get("user_id")

    UserSession.query.filter_by(
        user_id=user_id,
        active=True
    ).update(
        {
            "active": False
        }
    )

    db.session.commit()

    return jsonify(status="ok")

@app.route("/api/settings/sessions", methods=["POST"])
def settings_sessions():

    data = request.get_json(force=True)

    user_id = data.get("user_id")

    sessoes = UserSession.query.filter_by(
        user_id=user_id
    ).order_by(
        UserSession.created_at.desc()
    ).all()

    lista = []

    for s in sessoes:

        lista.append({

            "id": s.id,

            "platform": s.platform,

            "ip": s.ip_address,

            "location": s.location,

            "active": s.active,

            "remember_me": s.remember_me,

            "created_at":
                s.created_at.strftime("%d/%m/%Y %H:%M")
                if s.created_at else "-"

        })

    return jsonify(
        status="ok",
        sessions=lista
    )

@app.route("/api/settings/account-activity", methods=["POST"])
def account_activity():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    atividades = (
        AccountActivity.query
        .filter_by(user_id=user.id)
        .order_by(AccountActivity.created_at.desc())
        .all()
    )

    lista = []

    for a in atividades:

        lista.append({

            "titulo": a.description,

            "tipo": a.activity_type,

            "origem": a.origem,

            "admin_id": a.admin_id,

            "antigo": a.old_value,

            "novo": a.new_value,

            "data": a.created_at.strftime("%d/%m/%Y %H:%M")

        })

    return jsonify(

        status="ok",

        created_at=user.created_at.strftime("%d/%m/%Y %H:%M")
        if user.created_at else "-",

        last_login=user.last_login.strftime("%d/%m/%Y %H:%M")
        if user.last_login else "-",

        password_changed=user.password_changed.strftime("%d/%m/%Y %H:%M")
        if user.password_changed else "-",

        last_profile_update=user.last_profile_update.strftime("%d/%m/%Y %H:%M")
        if user.last_profile_update else "-",

        recovery_email=user.email_recuperacao or "-",

        recovery_status=user.recovery_email_status or "pending",

        atividades=lista

    )

# ================= ALTERAR EMAIL PRINCIPAL =================
@app.route("/api/settings/change-email", methods=["POST"])
def change_email():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    novo_email = (data.get("new_email") or "").strip().lower()

    if not novo_email:
        return jsonify(
            status="error",
            msg="Introduza um email."
        )

    if novo_email == user.email:
        return jsonify(
            status="error",
            msg="Esse já é o seu email principal."
        )

    existe = User.query.filter_by(
        email=novo_email
    ).first()

    if existe:
        return jsonify(
            status="error",
            msg="Esse email já está registado."
        )

    # Guarda temporariamente o novo email
    user.pending_email = novo_email

    # Ainda não está verificado
    user.email_status = "pending"

    # Token para confirmação
    user.email_token = secrets.token_urlsafe(32)

    db.session.commit()

    return jsonify(
        status="ok",
        token=user.email_token,
        email=novo_email
    )

# ================= ALTERAR EMAIL DE RECUPERAÇÃO =================
@app.route("/api/settings/change-recovery-email", methods=["POST"])
def change_recovery_email():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    novo_email = (data.get("new_email") or "").strip().lower()

    if not novo_email:
        return jsonify(
            status="error",
            msg="Introduza um email."
        )

    if novo_email == (user.email_recuperacao or ""):
        return jsonify(
            status="error",
            msg="Esse já é o email de recuperação."
        )

    existe = User.query.filter_by(
        email_recuperacao=novo_email
    ).first()

    if existe:
        return jsonify(
            status="error",
            msg="Esse email já está a ser utilizado."
        )

    # Guarda temporariamente
    user.pending_recovery_email = novo_email

    user.recovery_email_status = "pending"

    user.recovery_token = secrets.token_urlsafe(32)

    db.session.commit()

    return jsonify(
        status="ok",
        token=user.recovery_token,
        email=novo_email
    )
    
# ================= PERGUNTAS DE RECUPERAÇÃO (DEFINIÇÕES) =================
@app.route("/api/settings/recovery-questions", methods=["POST"])
def settings_recovery_questions():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    try:
        perguntas = json.loads(
            user.perguntas_recuperacao or "[]"
        )
    except:
        perguntas = []

    return jsonify(
        status="ok",
        questions=perguntas
    )
@app.route("/api/settings/add-recovery-question", methods=["POST"])
def add_recovery_question():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    pergunta = (data.get("question") or "").strip()
    resposta = (data.get("answer") or "").strip()

    if not pergunta or not resposta:
        return jsonify(
            status="error",
            msg="Preencha todos os campos"
        )

    try:
        perguntas = json.loads(
            user.perguntas_recuperacao or "[]"
        )
    except:
        perguntas = []

    perguntas.append({
        "pergunta": pergunta,
        "resposta": resposta
    })

    user.perguntas_recuperacao = json.dumps(
        perguntas,
        ensure_ascii=False
    )

    db.session.commit()

    adicionar_atividade(
        user.id,
        "recovery_questions",
        "Pergunta de recuperação adicionada",
        "",
        pergunta,
        "user"
    )

    return jsonify(status="ok")
    
@app.route("/api/settings/delete-recovery-question", methods=["POST"])
def delete_recovery_question():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(status="error")

    indice = data.get("index")

    try:
        perguntas = json.loads(
            user.perguntas_recuperacao or "[]"
        )
    except:
        perguntas = []

    if indice is None or indice >= len(perguntas):
        return jsonify(
            status="error",
            msg="Pergunta inválida"
        )

    removida = perguntas.pop(indice)

    user.perguntas_recuperacao = json.dumps(
        perguntas,
        ensure_ascii=False
    )

    db.session.commit()

    adicionar_atividade(
        user.id,
        "recovery_questions",
        "Pergunta de recuperação removida",
        removida["pergunta"],
        "",
        "user"
    )

    return jsonify(status="ok")

# ================= ALTERAR PERGUNTAS DE RECUPERAÇÃO =================
@app.route("/api/settings/change-recovery-questions", methods=["POST"])
def update_recovery_questions():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    password = data.get("password", "")

    if not verificar_password(password, user.password):
        return jsonify(
            status="error",
            msg="Password incorreta"
        )

    perguntas = data.get("questions", [])

    if not isinstance(perguntas, list):
        return jsonify(
            status="error",
            msg="Formato inválido"
        )

    if len(perguntas) > 5:
        return jsonify(
            status="error",
            msg="Máximo de 5 perguntas."
        )

    lista = []

    for item in perguntas:

        pergunta = (item.get("pergunta") or "").strip()
        resposta = (item.get("resposta") or "").strip()

        if not pergunta or not resposta:
            continue

        lista.append({
            "pergunta": pergunta,
            "resposta": resposta
        })

    user.perguntas_recuperacao = json.dumps(
        lista,
        ensure_ascii=False
    )

    db.session.commit()

    adicionar_atividade(
        user.id,
        "recovery_questions",
        "Perguntas de recuperação alteradas",
        "",
        "",
        "user"
    )

    return jsonify(
        status="ok",
        msg="Perguntas atualizadas com sucesso."
    )

@app.route("/api/settings/send-email-change-code", methods=["POST"])
def send_email_change_code():

    import secrets

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    password = data.get("password", "")

    novo_email = (
        data.get("new_email") or ""
    ).strip().lower()

    if not password or not novo_email:
        return jsonify(
            status="error",
            msg="Preencha todos os campos"
        )

    if not verificar_password(password, user.password):
        return jsonify(
            status="error",
            msg="Password incorreta"
        )

    if novo_email == user.email:
        return jsonify(
            status="error",
            msg="Esse já é o email atual."
        )

    existe = User.query.filter_by(
        email=novo_email
    ).first()

    if existe:
        return jsonify(
            status="error",
            msg="Esse email já está registado."
        )

    token = secrets.token_hex(32)

    user.pending_email = novo_email

    user.email_change_token = token

    user.email_status = "pending"

    db.session.commit()

    return jsonify(

        status="ok",

        token=token,

        username=user.username,

        current_email=user.email,

        new_email=novo_email

    )

@app.route("/verify-email-change/<token>")
def verify_email_change(token):

    try:

        if not token or token == "None":
            return render_template("email_invalid.html")


        user = User.query.filter_by(
            pending_email_token=token
        ).first()


        if not user:
            return render_template("email_invalid.html")


        if not user.pending_email:
            return render_template("email_invalid.html")


        email_antigo = user.email


        user.email = user.pending_email

        user.pending_email = None

        user.pending_email_token = None

        user.pending_email_status = "verified"

        user.email_changed = datetime.utcnow()


        db.session.commit()


        adicionar_atividade(
            user.id,
            "email",
            "Email principal alterado",
            email_antigo,
            user.email,
            "user"
        )


        return render_template(
            "email_change_verified.html"
        )


    except Exception as e:

        print("ERRO VERIFY EMAIL:", e)

        return render_template(
            "email_invalid.html"
        )
        
@app.route("/cancel-email-change/<token>")
def cancel_email_change(token):

    if not token or token == "None":
        return render_template("email_invalid.html")

    user = User.query.filter_by(
        pending_email_token=token
    ).first()

    if not user:
        return render_template("email_invalid.html")

    if not user.pending_email:
        return render_template("email_invalid.html")

    user.pending_email = None

    user.pending_email_token = None

    user.pending_email_status = "rejected"

    db.session.commit()

    return render_template("email_change_cancelled.html")

@app.route("/api/settings/send-recovery-email-change", methods=["POST"])
def send_recovery_email_change():

    import secrets

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    novo_email = (
        data.get("new_email") or ""
    ).strip().lower()

    if not novo_email:
        return jsonify(
            status="error",
            msg="Preencha todos os campos"
        )

    if novo_email == (user.email_recuperacao or "").lower():
        return jsonify(
            status="error",
            msg="Esse já é o email de recuperação."
        )

    existe = User.query.filter_by(
        email_recuperacao=novo_email
    ).first()

    if existe:
        return jsonify(
            status="error",
            msg="Esse email já está a ser utilizado."
        )

    token = secrets.token_hex(32)

    user.pending_recovery_email = novo_email
    user.pending_recovery_token = token
    user.recovery_email_status = "pending"

    db.session.commit()

    return jsonify(
        status="ok",
        token=token,
        username=user.username,
        current_email=user.email_recuperacao,
        new_email=novo_email
    )
    
@app.route("/verify-recovery-email-change/<token>")
def verify_recovery_email_change(token):

    try:

        if not token or token == "None":
            return render_template("email_invalid.html")

        user = User.query.filter_by(
            pending_recovery_token=token
        ).first()

        if not user:
            return render_template("email_invalid.html")

        if not user.pending_recovery_email:
            return render_template("email_invalid.html")

        antigo = user.email_recuperacao or ""
        novo = user.pending_recovery_email

        # ==============================
        # ALTERAR O EMAIL
        # ==============================

        user.email_recuperacao = novo
        
        user.pending_recovery_email = None
        
        user.pending_recovery_token = None
        
        # Ainda falta verificar o novo email
        user.recovery_email_status = "pending"
        
        # O Tkinter deve enviar o email de verificação
        user.needs_verification_email = True
        
        db.session.commit()

        # ==============================
        # HISTÓRICO (opcional)
        # ==============================

        # adicionar_atividade(
        #     user.id,
        #     "recovery_email",
        #     "Email de recuperação alterado",
        #     antigo,
        #     user.email_recuperacao,
        #     "user"
        # )

        return render_template(
            "recovery_email_change_verified.html"
        )

    except Exception as e:

        print("==============================")
        print("ERRO VERIFY RECOVERY EMAIL")
        print(e)
        print("==============================")

        return f"""
        <h2>Erro ao confirmar email</h2>
        <pre>{e}</pre>
        """, 500
        
@app.route("/cancel-recovery-email-change/<token>")
def cancel_recovery_email_change(token):

    if not token or token == "None":
        return render_template("email_invalid.html")

    user = User.query.filter_by(
        pending_recovery_token=token
    ).first()

    if not user:
        return render_template("email_invalid.html")

    if not user.pending_recovery_email:
        return render_template("email_invalid.html")

    user.pending_recovery_email = None

    user.pending_recovery_token = None

    user.recovery_email_status = "rejected"

    db.session.commit()

    return render_template("recovery_change_email_cancelled.html")

@app.route("/api/settings/check-email-status", methods=["POST"])
def check_email_status():

    data = request.get_json(force=True)

    user = User.query.get(
        data.get("user_id")
    )

    if not user:
        return jsonify(
            status="error",
            msg="Utilizador não encontrado"
        )

    return jsonify(

        status="ok",

        email=user.email,

        pending_email=user.pending_email,

        email_status=user.email_status,

        email_changed=user.email_changed.strftime("%d/%m/%Y %H:%M")
        if user.email_changed else None

    )
    
@app.route("/api/settings/clear-recovery-verification", methods=["POST"])
def clear_recovery_verification():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(status="error")

    user.needs_verification_email = False
    db.session.commit()

    return jsonify(status="ok")

@app.route("/api/settings/recovery-email-sent", methods=["POST"])
def recovery_email_sent():

    data = request.get_json(force=True)

    user = User.query.get(data.get("user_id"))

    if not user:
        return jsonify(status="error")

    user.needs_verification_email = False

    db.session.commit()

    return jsonify(status="ok")

@app.route("/security-app/<token>")
def security_app(token):

    sessao = UserSession.query.filter_by(
        session_token=token,
        active=True
    ).first()

    if not sessao:
        return redirect("/security-login")

    session["security_user"] = sessao.user_id
    session["admin_ticket_id"] = sessao.user_id
    session["user_id"] = sessao.user_id

    return redirect("/security-sessions")


@app.route("/admin/admin/<int:admin_id>/stats", methods=["GET"])
def estatisticas_admin(admin_id):

    try:

        # ==========================================
        # ADMIN QUE ESTÁ A CONSULTAR
        # ==========================================

        requester = mobile_user_atual()
        requester_id = requester.id if requester else None

        if not requester_id:
            return jsonify({"erro": "Sessão de administrador não encontrada"}), 401

        if not requester:
            return jsonify({
                "erro": "Utilizador não encontrado"
            }), 404

        if not _aeron_is_admin(requester):
            return jsonify({"erro": "Acesso negado"}), 403

        # ==========================================
        # ADMIN A CONSULTAR
        # ==========================================

        admin = User.query.get(
            admin_id
        )

        if not admin:
            return jsonify({
                "erro": "Administrador não encontrado"
            }), 404

        if admin.role != "admin":
            return jsonify({
                "erro": "O utilizador selecionado não é administrador"
            }), 400

        # ==========================================
        # TODAS AS AÇÕES DO ADMIN
        # ==========================================

        acoes = (
            AdminAction.query
            .filter_by(
                admin_id=admin.id
            )
            .order_by(
                AdminAction.created_at.asc()
            )
            .all()
        )

        # ==========================================
        # FUNÇÃO PARA CONTAR ADMIN ACTIONS
        # ==========================================

        def contar(*tipos):

            tipos = set(tipos)

            return sum(
                1
                for acao in acoes
                if acao.action in tipos
            )

        # ==========================================
        # 🎫 TICKETS
        #
        # Ticket.admin_id guarda diretamente
        # o administrador responsável pelo ticket.
        # ==========================================

        tickets = (
            Ticket.query
            .filter(
                Ticket.admin_id == admin.id
            )
            .count()
        )

        # ==========================================
        # 🚨 DENÚNCIAS
        #
        # Report.resolvido_por guarda diretamente
        # o administrador que resolveu a denúncia.
        # ==========================================

        denuncias = (
            Report.query
            .filter(
                Report.resolvido_por == admin.id
            )
            .count()
        )

        # ==========================================
        # 🚫 BANS
        # ==========================================

        bans = contar(
            "ban"
        )

        # ==========================================
        # ⚠ AVISOS
        # ==========================================

        avisos = contar(
            "warning"
        )

        # ==========================================
        # ⛔ SUSPENSÕES
        # ==========================================

        suspensoes = contar(
            "suspension"
        )

        # ==========================================
        # 📄 POSTS REMOVIDOS
        # ==========================================

        posts = contar(
            "post_removed"
        )

        # ==========================================
        # 💬 COMENTÁRIOS REMOVIDOS
        # ==========================================

        comentarios = contar(
            "comment_removed"
        )

        # ==========================================
        # ⭐ AVALIAÇÕES DOS TICKETS
        # ==========================================

        ratings = (
            db.session.query(
                db.func.avg(Ticket.rating),
                db.func.count(Ticket.rating)
            )
            .filter(
                Ticket.admin_id == admin.id,
                Ticket.rating.isnot(None)
            )
            .first()
        )

        media_estrelas = (
            round(float(ratings[0]), 2)
            if ratings[0] is not None
            else 0
        )

        avaliacoes = (
            ratings[1]
            if ratings[1] is not None
            else 0
        )

        # ==========================================
        # 📊 TOTAL DE AÇÕES
        #
        # Aqui usamos os valores das estatísticas
        # para não contar a mesma ação duas vezes.
        # ==========================================

        total = (
            tickets
            + denuncias
            + bans
            + avisos
            + suspensoes
            + posts
            + comentarios
        )

        # ==========================================
        # 📈 ATIVIDADE DO MÊS
        # ==========================================
        #
        # Como tickets e denúncias podem não estar
        # registados em AdminAction, contamos:
        #
        # 1. AdminAction deste mês
        # 2. Tickets deste mês
        # 3. Denúncias deste mês
        #
        # ==========================================

        agora = datetime.utcnow()

        atividade_admin_action_mes = sum(
            1
            for acao in acoes
            if (
                acao.created_at
                and acao.created_at.year == agora.year
                and acao.created_at.month == agora.month
            )
        )

        atividade_tickets_mes = (
            Ticket.query
            .filter(
                Ticket.admin_id == admin.id,
                Ticket.updated_at.isnot(None),
                db.extract(
                    "year",
                    Ticket.updated_at
                ) == agora.year,
                db.extract(
                    "month",
                    Ticket.updated_at
                ) == agora.month
            )
            .count()
        )

        atividade_denuncias_mes = (
            Report.query
            .filter(
                Report.resolvido_por == admin.id,
                Report.resolvido_em.isnot(None),
                db.extract(
                    "year",
                    Report.resolvido_em
                ) == agora.year,
                db.extract(
                    "month",
                    Report.resolvido_em
                ) == agora.month
            )
            .count()
        )

        atividade_mes = (
            atividade_admin_action_mes
            + atividade_tickets_mes
            + atividade_denuncias_mes
        )

        # ==========================================
        # 📅 ÚLTIMA AÇÃO
        # ==========================================

        ultima_acao = None

        # ------------------------------------------
        # Última AdminAction
        # ------------------------------------------

        ultima_admin_action = None

        if acoes:
            ultima_admin_action = acoes[-1]

        # ------------------------------------------
        # Último ticket
        # ------------------------------------------

        ultimo_ticket = (
            Ticket.query
            .filter(
                Ticket.admin_id == admin.id
            )
            .order_by(
                Ticket.updated_at.desc()
            )
            .first()
        )

        # ------------------------------------------
        # Última denúncia
        # ------------------------------------------

        ultima_denuncia = (
            Report.query
            .filter(
                Report.resolvido_por == admin.id,
                Report.resolvido_em.isnot(None)
            )
            .order_by(
                Report.resolvido_em.desc()
            )
            .first()
        )

        # ==========================================
        # COMPARAR DATAS
        # ==========================================

        candidatos = []

        if ultima_admin_action:
            candidatos.append({
                "tipo": "admin_action",
                "data": ultima_admin_action.created_at,
                "action": ultima_admin_action.action,
                "description": ultima_admin_action.description
            })

        if ultimo_ticket and ultimo_ticket.updated_at:
            candidatos.append({
                "tipo": "ticket",
                "data": ultimo_ticket.updated_at,
                "action": "ticket_resolved",
                "description": "Atendimento de ticket"
            })

        if ultima_denuncia and ultima_denuncia.resolvido_em:
            candidatos.append({
                "tipo": "report",
                "data": ultima_denuncia.resolvido_em,
                "action": "report_resolved",
                "description": "Denúncia resolvida"
            })

        if candidatos:

            ultima = max(
                candidatos,
                key=lambda x: x["data"]
            )

            ultima_acao = {
                "action": ultima["action"],
                "description": ultima["description"],
                "data": (
                    ultima["data"].strftime(
                        "%Y-%m-%d %H:%M:%S"
                    )
                    if ultima["data"]
                    else None
                )
            }

        # ==========================================
        # RESPOSTA
        # ==========================================

        return jsonify({

            "id": admin.id,

            "username": admin.username,

            # Estatísticas
            "tickets": tickets,

            "denuncias": denuncias,

            "bans": bans,

            "avisos": avisos,

            "suspensoes": suspensoes,

            "posts": posts,

            "comentarios": comentarios,

            "total": total,

            # Avaliações
            "avaliacoes": avaliacoes,

            "media_estrelas": media_estrelas,

            # Atividade
            "atividade_mes": atividade_mes,

            # Última ação
            "ultima_acao": ultima_acao

        })

    except Exception as e:

        print(
            f"[ADMIN STATS ERROR] {e}"
        )

        import traceback
        traceback.print_exc()

        return jsonify({
            "erro": "Erro interno",
            "detalhes": str(e)
        }), 500
        
@app.route("/admin-ticket-app/<token>")
def admin_ticket_app(token):

    sessao = UserSession.query.filter_by(
        session_token=token,
        active=True
    ).first()

    if not sessao:
        return redirect("/admin/tickets/login")

    user = User.query.get(sessao.user_id)

    if not user or user.role != "admin":
        return "Sem permissão", 403

    session.clear()

    session["user_id"] = user.id
    session["admin_ticket_id"] = user.id
    session.permanent = True

    return redirect("/admin/tickets")

@app.route("/admin/admin-stats", methods=["GET"])
def admin_admin_stats():

    requester_id = request.args.get(
        "user_id",
        type=int
    )

    if not is_admin(requester_id):
        return jsonify({
            "error": "Sem permissão"
        }), 403

    admins = (
        User.query
        .filter_by(role="admin")
        .order_by(User.id.asc())
        .all()
    )

    resultado = []

    for admin in admins:

        # ==========================================
        # AÇÕES REAIS DO ADMIN
        # ==========================================

        acoes = (
            AdminAction.query
            .filter_by(
                admin_id=admin.id
            )
            .order_by(
                AdminAction.created_at.asc()
            )
            .all()
        )

        dias = {}

        # ==========================================
        # CONTAR AÇÕES POR DIA
        # ==========================================

        for acao in acoes:

            if not acao.created_at:
                continue

            dia = acao.created_at.strftime(
                "%Y-%m-%d"
            )

            dias[dia] = (
                dias.get(dia, 0) + 1
            )

        # ==========================================
        # RESULTADO
        # ==========================================

        resultado.append({

            "id": admin.id,

            "username": admin.username,

            "dados": [
                {
                    "dia": dia,
                    "acoes": dias[dia]
                }
                for dia in sorted(dias.keys())
            ]

        })

    return jsonify(resultado)


@app.route("/messages/inbox/<int:user_id>", methods=["GET"])
def listar_conversas(user_id):

    autenticado = mobile_user_atual()
    if not autenticado:
        return jsonify(error="Inicia sessão."), 401
    if autenticado.id != user_id:
        return jsonify(error="Sem permissão para consultar esta caixa de entrada."), 403

    user = db.session.get(User, user_id)

    if not user:
        return jsonify(error="Utilizador não encontrado"), 404

    mensagens = (
        Message.query
        .filter(
            db.or_(
                Message.from_user_id == user_id,
                Message.to_user_id == user_id
            )
        )
        .order_by(Message.data.desc())
        .all()
    )
    # A mensagem é considerada entregue quando o destinatário consulta a caixa
    # de entrada (a mera gravação no servidor não altera o estado).
    agora_entrega = datetime.utcnow()
    Message.query.filter_by(to_user_id=user_id, delivered_at=None).update(
        {"delivered_at": agora_entrega}, synchronize_session=False
    )
    db.session.commit()

    conversas = {}

    for msg in mensagens:
        outro_id = (
            msg.to_user_id
            if msg.from_user_id == user_id
            else msg.from_user_id
        )

        if outro_id == user_id or outro_id in conversas:
            continue

        outro = db.session.get(User, outro_id)

        if not outro:
            continue

        if existe_bloqueio(user_id, outro_id):
            continue

        menor, maior = sorted((user_id, outro_id))

        conversa = MessageConversation.query.filter_by(
            user1_id=menor,
            user2_id=maior
        ).first()

        # Conversas antigas, anteriores ao sistema de pedidos,
        # continuam disponíveis como conversas aceites.
        if conversa:
            estado = conversa.status
            pedido_por = conversa.requested_by_id
        else:
            estado = "accepted"
            pedido_por = None

        if estado == "blocked":
            continue

        nao_lidas = Message.query.filter_by(
            from_user_id=outro_id,
            to_user_id=user_id,
            lida=False
        ).count()

        ultima = {
            "texto": msg.texto or "",
            "data": (
                msg.data.strftime("%d/%m/%Y %H:%M:%S")
                if msg.data else ""
            ),
            "minha": msg.from_user_id == user_id,
            "lida": bool(msg.lida)
        }

        dados_user = {
            "id": outro.id,
            "username": outro.username,
            "nome": outro.nome,
            "apelido": getattr(outro, "apelido", None),
            "avatar": mobile_url_avatar(outro.avatar),
            "banner": mobile_url_banner(getattr(outro, "banner", None)),
            "google_picture": outro.google_picture
        }

        conversas[outro_id] = {
            # Formato utilizado pela interface
            "user": dados_user,
            "ultima_mensagem": ultima,

            # Estado necessário para separar os pedidos
            "status": estado,
            "requested_by_id": pedido_por,
            "unread_count": nao_lidas,

            # Campos adicionais para compatibilidade
            **dados_user,
            "ultima_mensagem_texto": ultima["texto"],
            "ultima_mensagem_data": ultima["data"]
        }

    resultado = list(conversas.values())

    # Mais recentes primeiro
    resultado.sort(
        key=lambda item: item["ultima_mensagem_data"],
        reverse=True
    )

    return jsonify(resultado), 200

@app.route("/messages/state/<int:user_a>/<int:user_b>", methods=["GET"])
def estado_conversa_mensagens(user_a, user_b):

    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    if user.id not in (user_a, user_b):
        return jsonify(error="Sem permissão."), 403
    if user_a == user_b:
        return jsonify(error="Não podes conversar contigo próprio."), 400

    menor, maior = sorted((user_a, user_b))

    conversa = MessageConversation.query.filter_by(
        user1_id=menor,
        user2_id=maior
    ).first()

    # Compatibilidade com conversas antigas que já têm mensagens.
    if conversa is None:
        mensagens_existentes = Message.query.filter(
            db.or_(
                db.and_(
                    Message.from_user_id == user_a,
                    Message.to_user_id == user_b
                ),
                db.and_(
                    Message.from_user_id == user_b,
                    Message.to_user_id == user_a
                )
            )
        ).first()

        if mensagens_existentes:
            return jsonify({
                "status": "accepted",
                "requested_by_id": None
            }), 200

        return jsonify({
            "status": "none",
            "requested_by_id": None
        }), 200

    return jsonify({
        "status": conversa.status,
        "requested_by_id": conversa.requested_by_id
    }), 200


@app.route(
    "/messages/accept/<int:user_a>/<int:user_b>",
    methods=["POST"]
)
def aceitar_pedido_mensagem(user_a, user_b):

    data = request.get_json(silent=True) or {}

    try:
        user_id = int(data.get("user_id"))
    except (TypeError, ValueError):
        return jsonify(error="ID de utilizador inválido"), 400

    autenticado = mobile_user_atual()
    if not autenticado:
        return jsonify(error="Inicia sessão."), 401
    if user_id not in (user_a, user_b) or autenticado.id != user_id:
        return jsonify(error="Sem permissão."), 403

    if user_a == user_b:
        return jsonify(error="Conversa inválida."), 400

    menor, maior = sorted((user_a, user_b))

    try:
        conversa = MessageConversation.query.filter_by(
            user1_id=menor,
            user2_id=maior
        ).with_for_update().first()

        if conversa is None:
            return jsonify(
                error="O pedido de conversa não existe."
            ), 404

        if conversa.status == "blocked":
            return jsonify(
                error="Esta conversa está bloqueada."
            ), 403

        if conversa.status == "accepted":
            return jsonify(status="accepted"), 200

        # Só o destinatário do pedido pode aceitar.
        if conversa.requested_by_id == user_id:
            return jsonify(
                error="Não podes aceitar o teu próprio pedido."
            ), 403

        if conversa.status != "pending":
            return jsonify(
                error="Estado do pedido inválido."
            ), 409

        conversa.status = "accepted"
        conversa.accepted_at = datetime.utcnow()

        db.session.commit()

        return jsonify(
            status="accepted",
            requested_by_id=conversa.requested_by_id
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao aceitar pedido de mensagem")

        return jsonify(
            error="Não foi possível aceitar o pedido."
        ), 500


# ============================================================
# DENUNCIAR UTILIZADOR NUMA CONVERSA
# ============================================================

@app.route(
    "/messages/report/<int:user_a>/<int:user_b>",
    methods=["POST"]
)
def denunciar_mensagem(user_a, user_b):

    data = request.get_json(silent=True) or {}

    try:
        user_id = int(data.get("user_id"))
    except (TypeError, ValueError):
        return jsonify(error="ID do utilizador inválido."), 400

    if user_a == user_b:
        return jsonify(error="Não podes denunciar-te a ti próprio."), 400

    autenticado = mobile_user_atual()
    if not autenticado:
        return jsonify(error="Inicia sessão."), 401
    if user_id not in (user_a, user_b) or autenticado.id != user_id:
        return jsonify(error="Sem permissão para denunciar esta conversa."), 403

    outro_id = user_b if user_id == user_a else user_a

    reporter = db.session.get(User, user_id)
    denunciado = db.session.get(User, outro_id)

    if not reporter or not denunciado:
        return jsonify(error="Utilizador não encontrado."), 404

    motivo = str(data.get("reason") or "").strip()
    if len(motivo) < 5:
        return jsonify(error="O motivo da denúncia é obrigatório (mínimo 5 caracteres)."), 400
    if len(motivo) > 3000:
        return jsonify(error="O motivo é demasiado longo."), 400
    contexto = str(data.get("context") or "").strip()[:5000]

    try:
        denuncia = MessageReport(
            reporter_id=user_id,
            reported_user_id=outro_id,
            reason=motivo,
            context=contexto or None,
            status="pending"
        )

        db.session.add(denuncia)
        db.session.commit()

        return jsonify(
            status="ok",
            message="Denúncia registada com sucesso.",
            report_id=denuncia.id
        ), 201

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao registar denúncia de mensagem")

        return jsonify(
            error="Não foi possível registar a denúncia."
        ), 500




# ============================================================
# VER DETALHES DE UMA DENÚNCIA DE MENSAGEM
# ============================================================

@app.route("/admin/message-report/<int:report_id>")
def ver_denuncia_mensagem(report_id):

    admin_id = session.get("admin_ticket_id")

    if admin_id is None:
        return redirect("/admin/tickets/login")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    denuncia = db.session.get(MessageReport, report_id)

    if not denuncia:
        return "Denúncia não encontrada.", 404

    denunciante = db.session.get(User, denuncia.reporter_id)
    denunciado = db.session.get(User, denuncia.reported_user_id)

    nome_denunciante = (
        getattr(denunciante, "username", "?")
        if denunciante else "Utilizador eliminado"
    )

    nome_denunciado = (
        getattr(denunciado, "username", "?")
        if denunciado else "Utilizador eliminado"
    )

    apelido = (
        getattr(denunciado, "apelido", "") or ""
        if denunciado else ""
    )

    avatar = (
        getattr(denunciado, "avatar", None)
        if denunciado else None
    )

    avatar_html = (
        f'<img class="avatar" src="{escape(avatar)}" alt="Avatar">'
        if avatar else
        '<div class="avatar">👤</div>'
    )

    estado = denuncia.status or "pending"

    data_denuncia = (
        denuncia.created_at.strftime("%d/%m/%Y às %H:%M")
        if denuncia.created_at else "Data não disponível"
    )

    if estado.lower() in ("resolved", "closed", "resolvido", "resolvida"):
        acao_html = """
        <p class="resolved">Esta denúncia já foi marcada como resolvida.</p>
        """
    else:
        acao_html = f"""
        <form method="POST"
              action="/admin/message-report/{denuncia.id}/resolve"
              onsubmit="return confirm('Confirmas que analisaste esta denúncia e queres marcá-la como resolvida?');">
            <button class="resolve" type="submit">
                Marcar denúncia como resolvida
            </button>
        </form>
        """

    return f"""
    <!DOCTYPE html>
    <html lang="pt">
    <head>
        <meta charset="UTF-8">
        <meta name="viewport" content="width=device-width, initial-scale=1">
        <title>Denúncia #{denuncia.id} | AeronAI</title>

        <style>
            * {{ box-sizing: border-box; }}

            body {{
                margin: 0;
                padding: 20px;
                background: #0f172a;
                color: #f8fafc;
                font-family: Arial, sans-serif;
            }}

            .container {{
                max-width: 700px;
                margin: 30px auto;
            }}

            .card {{
                background: #0b1220;
                border: 1px solid #334155;
                border-radius: 14px;
                padding: 22px;
                overflow-wrap: anywhere;
            }}

            .person {{
                display: flex;
                align-items: center;
                gap: 15px;
                margin: 18px 0;
            }}

            .avatar {{
                width: 70px;
                height: 70px;
                border-radius: 50%;
                object-fit: cover;
                background: #334155;
                display: flex;
                align-items: center;
                justify-content: center;
                flex-shrink: 0;
            }}

            .info {{
                padding: 12px;
                background: #172033;
                border-radius: 9px;
                margin: 12px 0;
                line-height: 1.6;
            }}

            .notice {{
                margin-top: 22px;
                padding: 15px;
                border: 1px solid #ca8a04;
                background: #292313;
                border-radius: 10px;
                line-height: 1.6;
            }}

            .resolve, .back {{
                display: inline-block;
                padding: 12px 16px;
                border: 0;
                border-radius: 8px;
                color: white;
                text-decoration: none;
                cursor: pointer;
                margin-top: 12px;
                font-size: 14px;
            }}

            .resolve {{ background: #16a34a; }}
            .back {{ background: #2563eb; }}

            .resolved {{ color: #86efac; }}

            @media(max-width: 500px) {{
                body {{ padding: 12px; }}
                .card {{ padding: 15px; }}
            }}
        </style>
    </head>

    <body>
        <main class="container">
            <div class="card">
                <h1>🛡️ Analisar denúncia #{denuncia.id}</h1>

                <h2>Utilizador denunciado</h2>
                <div class="person">
                    {avatar_html}
                    <div>
                        <h3>@{escape(nome_denunciado)}</h3>
                        <p>{escape(apelido)}</p>
                    </div>
                </div>

                <div class="info">
                    <p><b>Denunciante:</b> @{escape(nome_denunciante)}</p>
                    <p><b>ID da denúncia:</b> #{denuncia.id}</p>
                    <p><b>Motivo:</b> {escape(denuncia.reason or "")}</p>
                    <p><b>Contexto:</b> {escape(getattr(denuncia, "context", None) or "Não foi fornecido contexto adicional.")}</p>
                    <p><b>Data:</b> {escape(data_denuncia)}</p>
                    <p><b>Estado:</b> {escape(estado)}</p>
                </div>

                <div class="notice">
                    <b>Decisão da administração</b>
                    <p>
                        Analisa as informações desta denúncia e decide
                        manualmente quais as medidas adequadas, caso sejam
                        necessárias, de acordo com as regras do AeronAI.
                        Marcar a denúncia como resolvida não aplica
                        automaticamente qualquer castigo ao utilizador.
                    </p>
                </div>

                {acao_html}

                <br>
                <a class="back" href="/admin/tickets?section=reports">
                    Voltar às denúncias
                </a>
            </div>
        </main>
    </body>
    </html>
    """


# ============================================================
# MARCAR DENÚNCIA DE MENSAGEM COMO RESOLVIDA
# ============================================================

@app.route(
    "/admin/message-report/<int:report_id>/resolve",
    methods=["POST"]
)
def resolver_denuncia_mensagem(report_id):

    admin_id = session.get("admin_ticket_id")

    if admin_id is None:
        return redirect("/admin/tickets/login")

    if not is_admin(admin_id):
        return jsonify(error="Sem permissão"), 403

    denuncia = db.session.get(MessageReport, report_id)

    if not denuncia:
        return "Denúncia não encontrada.", 404

    try:
        ja_resolvida = str(denuncia.status or "").lower() in ("resolved", "closed", "resolvido", "resolvida")
        denuncia.status = "resolved"
        db.session.commit()

        if not ja_resolvida:
            registar_acao_admin(
                admin_id=admin_id,
                action="report_resolved",
                target_type="message_report",
                target_id=denuncia.id,
                description=f"Denúncia de mensagem #{denuncia.id} resolvida"
            )

        return redirect("/admin/tickets?section=reports")

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao resolver denúncia de mensagem")
        return "Não foi possível atualizar a denúncia.", 500



# ============================================================
# BLOQUEAR UTILIZADOR NUMA CONVERSA
# ============================================================

@app.route(
    "/messages/block/<int:user_a>/<int:user_b>",
    methods=["POST"]
)
def bloquear_conversa_mensagens(user_a, user_b):

    data = request.get_json(silent=True) or {}

    try:
        user_id = int(data.get("user_id"))
    except (TypeError, ValueError):
        return jsonify(error="ID do utilizador inválido."), 400

    if user_a == user_b:
        return jsonify(error="Não podes bloquear-te a ti próprio."), 400

    if user_id not in (user_a, user_b):
        return jsonify(error="Sem permissão para bloquear esta conversa."), 403

    if session.get("user_id") is not None and int(session.get("user_id")) != user_id:
        return jsonify(error="Sessão não autorizada para esta ação."), 403

    outro_id = user_b if user_id == user_a else user_a

    if not db.session.get(User, user_id):
        return jsonify(error="O teu utilizador não foi encontrado."), 404

    if not db.session.get(User, outro_id):
        return jsonify(error="O outro utilizador não foi encontrado."), 404

    menor, maior = sorted((user_a, user_b))

    try:
        conversa = MessageConversation.query.filter_by(
            user1_id=menor,
            user2_id=maior
        ).with_for_update().first()

        if conversa is None:
            # Permite bloquear mesmo antes de existir uma conversa.
            conversa = MessageConversation(
                user1_id=menor,
                user2_id=maior,
                requested_by_id=user_id,
                status="blocked"
            )

            db.session.add(conversa)

        else:
            conversa.status = "blocked"

        db.session.commit()

        return jsonify(
            status="ok",
            message="Conversa bloqueada com sucesso."
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao bloquear conversa")

        return jsonify(
            error="Não foi possível bloquear esta conversa."
        ), 500

@app.route(
    "/users/<int:user_id>/block-status/<int:other_user_id>",
    methods=["GET"]
)
def block_status(user_id, other_user_id):
    bloqueado = Block.query.filter_by(
        blocker_id=user_id,
        blocked_id=other_user_id
    ).first() is not None

    return jsonify({"blocked": bloqueado}), 200

# ============================================================
# FRIEND ZONE — PESQUISAR POR USERNAME OU ID
# GET /users/search?q=ana&user_id=12
# ============================================================

@app.route("/users/search", methods=["GET"])
def friend_zone_pesquisar():

    termo = request.args.get("q", "").strip()
    requester_id = request.args.get("user_id", type=int)

    if not requester_id:
        return jsonify(error="ID do utilizador em falta"), 400

    requester_sessao = mobile_user_atual()
    if not requester_sessao:
        return jsonify(error="Inicia sessão para pesquisar utilizadores."), 401
    if int(requester_sessao.id) != requester_id:
        return jsonify(error="Sem permissão para pesquisar em nome deste utilizador."), 403

    if not termo:
        return jsonify(users=[]), 200

    requester = db.session.get(User, requester_id)

    if not requester:
        return jsonify(error="Utilizador não encontrado"), 404

    bloqueados = friend_zone_bloqueados_ids(requester_id)

    query = User.query.filter(User.id != requester_id)

    # Pesquisa pelo ID exato ou pelo username.
    if termo.isdigit():
        query = query.filter(
            db.or_(
                User.id == int(termo),
                User.username.ilike(f"%{termo}%")
            )
        )
    else:
        query = query.filter(
            User.username.ilike(f"%{termo}%")
        )

    utilizadores = query.order_by(User.username.asc()).limit(50).all()

    resultados = [
        friend_zone_user_json(user)
        for user in utilizadores
        if int(user.id) not in bloqueados
    ]

    return jsonify(users=resultados), 200


# ============================================================
# FRIEND ZONE — SUGESTÕES
# GET /users/<user_id>/suggestions
# ============================================================

@app.route("/users/<int:user_id>/suggestions", methods=["GET"])
def friend_zone_sugestoes(user_id):
    utilizador = db.session.get(User, user_id)

    if not utilizador:
        return jsonify(error="Utilizador não encontrado"), 404

    bloqueados = friend_zone_bloqueados_ids(user_id)

    seguidos = {
        row.followed_id
        for row in Follow.query.filter_by(
            follower_id=user_id
        ).all()
    }

    pedidos = FollowRequest.query.filter(
        FollowRequest.status == "pending",
        db.or_(
            FollowRequest.sender_id == user_id,
            FollowRequest.receiver_id == user_id
        )
    ).all()

    # Pedidos enviados por este utilizador.
    pedidos_enviados = {
        p.receiver_id for p in pedidos
        if p.sender_id == user_id
    }

    # Pedidos recebidos: devem ser tratados na área de pedidos.
    pedidos_recebidos = {
        p.sender_id for p in pedidos
        if p.receiver_id == user_id
    }

    excluidos = (
        bloqueados
        | seguidos
        | pedidos_recebidos
        | {user_id}
    )

    candidatos = (
        User.query
        .filter(~User.id.in_(excluidos))
        .order_by(User.id.desc())
        .limit(100)
        .all()
    )

    resultado = []

    for u in candidatos:
        pessoa = friend_zone_user_json(u)

        # Preserva os dados devolvidos pela função existente.
        pessoa["is_private"] = bool(
            getattr(u, "perfil_privado", False)
        ) or not bool(
            u.mostrar_jpublicamente
            if u.mostrar_jpublicamente is not None
            else True
        )

        pessoa["seguindo_este_user"] = u.id in seguidos
        pessoa["pending_request"] = u.id in pedidos_enviados
        pessoa["pedido_enviado"] = u.id in pedidos_enviados

        resultado.append(pessoa)

    return jsonify(users=resultado), 200


# ============================================================
# FRIEND ZONE — LISTAR PESSOAS BLOQUEADAS POR MIM
# GET /users/<user_id>/blocked
# ============================================================

@app.route(
    "/users/<int:user_id>/blocked",
    methods=["GET"]
)
def friend_zone_listar_bloqueados(user_id):

    utilizador = db.session.get(User, user_id)

    if not utilizador:
        return jsonify(error="Utilizador não encontrado"), 404

    bloqueios = (
        Block.query
        .filter_by(blocker_id=user_id)
        .all()
    )

    ids = [
        int(bloqueio.blocked_id)
        for bloqueio in bloqueios
    ]

    if not ids:
        return jsonify(users=[]), 200

    pessoas = (
        User.query
        .filter(User.id.in_(ids))
        .order_by(User.username.asc())
        .all()
    )

    return jsonify(
        users=[
            friend_zone_user_json(user)
            for user in pessoas
        ]
    ), 200


# ================= ESTATÍSTICAS DO PERFIL =================

@app.route("/users/<int:user_id>/stats", methods=["GET"])
def obter_stats_user(user_id):
    try:
        # Confirmar que o utilizador existe
        utilizador = User.query.get(user_id)

        if not utilizador:
            return jsonify(error="Utilizador não encontrado"), 404

        # Publicações criadas pelo utilizador
        total_posts = Post.query.filter(
            Post.autor_id == user_id
        ).count()

        # Pessoas que seguem este utilizador
        total_seguidores = Follow.query.filter(
            Follow.followed_id == user_id
        ).count()

        # Pessoas que este utilizador segue
        total_seguindo = Follow.query.filter(
            Follow.follower_id == user_id
        ).count()

        # Gostos recebidos nas publicações deste utilizador
        total_likes = (
            db.session.query(Like.id)
            .join(Post, Like.post_id == Post.id)
            .filter(Post.autor_id == user_id)
            .count()
        )

        # Partilhas enviadas pelo utilizador.
        # Isto conta partilhas para outros utilizadores,
        # não necessariamente republicações no perfil.
        total_partilhas = Share.query.filter(
            Share.from_user_id == user_id
        ).count()

        return jsonify({
            "posts": total_posts,
            "seguidores": total_seguidores,
            "seguindo": total_seguindo,
            "likes": total_likes,
            "partilhas": total_partilhas
        }), 200

    except Exception as e:
        db.session.rollback()
        app.logger.exception(
            "Erro ao calcular estatísticas do utilizador %s",
            user_id
        )

        return jsonify(
            error="Não foi possível carregar as estatísticas"
        ), 500

# ============================================================
# APAGAR UMA MENSAGEM APENAS PARA MIM
# ============================================================

@app.route(
    "/messages/<string:message_id>/delete-for-me",
    methods=["POST"]
)
def apagar_mensagem_para_mim(message_id):

    dados = request.get_json(silent=True) or {}

    try:
        user_id = int(dados.get("user_id"))
    except (TypeError, ValueError):
        return jsonify(error="ID de utilizador inválido"), 400

    autenticado = mobile_user_atual()
    if not autenticado:
        return jsonify(error="Inicia sessão."), 401
    if autenticado.id != user_id:
        return jsonify(error="Sem permissão."), 403
    mensagem = db.session.get(Message, message_id)

    if mensagem is None:
        return jsonify(error="Mensagem não encontrada"), 404

    if user_id not in (
        mensagem.from_user_id,
        mensagem.to_user_id
    ):
        return jsonify(error="Sem permissão para ocultar esta mensagem"), 403

    try:
        existente = MessageHidden.query.filter_by(
            message_id=message_id,
            user_id=user_id
        ).first()

        if existente is None:
            db.session.add(
                MessageHidden(
                    message_id=message_id,
                    user_id=user_id
                )
            )

        db.session.commit()

        return jsonify(
            status="ok",
            message="Mensagem ocultada para este utilizador."
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao ocultar mensagem")

        return jsonify(
            error="Não foi possível ocultar a mensagem."
        ), 500


# ============================================================
# APAGAR UMA MENSAGEM PARA TODOS
# Apenas o remetente pode executar esta operação.
# ============================================================

@app.route(
    "/messages/<string:message_id>/delete-for-everyone",
    methods=["POST"]
)
def apagar_mensagem_para_todos(message_id):

    dados = request.get_json(silent=True) or {}

    try:
        user_id = int(dados.get("user_id"))
    except (TypeError, ValueError):
        return jsonify(error="ID de utilizador inválido"), 400

    autenticado = mobile_user_atual()
    if not autenticado:
        return jsonify(error="Inicia sessão."), 401
    if autenticado.id != user_id:
        return jsonify(error="Sem permissão."), 403
    mensagem = db.session.get(Message, message_id)

    if mensagem is None:
        return jsonify(error="Mensagem não encontrada"), 404

    if mensagem.from_user_id != user_id:
        return jsonify(
            error="Só o autor da mensagem a pode apagar para todos."
        ), 403

    try:
        existente = MessageDeletedForEveryone.query.filter_by(
            message_id=message_id
        ).first()

        if existente is None:
            db.session.add(
                MessageDeletedForEveryone(
                    message_id=message_id,
                    deleted_by_id=user_id
                )
            )

        # As reações deixam de ser úteis quando a mensagem é apagada.
        MessageReaction.query.filter_by(
            message_id=message_id
        ).delete(synchronize_session=False)

        db.session.commit()
        media_rel = getattr(mensagem, "media_url", None)
        if media_rel and str(media_rel).startswith("messages/"):
            media_path = os.path.join(app.config.get("UPLOAD_FOLDER", UPLOAD_FOLDER), "messages", os.path.basename(media_rel))
            try:
                if os.path.isfile(media_path): os.remove(media_path)
            except OSError:
                app.logger.warning("Não foi possível remover o anexo apagado da mensagem %s", message_id)

        return jsonify(
            status="ok",
            message="Mensagem apagada para todos."
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao apagar mensagem para todos")

        return jsonify(
            error="Não foi possível apagar a mensagem para todos."
        ), 500


# ============================================================
# ADICIONAR OU ALTERAR UMA REAÇÃO
# ============================================================

@app.route(
    "/messages/<string:message_id>/reaction",
    methods=["POST"]
)
def reagir_a_mensagem(message_id):

    dados = request.get_json(silent=True) or {}

    try:
        user_id = int(dados.get("user_id"))
    except (TypeError, ValueError):
        return jsonify(error="ID de utilizador inválido"), 400

    emoji = str(dados.get("emoji", "")).strip()

    emojis_permitidos = {
        "👍", "❤️", "😂", "😮", "😢", "🙏"
    }

    if emoji not in emojis_permitidos:
        return jsonify(error="Reação não permitida"), 400

    autenticado = mobile_user_atual()
    if not autenticado:
        return jsonify(error="Inicia sessão."), 401
    if autenticado.id != user_id:
        return jsonify(error="Sem permissão."), 403
    mensagem = db.session.get(Message, message_id)

    if mensagem is None:
        return jsonify(error="Mensagem não encontrada"), 404

    if user_id not in (
        mensagem.from_user_id,
        mensagem.to_user_id
    ):
        return jsonify(
            error="Não podes reagir a uma mensagem desta conversa."
        ), 403

    if MessageDeletedForEveryone.query.filter_by(
        message_id=message_id
    ).first():
        return jsonify(
            error="Não podes reagir a uma mensagem apagada."
        ), 400

    try:
        reacao = MessageReaction.query.filter_by(
            message_id=message_id,
            user_id=user_id
        ).first()
        if bool(dados.get("remove")):
            if reacao:
                db.session.delete(reacao)
            db.session.commit()
            return jsonify(status="ok", removed=True, message_id=message_id), 200

        if reacao is None:
            reacao = MessageReaction(
                message_id=message_id,
                user_id=user_id,
                emoji=emoji
            )
            db.session.add(reacao)
        else:
            reacao.emoji = emoji
            reacao.created_at = datetime.utcnow()

        db.session.commit()

        return jsonify(
            status="ok",
            message_id=message_id,
            emoji=emoji
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao guardar reação")

        return jsonify(
            error="Não foi possível guardar a reação."
        ), 500


# ================= LISTAR SEGUIDORES =================

@app.route("/users/<int:user_id>/followers", methods=["GET"])
def listar_seguidores(user_id):
    try:
        utilizador = db.session.get(User, user_id)

        if utilizador is None:
            return jsonify(error="Utilizador não encontrado"), 404

        resultados = (
            db.session.query(User)
            .join(
                Follow,
                Follow.follower_id == User.id
            )
            .filter(
                Follow.followed_id == user_id
            )
            .order_by(User.id.asc())
            .all()
        )

        users = []

        for u in resultados:
            users.append({
                "id": u.id,
                "username": getattr(u, "username", "") or "",
                # O modelo User não tem necessariamente o campo apelido.
                "apelido": getattr(u, "apelido", "") or "",
                "avatar": getattr(u, "avatar", None) or "default"
            })

        return jsonify(users=users), 200

    except Exception:
        db.session.rollback()

        app.logger.exception(
            "Erro ao listar seguidores do utilizador %s",
            user_id
        )

        return jsonify(
            error="Não foi possível carregar os seguidores"
        ), 500


# ================= LISTAR A SEGUIR =================

@app.route("/users/<int:user_id>/following", methods=["GET"])
def listar_seguindo(user_id):
    try:
        utilizador = db.session.get(User, user_id)

        if utilizador is None:
            return jsonify(error="Utilizador não encontrado"), 404

        resultados = (
            db.session.query(User)
            .join(
                Follow,
                Follow.followed_id == User.id
            )
            .filter(
                Follow.follower_id == user_id
            )
            .order_by(User.id.asc())
            .all()
        )

        users = []

        for u in resultados:
            users.append({
                "id": u.id,
                "username": getattr(u, "username", "") or "",
                # Evita o AttributeError quando apelido não existe.
                "apelido": getattr(u, "apelido", "") or "",
                "avatar": getattr(u, "avatar", None) or "default"
            })

        return jsonify(users=users), 200

    except Exception:
        db.session.rollback()

        app.logger.exception(
            "Erro ao listar pessoas seguidas pelo utilizador %s",
            user_id
        )

        return jsonify(
            error="Não foi possível carregar a lista"
        ), 500



# ==========================================
# UTILIZADORES QUE SIGO
# ==========================================
@app.route("/users/<int:user_id>/following", methods=["GET"])
def listar_seguidos_para_mencoes(user_id):

    user = db.session.get(User, user_id)

    if not user:
        return jsonify(error="Utilizador não encontrado"), 404

    follows = Follow.query.filter_by(
        follower_id=user_id
    ).all()

    resultado = []

    for follow in follows:
        seguido = db.session.get(User, follow.followed_id)

        if not seguido:
            continue

        if seguido.id == user_id:
            continue

        if (
            not seguido.ativo
            or seguido.apagado
            or seguido.desativado_em is not None
            or seguido.banido
        ):
            continue

        resultado.append({
            "id": seguido.id,
            "username": seguido.username
        })

    resultado.sort(
        key=lambda pessoa: pessoa["username"].lower()
    )

    return jsonify(resultado)

# ==========================================
# CONSULTAR MISSÕES DIÁRIAS
# ==========================================

@app.route("/users/<int:user_id>/missoes-diarias", methods=["GET"])
def consultar_missoes_diarias(user_id):
    try:
        user = db.session.get(User, user_id)

        if user is None:
            return jsonify(error="Utilizador não encontrado"), 404

        missao = obter_missoes_diarias(user_id)

        if missao is None:
            db.session.rollback()
            return jsonify(
                error="Não foi possível carregar as missões"
            ), 500

        partilhas = int(missao.compartilhar_5 or 0)

        concluidas = sum([
            bool(missao.primeiro_post),
            partilhas >= 5,
            bool(missao.seguiu_alguem),
            bool(missao.ganhou_seguidor)
        ])

        resposta = {
            "data": missao.data.isoformat(),
            "primeiro_post": bool(missao.primeiro_post),
            "compartilhar_5": partilhas,
            "seguiu_alguem": bool(missao.seguiu_alguem),
            "ganhou_seguidor": bool(missao.ganhou_seguidor),
            "concluidas": concluidas,
            "total": 4,
            "progresso": int(concluidas / 4 * 100),
            "moedas": int(user.moedas or 0)
        }

        db.session.commit()

        return jsonify(resposta), 200

    except Exception:
        db.session.rollback()

        app.logger.exception(
            "Erro ao consultar missões diárias"
        )

        return jsonify(
            error="Erro ao consultar missões diárias"
        ), 500


@app.route("/users/<int:user_id>/privacy", methods=["POST"])
def alterar_privacidade_conta(user_id):
    dados = request.get_json(silent=True) or {}

    if "mostrar_jpublicamente" not in dados:
        return jsonify(
            error="Falta indicar se a conta é pública."
        ), 400

    valor = dados["mostrar_jpublicamente"]

    if not isinstance(valor, bool):
        return jsonify(
            error="O valor da privacidade tem de ser verdadeiro ou falso."
        ), 400

    user = User.query.get(user_id)

    if not user or user.apagado:
        return jsonify(
            error="Utilizador não encontrado."
        ), 404

    user.mostrar_jpublicamente = valor

    try:
        db.session.commit()
    except Exception:
        db.session.rollback()
        app.logger.exception(
            "Erro ao alterar a privacidade da conta."
        )
        return jsonify(
            error="Não foi possível guardar a privacidade."
        ), 500

    return jsonify({
        "success": True,
        "mostrar_jpublicamente": user.mostrar_jpublicamente,
        "is_private": not user.mostrar_jpublicamente,
        "mensagem": (
            "Conta pública."
            if user.mostrar_jpublicamente
            else "Conta privada."
        )
    }), 200

@app.route("/users/<int:user_id>/privacy", methods=["PUT"])
def atualizar_privacidade_perfil(user_id):
    dados = request.get_json(silent=True) or {}

    requester_id = dados.get("user_id")

    if requester_id is None or requester_id != user_id:
        return jsonify(error="Sem permissão para alterar este perfil."), 403

    utilizador = User.query.get(user_id)

    if not utilizador:
        return jsonify(error="Utilizador não encontrado."), 404

    mostrar_publicamente = dados.get("mostrar_jpublicamente")

    if not isinstance(mostrar_publicamente, bool):
        return jsonify(error="Valor de privacidade inválido."), 400

    try:
        utilizador.mostrar_jpublicamente = mostrar_publicamente
        db.session.commit()

        return jsonify(
            status="ok",
            mostrar_jpublicamente=utilizador.mostrar_jpublicamente
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao atualizar a privacidade do perfil.")
        return jsonify(error="Erro ao guardar a privacidade."), 500


@app.route("/follow/accept", methods=["POST"])
def aceitar_pedido_seguimento():
    data = request.get_json(silent=True) or {}

    pedido_id = data.get("id", type=int) if False else data.get("id")
    user_id = data.get("user_id")

    if not pedido_id or not user_id:
        return jsonify(
            status="error",
            error="Falta o ID do pedido ou do utilizador."
        ), 400

    pedido = db.session.get(FollowRequest, pedido_id)

    if not pedido or pedido.status != "pending":
        return jsonify(
            status="error",
            error="Pedido inexistente ou já processado."
        ), 404

    # Só quem recebeu o pedido o pode aceitar.
    if pedido.receiver_id != user_id:
        return jsonify(
            status="error",
            error="Não tens permissão para aceitar este pedido."
        ), 403

    try:
        # Criar a relação de seguimento, caso ainda não exista.
        seguimento = Follow.query.filter_by(
            follower_id=pedido.sender_id,
            followed_id=pedido.receiver_id
        ).first()

        if not seguimento:
            seguimento = Follow(
                follower_id=pedido.sender_id,
                followed_id=pedido.receiver_id
            )
            db.session.add(seguimento)

        # O pedido deixa de estar pendente.
        db.session.delete(pedido)
        db.session.commit()

        return jsonify(
            status="ok",
            message="Pedido aceite com sucesso."
        ), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao aceitar pedido de seguimento")
        return jsonify(
            status="error",
            error="Não foi possível aceitar o pedido."
        ), 500


@app.route("/follow/reject", methods=["POST"])
def recusar_pedido_seguimento():
    data = request.get_json(silent=True) or {}

    pedido_id = data.get("id")
    user_id = data.get("user_id")

    if not pedido_id or not user_id:
        return jsonify(
            status="error",
            error="Falta o ID do pedido ou do utilizador."
        ), 400

    pedido = db.session.get(FollowRequest, pedido_id)

    if not pedido or pedido.status != "pending":
        return jsonify(
            status="error",
            error="Pedido inexistente ou já processado."
        ), 404

    if pedido.receiver_id != user_id:
        return jsonify(
            status="error",
            error="Não tens permissão para recusar este pedido."
        ), 403

    try:
        db.session.delete(pedido)
        db.session.commit()

        return jsonify(status="ok", message="Pedido recusado."), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao recusar pedido de seguimento")
        return jsonify(
            status="error",
            error="Não foi possível recusar o pedido."
        ), 500






# =====================================================
#                    AERON QR LOGIN
# =====================================================

import hashlib
import secrets
import uuid
import json
import os

from datetime import datetime, timedelta
from flask import (
    request,
    jsonify,
    session,
    render_template_string,
    redirect
)


# -----------------------------------------------------
# 1. FUNÇÕES AUXILIARES
# -----------------------------------------------------

def gerar_hash_qr(valor):

    return hashlib.sha256(
        valor.encode("utf-8")
    ).hexdigest()


def normalizar_avatar_aeron(valor):

    """
    Converte o valor guardado em User.avatar
    num caminho utilizável pelo navegador.

    Aceita:
    - ID sem extensão: 1000135289
    - Nome com extensão: foto.png
    - Caminho /avatar/foto.png
    - Caminho antigo /static/avatars/foto.png
    - URL externa
    """

    avatar = str(valor or "").strip()

    if not avatar:
        return "/avatar/default.png"

    avatar = avatar.replace("\\", "/")

    # Imagens alojadas externamente
    if avatar.startswith(("https://", "http://")):
        return avatar

    # Já utiliza a rota de avatares
    if avatar.startswith("/avatar/"):
        return avatar

    # Caminho antigo /static/avatars/foto.png
    if avatar.startswith("/static/avatars/"):
        nome = os.path.basename(avatar)
        return "/avatar/" + nome

    # Caminho static/avatars/foto.png
    if avatar.startswith("static/avatars/"):
        nome = os.path.basename(avatar)
        return "/avatar/" + nome

    # Caminho avatars/foto.png
    if avatar.startswith("avatars/"):
        nome = os.path.basename(avatar)
        return "/avatar/" + nome

    # Nome simples ou ID sem extensão
    avatar = os.path.basename(avatar)

    return "/avatar/" + avatar


def obter_pedido_qr(pedido_id):

    pedido = db.session.get(
        QRLoginRequest,
        pedido_id
    )

    if not pedido:
        return None

    if pedido.status in ("pending", "approved"):

        if datetime.utcnow() >= pedido.expires_at:

            pedido.status = "expired"

            try:
                db.session.commit()

            except Exception:

                db.session.rollback()

                app.logger.exception(
                    "Erro ao expirar pedido QR."
                )

                return None

    return pedido


def obter_utilizador_sessao_mobile():

    user_id = session.get("user_id")

    if not user_id:
        return None

    user = db.session.get(User, user_id)

    if not user:
        session.clear()
        return None

    if (
        getattr(user, "apagado", False)
        or getattr(user, "banido", False)
        or getattr(user, "bloqueado", False)
        or not getattr(user, "ativo", True)
    ):

        session.clear()
        return None

    return user


def obter_lista_json(valor):

    try:

        resultado = json.loads(valor or "[]")

        if isinstance(resultado, list):
            return resultado

        return []

    except (ValueError, TypeError):

        return []


# -----------------------------------------------------
# 2. CRIAR PEDIDO QR
# -----------------------------------------------------

@app.route(
    "/qr-login/create",
    methods=["POST"]
)
def qr_login_create():

    qr_token = secrets.token_urlsafe(32)
    poll_token = secrets.token_urlsafe(32)

    pedido_id = str(uuid.uuid4())

    agora = datetime.utcnow()

    pedido = QRLoginRequest(
        id=pedido_id,
        token_hash=gerar_hash_qr(qr_token),
        poll_token_hash=gerar_hash_qr(poll_token),
        status="pending",
        created_at=agora,
        expires_at=agora + timedelta(minutes=2)
    )

    try:

        db.session.add(pedido)
        db.session.commit()

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro ao criar pedido QR."
        )

        return jsonify(
            status="error",
            msg="Não foi possível criar o QR Code."
        ), 500

    link_qr = (
        request.url_root.rstrip("/")
        + "/qr-login/authorize/"
        + qr_token
    )

    return jsonify(
        status="ok",
        request_id=pedido_id,
        qr_url=link_qr,
        poll_token=poll_token,
        expires_in=120
    ), 201


# =====================================================
# AERON MOBILE — REGISTAR CONTA SEM VERIFICAÇÃO EMAIL
# =====================================================

@app.route("/api/register-captcha", methods=["GET"])
def register_captcha():
    """Gera um desafio matemático validado no servidor."""
    a = secrets.randbelow(8) + 2
    b = secrets.randbelow(8) + 1
    session["aeron_register_captcha"] = str(a + b)
    session["aeron_register_captcha_created"] = int(time.time())
    return jsonify(status="ok", question=f"Quanto é {a} + {b}?")


@app.route("/mobile/register", methods=["POST"])
def mobile_register():

    import re
    import json
    from datetime import datetime, date
    from sqlalchemy import func
    from sqlalchemy.exc import IntegrityError

    data = request.get_json(silent=True) or {}

    username = (data.get("username") or "").strip().lower()
    email = (data.get("email") or "").strip().lower()
    password = data.get("password") or ""
    nascimento = (data.get("data_nascimento") or "").strip()
    captcha_answer = (data.get("captcha_answer") or "").strip()
    captcha_expected = session.pop("aeron_register_captcha", None)
    captcha_created = session.pop("aeron_register_captcha_created", 0)

    if (
        not captcha_expected
        or captcha_answer != str(captcha_expected)
        or not captcha_created
        or time.time() - int(captcha_created) > 300
    ):
        return jsonify(
            status="error",
            msg="Captcha incorreto ou expirado. Atualiza o desafio e tenta novamente."
        ), 400

    # -------------------------------------------------
    # VALIDAR CAMPOS
    # -------------------------------------------------

    if not username or not email or not password or not nascimento:
        return jsonify(
            status="error",
            msg="Preenche todos os campos."
        ), 400

    # -------------------------------------------------
    # VALIDAR USERNAME
    # -------------------------------------------------

    if not re.fullmatch(r"[a-zA-Z0-9._]{4,15}", username):

        return jsonify(
            status="error",
            msg="O username deve ter entre 4 e 15 caracteres e apenas letras, números, pontos ou underscores."
        ), 400

    quantidade_letras = len(
        re.findall(r"[a-zA-Z]", username)
    )

    if quantidade_letras < 4:

        return jsonify(
            status="error",
            msg="O username deve conter pelo menos 4 letras."
        ), 400

    if User.query.filter(
        func.lower(User.username) == username
    ).first():

        return jsonify(
            status="error",
            msg="Este username já está a ser utilizado."
        ), 409

    # -------------------------------------------------
    # VALIDAR EMAIL
    # -------------------------------------------------

    emails_validos = [
        "@gmail.com",
        "@yahoo.com",
        "@hotmail.com",
        "@outlook.com",
        "@outlook.pt",
        "@live.com",
        "@live.pt",
        "@icloud.com",
        "@aol.com",
        "@protonmail.com",
        "@zoho.com"
    ]

    if not re.fullmatch(
        r"[^@\s]+@[^@\s]+\.[^@\s]+",
        email
    ):

        return jsonify(
            status="error",
            msg="Introduz um endereço de email válido."
        ), 400

    if not any(
        email.endswith(dominio)
        for dominio in emails_validos
    ):

        return jsonify(
            status="error",
            msg="Este domínio de email não é permitido."
        ), 400

    if User.query.filter(
        func.lower(User.email) == email
    ).first():

        return jsonify(
            status="error",
            msg="Este email já está associado a uma conta."
        ), 409

    # -------------------------------------------------
    # VERIFICAR EMAIL BANIDO
    # -------------------------------------------------

    email_banido = User.query.filter_by(
        email=email,
        email_banido=True
    ).first()

    if email_banido:

        return jsonify(
            status="error",
            msg="Este email foi permanentemente banido."
        ), 403

    # -------------------------------------------------
    # VALIDAR PASSWORD
    # -------------------------------------------------

    if len(password) < 8 or len(password) > 30:

        return jsonify(
            status="error",
            msg="A password deve ter entre 8 e 30 caracteres."
        ), 400

    if not re.search(r"[A-Z]", password):

        return jsonify(
            status="error",
            msg="A password deve conter pelo menos uma letra maiúscula."
        ), 400

    if not re.search(r"[a-z]", password):

        return jsonify(
            status="error",
            msg="A password deve conter pelo menos uma letra minúscula."
        ), 400

    if not re.search(r"[0-9]", password):

        return jsonify(
            status="error",
            msg="A password deve conter pelo menos um número."
        ), 400

    if not re.search(r"[^a-zA-Z0-9]", password):

        return jsonify(
            status="error",
            msg="A password deve conter pelo menos um símbolo especial."
        ), 400

    # -------------------------------------------------
    # VALIDAR DATA DE NASCIMENTO E IDADE
    # -------------------------------------------------

    try:

        data_nascimento = datetime.strptime(
            nascimento,
            "%Y-%m-%d"
        ).date()

    except ValueError:

        return jsonify(
            status="error",
            msg="A data de nascimento não é válida."
        ), 400

    hoje = date.today()

    if data_nascimento > hoje:

        return jsonify(
            status="error",
            msg="A data de nascimento não pode ser futura."
        ), 400

    try:

        data_limite = data_nascimento.replace(
            year=data_nascimento.year + 18
        )

    except ValueError:

        # Trata o caso de nascimento a 29 de fevereiro.

        data_limite = data_nascimento.replace(
            year=data_nascimento.year + 18,
            day=28
        )

    if hoje < data_limite:

        return jsonify(
            status="error",
            msg="Tens de ter pelo menos 18 anos para criar uma conta AERON."
        ), 403

    # -------------------------------------------------
    # CRIAR CONTA
    # -------------------------------------------------

    try:

        user = User(
            username=username,
            email=email,
            password=hash_password(password),

            provider="local",

            avatar="default",
            banner="bannerdefault",

            avatares_comprados=json.dumps([]),
            banners_comprados=json.dumps([]),

            role="user",
            moedas=0,

            ativo=True,

            reactivation_code=None,

            email_verified=True,
            email_status="verified",
            needs_verification_email=False
        )

        # Compatibilidade com modelos que tenham
        # este campo com outro nome.

        if hasattr(user, "email_verificado"):
            user.email_verificado = True

        db.session.add(user)
        db.session.commit()

        return jsonify(
            status="ok",
            msg="A tua conta AERON foi criada com sucesso!",
            username=user.username
        ), 201

    except IntegrityError:

        db.session.rollback()

        return jsonify(
            status="error",
            msg="Este username ou email já está a ser utilizado."
        ), 409

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro ao criar conta AERON Mobile"
        )

        return jsonify(
            status="error",
            msg="Ocorreu um erro ao criar a conta. Tenta novamente."
        ), 500


# -----------------------------------------------------
# 3. PÁGINA DE AUTORIZAÇÃO NO TELEMÓVEL
# -----------------------------------------------------

@app.route(
    "/qr-login/authorize/<token>",
    methods=["GET"]
)

def qr_login_authorize(token):

    pedido = QRLoginRequest.query.filter_by(
        token_hash=gerar_hash_qr(token)
    ).first()

    if not pedido:
        return "QR Code inválido ou inexistente.", 404

    pedido = obter_pedido_qr(pedido.id)

    if not pedido or pedido.status != "pending":
        return "Este QR Code já não está disponível.", 410

    html = r"""
    <!DOCTYPE html>
    <html lang="pt">

    <head>
        <meta charset="UTF-8">
        <meta name="viewport" content="width=device-width, initial-scale=1.0">
        <meta name="referrer" content="no-referrer">
        <meta name="theme-color" content="#080d18">

        <title>AERON | Segurança</title>

        <style>
            * {
                box-sizing: border-box;
                margin: 0;
                padding: 0;
                font-family: Arial, sans-serif;
            }

            body {
                min-height: 100vh;
                background: radial-gradient(circle at top, #172554, #080b12 65%);
                color: #f8fafc;
                display: flex;
                justify-content: center;
                align-items: center;
                padding: 20px;
            }

            .container {
                width: 100%;
                max-width: 430px;
                background: #111827;
                border: 1px solid #263247;
                border-radius: 22px;
                padding: 30px 24px;
                text-align: center;
                box-shadow: 0 20px 60px #0009;
            }

            .logo-area {
                display: flex;
                flex-direction: column;
                align-items: center;
                margin-bottom: 10px;
            }

            .logo-image {
                width: 105px;
                height: 105px;
                object-fit: contain;
                margin-bottom: 8px;
            }

            .logo {
                font-size: 29px;
                font-weight: 900;
                letter-spacing: 6px;
                color: white;
            }

            .gold {
                color: #d6b65b;
            }

            .subtitle {
                color: #94a3b8;
                font-size: 11px;
                letter-spacing: 2px;
                margin-bottom: 30px;
            }

            h2 {
                font-size: 22px;
                margin-bottom: 12px;
            }

            .description {
                color: #94a3b8;
                font-size: 14px;
                line-height: 1.6;
                margin-bottom: 22px;
            }

            input {
                width: 100%;
                padding: 15px;
                margin-bottom: 12px;
                border-radius: 11px;
                border: 1px solid #334155;
                background: #0b1220;
                color: white;
                outline: none;
                font-size: 15px;
            }

            input:focus {
                border-color: #3b82f6;
            }

            input[type="date"] {
                color-scheme: dark;
            }

            .remember {
                display: flex;
                align-items: center;
                gap: 10px;
                color: #cbd5e1;
                font-size: 13px;
                text-align: left;
                margin: 5px 0 14px;
            }

            .remember input {
                width: 17px;
                height: 17px;
                margin: 0;
                accent-color: #2563eb;
            }

            button {
                width: 100%;
                padding: 15px;
                border: none;
                border-radius: 11px;
                font-size: 14px;
                font-weight: bold;
                cursor: pointer;
                margin-top: 10px;
            }

            button:disabled {
                opacity: .5;
                cursor: not-allowed;
            }

            .primary {
                background: #2563eb;
                color: white;
            }

            .secondary {
                background: #273449;
                color: white;
            }

            .gold-button {
                background: #d6b65b;
                color: #080d18;
                font-weight: 900;
            }

            .register-button {
                background: transparent;
                color: #d6b65b;
                border: 1px solid #d6b65b;
            }

            .account {
                background: #1e293b;
                border: 1px solid #334155;
                border-radius: 14px;
                padding: 20px 18px;
                margin-bottom: 20px;
                display: none;
            }

            .account-avatar {
                width: 90px;
                height: 90px;
                border-radius: 50%;
                object-fit: cover;
                margin-bottom: 12px;
                background: #334155;
                border: 3px solid #d6b65b;
                display: block;
                margin-left: auto;
                margin-right: auto;
            }

            .account-name {
                font-size: 18px;
                font-weight: bold;
                margin-bottom: 6px;
            }

            .account-username {
                color: #94a3b8;
                font-size: 13px;
                margin-bottom: 10px;
            }

            .message {
                font-size: 13px;
                color: #94a3b8;
                line-height: 1.5;
                margin-top: 16px;
            }

            .error {
                color: #f87171;
            }

            .success {
                color: #4ade80;
            }

            .hidden {
                display: none !important;
            }

            .success-icon {
                width: 68px;
                height: 68px;
                border-radius: 50%;
                background: #123c2b;
                color: #4ade80;
                display: flex;
                align-items: center;
                justify-content: center;
                font-size: 34px;
                margin: 0 auto 20px;
            }

            .logged-status {
                background: #123c2b;
                border: 1px solid #226b48;
                color: #4ade80;
                padding: 12px;
                border-radius: 10px;
                margin: 15px 0;
                font-size: 12px;
                font-weight: bold;
                letter-spacing: 1px;
            }

            .rules {
                background: #0b1220;
                border: 1px solid #263247;
                border-radius: 12px;
                padding: 14px;
                margin: 4px 0 14px;
                text-align: left;
                color: #94a3b8;
                font-size: 12px;
                line-height: 1.8;
            }

            .rules strong {
                color: #d6b65b;
            }

            .rules ul {
                padding-left: 18px;
                margin-top: 5px;
            }

            .support {
                margin-top: 25px;
                padding-top: 18px;
                border-top: 1px solid #263247;
            }

            .support a {
                color: #94a3b8;
                text-decoration: none;
                font-size: 12px;
                display: inline-flex;
                align-items: center;
                gap: 8px;
            }

            .support a:hover {
                color: #d6b65b;
            }

            .support-icon {
                font-size: 18px;
            }

            .footer {
                margin-top: 18px;
                color: #64748b;
                font-size: 10px;
                letter-spacing: 2px;
            }

            @media(max-width: 380px) {
                .container {
                    padding: 25px 17px;
                }

                .logo-image {
                    width: 85px;
                    height: 85px;
                }
            }
        </style>
    </head>

    <body>

        <main class="container">

            <div class="logo-area">
                <img
                    class="logo-image"
                    src="/static/LOGO/AERON.png"
                    alt="AERON"
                    onerror="this.style.display='none'"
                >

                <div class="logo">
                    <span class="gold">A</span>ERON
                </div>
            </div>

            <p class="subtitle">MASTERING PERFORMANCE</p>

            <!-- VERIFICAR SESSÃO -->

            <section id="loading">
                <h2>A verificar sessão...</h2>
                <p class="description">
                    Estamos a verificar a tua conta AERON.
                </p>
            </section>

            <!-- LOGIN -->

            <section id="login-section" class="hidden">

                <h2>Iniciar sessão</h2>

                <p class="description">
                    Entra na tua conta para autorizar
                    o acesso ao computador.
                </p>

                <form id="login-form">

                    <input
                        type="text"
                        id="username"
                        placeholder="Username ou email"
                        autocomplete="username"
                        required
                    >

                    <input
                        type="password"
                        id="password"
                        placeholder="Palavra-passe"
                        autocomplete="current-password"
                        required
                    >

                    <label class="remember">
                        <input type="checkbox" id="remember-me">
                        Guardar conta neste telemóvel
                    </label>

                    <button
                        class="primary"
                        type="submit"
                        id="login-button"
                    >
                        Entrar na AERON
                    </button>

                </form>

                <button
                    type="button"
                    class="register-button"
                    onclick="mostrarRegisto()"
                >
                    REGISTAR
                </button>

                <p id="login-message" class="message"></p>

            </section>

            <!-- REGISTO -->

            <section id="register-section" class="hidden">

                <h2>Registar</h2>

                <p class="description">
                    Junta-te à comunidade automóvel AERON.
                    Cria a tua conta AERON de forma simples e segura.
                </p>

                <form id="register-form">
                    <div class="field-label-row">
                        <label for="register-username">Nome de utilizador</label>
                        <button type="button" class="rule-toggle" aria-expanded="false" onclick="toggleRegisterRules('username-rules',this)">Ver regras</button>
                    </div>
                    <input type="text" id="register-username" placeholder="Escolhe o teu nome de utilizador" maxlength="15" autocomplete="username" required>
                    <div id="username-rules" class="rule-details hidden">
                        <strong>Regras do nome de utilizador</strong>
                        <ul><li>Entre 4 e 15 caracteres.</li><li>Apenas letras, números, pontos e underscores.</li><li>Pelo menos 4 letras.</li></ul>
                    </div>

                    <div class="field-label-row"><label for="register-email">Email</label></div>
                    <input type="email" id="register-email" placeholder="O teu endereço de email" maxlength="120" autocomplete="email" required>

                    <div class="field-label-row">
                        <label for="register-password">Palavra-passe</label>
                        <button type="button" class="rule-toggle" aria-expanded="false" onclick="toggleRegisterRules('password-rules',this)">Ver regras</button>
                    </div>
                    <div class="password-field"><input type="password" id="register-password" placeholder="Cria uma palavra-passe segura" maxlength="30" autocomplete="new-password" required><button type="button" class="password-eye" aria-label="Mostrar password" onclick="toggleAeronPassword('register-password',this)">◉</button></div>
                    <div id="password-rules" class="rule-details hidden">
                        <strong>Regras da palavra-passe</strong>
                        <ul><li>Entre 8 e 30 caracteres.</li><li>Pelo menos uma letra maiúscula e uma minúscula.</li><li>Pelo menos um número e um símbolo especial.</li></ul>
                    </div>

                    <label class="birth-label" for="register-birth">Data de nascimento</label>
                    <input type="date" id="register-birth" required>

                    <div class="rules">
                        <strong>Antes de continuar</strong>
                        <p>É necessário ter pelo menos 18 anos e utilizar um endereço de email válido.</p>
                    </div>
                    <div class="captcha-box">
                        <label for="register-captcha-answer" id="register-captcha-question">A carregar captcha...</label>
                        <input type="text" id="register-captcha-answer" inputmode="numeric" autocomplete="off" placeholder="Resposta do desafio" required>
                        <button type="button" class="secondary" onclick="carregarCaptcha()">↻ Novo desafio</button>
                    </div>
                    <button type="submit" class="gold-button" id="register-button">REGISTAR</button>
                </form>

                <p id="register-message" class="message"></p>

                <button
                    type="button"
                    class="secondary"
                    onclick="mostrarLogin()"
                >
                    ← Voltar ao login
                </button>

            </section>

            <!-- AUTORIZAÇÃO -->

            <section id="authorization" class="hidden">

                <h2>Autorizar computador?</h2>

                <p class="description">
                    Foi solicitado um início de sessão
                    na tua conta através de outro dispositivo.
                </p>

                <div class="account" id="account">

                    <img
                        id="account-avatar"
                        class="account-avatar"
                        src="/avatar/default.png"
                        alt="Avatar do utilizador"
                    >

                    <div class="account-name" id="account-name"></div>

                    <div class="account-username" id="account-username"></div>

                    <p class="message">
                        Esta é a conta que será utilizada
                        no computador.
                    </p>

                </div>

                <button
                    class="primary"
                    id="approve-button"
                    onclick="approveLogin()"
                >
                    AUTORIZAR ENTRADA
                </button>

                <button
                    class="secondary"
                    id="reject-button"
                    onclick="rejectLogin()"
                >
                    RECUSAR
                </button>

                <p id="authorization-message" class="message"></p>

            </section>

            <!-- AUTORIZAÇÃO CONCLUÍDA -->

            <section id="finished" class="hidden">

                <div class="success-icon">✓</div>

                <h2 id="finished-title">Acesso autorizado!</h2>

                <div class="logged-status">
                    ✓ LOGADO NA TUA CONTA AERON
                </div>

                <p id="finished-message" class="description">
                    A tua conta está pronta a utilizar.
                </p>

                <button
                    id="open-aeron-button"
                    class="gold-button hidden"
                    onclick="abrirAeronWeb()"
                >
                    ABRIR AERON WEB
                </button>

                <button
                    id="return-button"
                    class="secondary hidden"
                    onclick="window.location.reload()"
                >
                    VOLTAR
                </button>

            </section>

            <!-- CONTACTO -->

            <div class="support">
                <a href="mailto:2024tgeigrupo8@gmail.com">
                    <span class="support-icon">✉</span>
                    Precisas de ajuda? Contacta o suporte
                </a>
            </div>

            <div class="footer">
                AERON SECURITY
            </div>

        </main>

        <script>

            const qrToken = {{ token | tojson }};

            const loading = document.getElementById("loading");
            const loginSection = document.getElementById("login-section");
            const registerSection = document.getElementById("register-section");
            const authorization = document.getElementById("authorization");
            const finished = document.getElementById("finished");

            // ==========================================
            // MOSTRAR SECÇÕES
            // ==========================================

            function showSection(section) {

                loading.classList.add("hidden");
                loginSection.classList.add("hidden");
                registerSection.classList.add("hidden");
                authorization.classList.add("hidden");
                finished.classList.add("hidden");

                section.classList.remove("hidden");
            }

            async function carregarCaptcha() {
                const question = document.getElementById("register-captcha-question");
                const answer = document.getElementById("register-captcha-answer");
                if (!question || !answer) return;
                question.textContent = "A gerar desafio...";
                answer.value = "";
                try {
                    const response = await fetch("/api/register-captcha", {credentials:"same-origin", cache:"no-store"});
                    const data = await response.json();
                    if (!response.ok || data.status !== "ok") throw new Error("captcha");
                    question.textContent = data.question;
                } catch (error) {
                    question.textContent = "Não foi possível gerar o desafio. Tenta novamente.";
                }
            }

            function mostrarRegisto() {
                showSection(registerSection);
                carregarCaptcha();
            }

            function toggleRegisterRules(id, button) {
                const panel = document.getElementById(id);
                if (!panel) return;
                const opening = panel.classList.contains("hidden");
                panel.classList.toggle("hidden", !opening);
                button.setAttribute("aria-expanded", opening ? "true" : "false");
                button.textContent = opening ? "Ocultar regras" : "Ver regras";
            }

            function mostrarLogin() {
                showSection(loginSection);
            }

            function showFinished(title, message) {

                showSection(finished);

                document.getElementById(
                    "finished-title"
                ).textContent = title;

                document.getElementById(
                    "finished-message"
                ).textContent = message;
            }

            // ==========================================
            // ABRIR AERON WEB
            // ==========================================

            function abrirAeronWeb() {
                window.location.replace("/mobile/home");
            }

            // ==========================================
            // AVATAR
            // ==========================================

            function definirAvatar(elemento, caminho) {

                const fallback = "/avatar/default.png";

                let endereco = caminho || fallback;

                try {

                    const url = new URL(
                        endereco,
                        window.location.origin
                    );

                    if (
                        url.protocol !== "https:" &&
                        url.protocol !== "http:"
                    ) {
                        endereco = fallback;
                    } else {
                        url.searchParams.set(
                            "_aeron",
                            Date.now().toString()
                        );

                        endereco = url.href;
                    }

                } catch (error) {
                    endereco = fallback;
                }

                elemento.onerror = function() {
                    this.onerror = null;
                    this.src = fallback + "?_aeron=" + Date.now();
                };

                elemento.src = endereco;
            }

            // ==========================================
            // VERIFICAR CONTA AUTENTICADA
            // ==========================================

            async function checkAccount() {

                try {

                    const response = await fetch(
                        "/qr-login/me",
                        {
                            method: "GET",
                            credentials: "same-origin",
                            cache: "no-store"
                        }
                    );

                    if (response.status === 401) {
                        showSection(loginSection);
                        return;
                    }

                    const data = await response.json();

                    if (
                        !response.ok ||
                        data.status !== "ok"
                    ) {

                        showFinished(
                            "Não foi possível continuar",
                            data.msg || "Erro ao verificar a conta."
                        );

                        return;
                    }

                    document.getElementById(
                        "account-name"
                    ).textContent = data.nome || data.username;

                    document.getElementById(
                        "account-username"
                    ).textContent = "@" + data.username;

                    definirAvatar(
                        document.getElementById("account-avatar"),
                        data.avatar
                    );

                    document.getElementById(
                        "account"
                    ).style.display = "block";

                    showSection(authorization);

                } catch (error) {

                    showFinished(
                        "Erro de ligação",
                        "Não foi possível contactar a AERON."
                    );
                }
            }

            // ==========================================
            // LOGIN NO TELEMÓVEL
            // ==========================================

            document.getElementById("login-form")
                .addEventListener("submit", async function(event) {

                    event.preventDefault();

                    const message = document.getElementById("login-message");
                    const button = document.getElementById("login-button");

                    const username = document.getElementById(
                        "username"
                    ).value.trim();

                    const password = document.getElementById(
                        "password"
                    ).value;

                    const rememberMe = document.getElementById(
                        "remember-me"
                    ).checked;

                    message.textContent = "A iniciar sessão...";
                    message.className = "message";

                    button.disabled = true;
                    button.textContent = "A AUTENTICAR...";

                    try {

                        const response = await fetch(
                            "/login",
                            {
                                method: "POST",
                                credentials: "same-origin",

                                headers: {
                                    "Content-Type": "application/json"
                                },

                                body: JSON.stringify({
                                    username: username,
                                    password: password,
                                    remember_me: rememberMe,
                                    platform: "AERON Mobile QR",
                                    location: "Telemóvel"
                                })
                            }
                        );

                        const data = await response.json();

                        if (
                            !response.ok ||
                            data.status !== "ok"
                        ) {

                            message.textContent =
                                data.msg ||
                                "Não foi possível iniciar sessão.";

                            message.className = "message error";

                            button.disabled = false;
                            button.textContent = "Entrar na AERON";

                            return;
                        }

                        document.getElementById("password").value = "";

                        await checkAccount();

                    } catch (error) {

                        message.textContent =
                            "Erro de ligação ao servidor.";

                        message.className = "message error";

                        button.disabled = false;
                        button.textContent = "Entrar na AERON";
                    }
                });

            // ==========================================
            // REGISTAR CONTA MOBILE
            // ==========================================

            document.getElementById("register-form")
                .addEventListener("submit", async function(event) {

                    event.preventDefault();

                    const message = document.getElementById(
                        "register-message"
                    );

                    const button = document.getElementById(
                        "register-button"
                    );

                    const username = document.getElementById(
                        "register-username"
                    ).value.trim().toLowerCase();

                    const email = document.getElementById(
                        "register-email"
                    ).value.trim().toLowerCase();

                    const password = document.getElementById(
                        "register-password"
                    ).value;

                    const nascimento = document.getElementById(
                        "register-birth"
                    ).value;
                    const captchaAnswer = document.getElementById(
                        "register-captcha-answer"
                    ).value.trim();

                    message.textContent = "";
                    message.className = "message";

                    if (!username || !email || !password || !nascimento || !captchaAnswer) {

                        message.textContent =
                            "Preenche todos os campos, incluindo o desafio de segurança.";

                        message.className = "message error";
                        return;
                    }

                    button.disabled = true;
                    button.textContent = "A CRIAR CONTA...";

                    message.textContent = "A validar os teus dados...";

                    try {

                        const response = await fetch(
                            "/mobile/register",
                            {
                                method: "POST",
                                credentials: "same-origin",

                                headers: {
                                    "Content-Type": "application/json"
                                },

                                body: JSON.stringify({
                                    username: username,
                                    email: email,
                                    password: password,
                                    data_nascimento: nascimento,
                                    captcha_answer: captchaAnswer
                                })
                            }
                        );

                        const data = await response.json();

                        if (
                            !response.ok ||
                            data.status !== "ok"
                        ) {

                            message.textContent =
                                data.msg || "Não foi possível criar a conta.";

                            message.className = "message error";

                            button.disabled = false;
                            button.textContent = "REGISTAR";
                            await carregarCaptcha();

                            return;
                        }

                        document.getElementById(
                            "register-password"
                        ).value = "";

                        document.getElementById(
                            "username"
                        ).value = username;

                        document.getElementById(
                            "password"
                        ).value = "";

                        document.getElementById(
                            "register-form"
                        ).reset();

                        mostrarLogin();

                        const loginMessage = document.getElementById(
                            "login-message"
                        );

                        loginMessage.textContent =
                            "Conta criada com sucesso! Já podes iniciar sessão.";

                        loginMessage.className = "message success";

                    } catch (error) {

                        message.textContent =
                            "Erro de ligação ao servidor.";

                        message.className = "message error";

                    } finally {

                        button.disabled = false;
                        button.textContent = "REGISTAR";
                    }
                });

            // ==========================================
            // AUTORIZAR COMPUTADOR
            // ==========================================

            async function approveLogin() {

                const button = document.getElementById("approve-button");

                const rejectButton = document.getElementById(
                    "reject-button"
                );

                const message = document.getElementById(
                    "authorization-message"
                );

                button.disabled = true;
                rejectButton.disabled = true;

                button.textContent = "A AUTORIZAR...";

                try {

                    const response = await fetch(
                        "/qr-login/approve-web",
                        {
                            method: "POST",
                            credentials: "same-origin",

                            headers: {
                                "Content-Type": "application/json"
                            },

                            body: JSON.stringify({
                                qr_token: qrToken
                            })
                        }
                    );

                    const data = await response.json();

                    if (
                        !response.ok ||
                        data.status !== "ok"
                    ) {

                        message.textContent =
                            data.msg || "Não foi possível autorizar.";

                        message.className = "message error";

                        button.disabled = false;
                        rejectButton.disabled = false;

                        button.textContent = "AUTORIZAR ENTRADA";

                        return;
                    }

                    showFinished(
                        "Acesso autorizado!",
                        "A tua conta está agora ligada. Podes abrir a AERON Web neste telemóvel."
                    );

                    document.getElementById(
                        "open-aeron-button"
                    ).classList.remove("hidden");

                } catch (error) {

                    message.textContent =
                        "Erro de ligação. Tenta novamente.";

                    message.className = "message error";

                    button.disabled = false;
                    rejectButton.disabled = false;

                    button.textContent = "AUTORIZAR ENTRADA";
                }
            }

            // ==========================================
            // RECUSAR COMPUTADOR
            // ==========================================

            async function rejectLogin() {

                const button = document.getElementById("reject-button");

                button.disabled = true;

                try {

                    const response = await fetch(
                        "/qr-login/reject-web",
                        {
                            method: "POST",
                            credentials: "same-origin",

                            headers: {
                                "Content-Type": "application/json"
                            },

                            body: JSON.stringify({
                                qr_token: qrToken
                            })
                        }
                    );

                    const data = await response.json();

                    if (!response.ok) {

                        showFinished(
                            "Não foi possível recusar",
                            data.msg || "Tenta novamente."
                        );

                        document.getElementById(
                            "return-button"
                        ).classList.remove("hidden");

                        return;
                    }

                    showFinished(
                        "Pedido recusado",
                        "O computador não terá acesso à tua conta."
                    );

                } catch (error) {

                    showFinished(
                        "Erro de ligação",
                        "Não foi possível contactar a AERON."
                    );
                }
            }

            // ==========================================
            // VERIFICAÇÃO INICIAL
            // ==========================================

            checkAccount();

        </script>

    </body>
    </html>
    """

    response = app.make_response(
        render_template_string(
            html,
            token=token
        )
    )

    response.headers["Cache-Control"] = (
        "no-store, no-cache, must-revalidate"
    )

    response.headers["Pragma"] = "no-cache"
    response.headers["Referrer-Policy"] = "no-referrer"

    return response
# -----------------------------------------------------
# 4. AUTORIZAR LOGIN PELO CLIENTE AUTENTICADO
# -----------------------------------------------------

@app.route(
    "/qr-login/approve",
    methods=["POST"]
)
def qr_login_approve():

    user = obter_sessao_autenticada()

    if not user:

        return jsonify(
            status="error",
            msg="Precisas de iniciar sessão no telemóvel."
        ), 401

    data = request.get_json(silent=True) or {}

    qr_token = data.get("qr_token", "")

    if not qr_token:

        return jsonify(
            status="error",
            msg="Código QR em falta."
        ), 400

    pedido = QRLoginRequest.query.filter_by(
        token_hash=gerar_hash_qr(qr_token)
    ).first()

    if not pedido:

        return jsonify(
            status="error",
            msg="Pedido QR não encontrado."
        ), 404

    pedido = obter_pedido_qr(pedido.id)

    if not pedido or pedido.status != "pending":

        return jsonify(
            status="error",
            msg="Este pedido já não pode ser autorizado."
        ), 409

    pedido.user_id = user.id
    pedido.status = "approved"
    pedido.approved_at = datetime.utcnow()

    try:

        db.session.commit()

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro ao autorizar QR."
        )

        return jsonify(
            status="error",
            msg="Não foi possível autorizar o login."
        ), 500

    return jsonify(
        status="ok",
        msg="Login autorizado com sucesso."
    ), 200


# -----------------------------------------------------
# 5. RECUSAR LOGIN PELO CLIENTE AUTENTICADO
# -----------------------------------------------------

@app.route(
    "/qr-login/reject",
    methods=["POST"]
)
def qr_login_reject():

    user = obter_sessao_autenticada()

    if not user:

        return jsonify(
            status="error",
            msg="Sessão não autenticada."
        ), 401

    data = request.get_json(silent=True) or {}

    qr_token = data.get("qr_token", "")

    if not qr_token:

        return jsonify(
            status="error",
            msg="Código QR em falta."
        ), 400

    pedido = QRLoginRequest.query.filter_by(
        token_hash=gerar_hash_qr(qr_token)
    ).first()

    if not pedido:

        return jsonify(
            status="error",
            msg="Pedido QR não encontrado."
        ), 404

    pedido = obter_pedido_qr(pedido.id)

    if not pedido or pedido.status != "pending":

        return jsonify(
            status="error",
            msg="Este pedido já não está pendente."
        ), 409

    pedido.status = "rejected"

    try:

        db.session.commit()

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro ao recusar QR."
        )

        return jsonify(
            status="error",
            msg="Não foi possível recusar o pedido."
        ), 500

    return jsonify(
        status="ok",
        msg="Pedido recusado."
    ), 200


# -----------------------------------------------------
# 6. COMPUTADOR CONSULTA ESTADO DO QR
# -----------------------------------------------------

@app.route(
    "/qr-login/status/<pedido_id>",
    methods=["POST"]
)
def qr_login_status(pedido_id):

    data = request.get_json(silent=True) or {}

    poll_token = data.get("poll_token", "")

    if not poll_token:

        return jsonify(
            status="error",
            msg="Token de consulta em falta."
        ), 400

    pedido = obter_pedido_qr(pedido_id)

    if not pedido:

        return jsonify(
            status="error",
            msg="Pedido não encontrado."
        ), 404

    hash_recebido = gerar_hash_qr(poll_token)

    if not secrets.compare_digest(
        hash_recebido,
        pedido.poll_token_hash
    ):

        return jsonify(
            status="error",
            msg="Token de consulta inválido."
        ), 403

    if pedido.status == "pending":
        return jsonify(status="pending"), 200

    if pedido.status == "rejected":
        return jsonify(status="rejected"), 200

    if pedido.status == "expired":
        return jsonify(status="expired"), 200

    if pedido.status == "used":
        return jsonify(status="used"), 200

    if pedido.status == "approved":

        user = db.session.get(
            User,
            pedido.user_id
        )

        if (
            not user
            or getattr(user, "apagado", False)
            or getattr(user, "banido", False)
            or getattr(user, "bloqueado", False)
            or not getattr(user, "ativo", True)
        ):

            pedido.status = "rejected"

            try:
                db.session.commit()

            except Exception:
                db.session.rollback()

            return jsonify(
                status="error",
                msg="Esta conta não pode iniciar sessão."
            ), 403

        novo_token = secrets.token_hex(32)

        nova_sessao = UserSession(
            user_id=user.id,
            session_token=novo_token,
            platform="AERON Desktop - QR",
            ip_address=request.remote_addr,
            location="Desconhecida",
            remember_me=False,
            active=True
        )

        try:

            db.session.add(nova_sessao)

            pedido.status = "used"
            pedido.used_at = datetime.utcnow()

            db.session.commit()

        except Exception:

            db.session.rollback()

            app.logger.exception(
                "Erro ao concluir login QR."
            )

            return jsonify(
                status="error",
                msg="Não foi possível concluir o login."
            ), 500

        return jsonify(
            status="ok",
            id=user.id,
            username=user.username,
            email=user.email,
            avatar=normalizar_avatar_aeron(user.avatar),
            banner=user.banner,
            moedas=user.moedas,
            role=user.role,
            session_token=novo_token,
            remember_me=False,
            avatares_comprados=obter_lista_json(
                getattr(user, "avatares_comprados", "[]")
            ),
            banners_comprados=obter_lista_json(
                getattr(user, "banners_comprados", "[]")
            )
        ), 200

    return jsonify(
        status="error",
        msg="Estado desconhecido."
    ), 400


# -----------------------------------------------------
# 7. IDENTIFICAR CONTA NO TELEMÓVEL
# -----------------------------------------------------

@app.route(
    "/qr-login/me",
    methods=["GET"]
)
def qr_login_me():

    user = obter_utilizador_sessao_mobile()

    if not user:

        return jsonify(
            status="error",
            msg="Não tens sessão iniciada."
        ), 401

    avatar = normalizar_avatar_aeron(
        user.avatar
    )

    return jsonify(
        status="ok",
        id=user.id,
        username=user.username,
        avatar=avatar,
        nome=getattr(user, "nome", None),
        bio=getattr(user, "bio", None)
    ), 200


# -----------------------------------------------------
# 8. AUTORIZAR QR PELO NAVEGADOR
# -----------------------------------------------------

@app.route(
    "/qr-login/approve-web",
    methods=["POST"]
)
def qr_login_approve_web():

    user = obter_utilizador_sessao_mobile()

    if not user:

        return jsonify(
            status="error",
            msg="Inicia sessão primeiro."
        ), 401

    data = request.get_json(silent=True) or {}

    qr_token = data.get("qr_token", "")

    if not qr_token:

        return jsonify(
            status="error",
            msg="Código QR em falta."
        ), 400

    pedido = QRLoginRequest.query.filter_by(
        token_hash=gerar_hash_qr(qr_token)
    ).first()

    if not pedido:

        return jsonify(
            status="error",
            msg="QR Code inválido."
        ), 404

    pedido = obter_pedido_qr(pedido.id)

    if not pedido or pedido.status != "pending":

        return jsonify(
            status="error",
            msg="Este QR Code já não está disponível."
        ), 409

    pedido.user_id = user.id
    pedido.status = "approved"
    pedido.approved_at = datetime.utcnow()

    try:

        db.session.commit()

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro na autorização web do QR."
        )

        return jsonify(
            status="error",
            msg="Não foi possível autorizar."
        ), 500

    return jsonify(
        status="ok",
        msg="Login autorizado."
    ), 200


# -----------------------------------------------------
# 9. RECUSAR QR PELO NAVEGADOR
# -----------------------------------------------------

@app.route(
    "/qr-login/reject-web",
    methods=["POST"]
)
def qr_login_reject_web():

    user = obter_utilizador_sessao_mobile()

    if not user:

        return jsonify(
            status="error",
            msg="Inicia sessão primeiro."
        ), 401

    data = request.get_json(silent=True) or {}

    qr_token = data.get("qr_token", "")

    if not qr_token:

        return jsonify(
            status="error",
            msg="Código QR em falta."
        ), 400

    pedido = QRLoginRequest.query.filter_by(
        token_hash=gerar_hash_qr(qr_token)
    ).first()

    if not pedido:

        return jsonify(
            status="error",
            msg="QR Code inválido."
        ), 404

    pedido = obter_pedido_qr(pedido.id)

    if not pedido or pedido.status != "pending":

        return jsonify(
            status="error",
            msg="Este QR Code já não está disponível."
        ), 409

    pedido.status = "rejected"

    try:

        db.session.commit()

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro ao recusar QR pelo navegador."
        )

        return jsonify(
            status="error",
            msg="Não foi possível recusar o pedido."
        ), 500

    return jsonify(
        status="ok",
        msg="Pedido recusado."
    ), 200


# =====================================================
#               FIM DO AERON QR LOGIN
# =====================================================


# =====================================================
#                 AERON MOBILE
# =====================================================

import os
import json
import html
import smtplib

from email.message import EmailMessage
from datetime import datetime, timedelta
from urllib.parse import quote

from flask import (
    request,
    jsonify,
    render_template_string,
    redirect,
    session,
    send_from_directory
)

from werkzeug.utils import safe_join


app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(days=30)


# =====================================================
# AUXILIARES
# =====================================================

def mobile_user_atual():

    user_id = session.get("user_id")

    if not user_id:
        return None

    user = db.session.get(User, user_id)

    if not user:
        return None

    if (
        getattr(user, "apagado", False)
        or getattr(user, "banido", False)
        or getattr(user, "bloqueado", False)
        or not getattr(user, "ativo", True)
        or getattr(user, "desativado_em", None) is not None
    ):
        return None

    return user


def mobile_url_avatar(valor):

    valor = str(valor or "").strip()

    if not valor:
        return "/static/avatars/default.png"

    if valor.startswith(("http://", "https://")):
        return valor

    if valor.startswith("/"):
        return valor

    valor = valor.replace("\\", "/")

    if valor.startswith("static/avatars/"):
        valor = valor.replace("static/avatars/", "", 1)

    elif valor.startswith("avatars/"):
        valor = valor.replace("avatars/", "", 1)

    elif valor.startswith("static/"):
        valor = valor.replace("static/", "", 1)

    return "/avatar/" + quote(valor)


def mobile_url_banner(valor):

    valor = str(valor or "").strip()

    if not valor:
        return ""

    if valor.startswith(("http://", "https://", "/")):
        return valor

    if valor.startswith("static/banners/"):
        valor = valor.replace("static/banners/", "", 1)

    elif valor.startswith("banners/"):
        valor = valor.replace("banners/", "", 1)

    elif valor.startswith("static/"):
        valor = valor.replace("static/", "", 1)

    return "/banner/" + quote(valor)


def mobile_privacidade(user):

    privado = getattr(user, "perfil_privado", None)

    if privado is not None:
        return "privada" if bool(privado) else "publica"

    publico = getattr(user, "mostrar_publicamente", None)

    if publico is None:
        publico = getattr(user, "mostrar_jpublicamente", True)

    return "publica" if bool(publico) else "privada"


def mobile_email_envio(destino, assunto, corpo_html):

    # IMPORTANTE:
    # Os nomes têm de corresponder às variáveis do Render.

    email_user = os.environ.get("EMAIL_USER")
    email_pass = os.environ.get("EMAIL_PASS")

    if not email_user or not email_pass:
        raise RuntimeError(
            "EMAIL_USER ou EMAIL_PASS não estão configurados no Render."
        )

    msg = EmailMessage()

    msg["From"] = f"AERON <{email_user}>"
    msg["To"] = destino
    msg["Subject"] = assunto

    msg.set_content(
        "Este email contém conteúdo HTML. "
        "Abre-o num cliente de email compatível."
    )

    msg.add_alternative(
        corpo_html,
        subtype="html"
    )

    with smtplib.SMTP_SSL(
        "smtp.gmail.com",
        465,
        timeout=30
    ) as smtp:

        smtp.login(email_user, email_pass)
        smtp.send_message(msg)


# =====================================================
# IDENTIFICAR UTILIZADOR
# =====================================================

def _aeron_garage_payload(user_id, collection):
    """Lê uma coleção do utilizador sem depender do painel AERON AUTO."""
    try:
        # db.create_all() não apaga dados; checkfirst também protege instalações
        # onde a tabela ainda não tenha sido criada.
        GarageVehicle.__table__.create(bind=db.engine, checkfirst=True)
        rows = (GarageVehicle.query
                .filter_by(user_id=user_id, collection=collection)
                .order_by(GarageVehicle.created_at.desc())
                .all())
        return [{
            "id": x.id,
            "collection": x.collection,
            "make": x.make,
            "model": x.model,
            "year": x.year,
            "version": x.version,
            "description": x.description,
            "photo_url": x.photo_url,
            "photo_source_url": x.photo_source_url,
            "is_public": x.is_public,
            "created_at": x.created_at.isoformat() if x.created_at else None
        } for x in rows]
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao carregar a coleção %s do utilizador %s", collection, user_id)
        return None

@app.route("/mobile/me", methods=["GET"])
def mobile_me():

    user = mobile_user_atual()

    if not user:
        session.clear()

        return jsonify(
            status="error",
            msg="Sessão inválida ou conta indisponível."
        ), 401

    return jsonify({
        "status": "ok",
        "id": user.id,
        "username": user.username,
        "nome": getattr(user, "nome", "") or "",
        "apelido": getattr(user, "nome", "") or "",
        "bio": getattr(user, "bio", "") or "",
        "avatar": mobile_url_avatar(user.avatar),
        "banner": mobile_url_banner(user.banner),
        "moedas": getattr(user, "moedas", 0) or 0,
        "verified": _aeron_atualizar_selo_verificado(user),
        "role": getattr(user, "role", "user") or "user",
        "public_role": ((getattr(UserProfileExtra.query.filter_by(user_id=user.id).first(), "public_role", None)) if UserProfileExtra.query.filter_by(user_id=user.id).first() else None),
        "professional_account": bool(getattr(UserProfileExtra.query.filter_by(user_id=user.id).first(), "professional_account", False)) if UserProfileExtra.query.filter_by(user_id=user.id).first() else False,
        "professional_category": getattr(UserProfileExtra.query.filter_by(user_id=user.id).first(), "professional_category", None) if UserProfileExtra.query.filter_by(user_id=user.id).first() else None,
        "email": getattr(user, "email", "") or "",
        "email_recuperacao": (
            getattr(user, "email_recuperacao", "") or ""
        ),
        # Enviar as coleções juntamente com o perfil evita chamadas paralelas
        # que, na versão desktop, podiam ficar presas em carregamento.
        "garage": _aeron_garage_payload(user.id, "owned") or [],
        "wishlist": _aeron_garage_payload(user.id, "wishlist") or [],
        "privacidade": mobile_privacidade(user)
    }), 200


@app.route("/qr-login/preview/<token>", methods=["GET"])
def qr_login_preview(token):
    """Devolve os dados do pedido QR para o leitor autenticado da AERON."""
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Inicia sessão na AERON antes de autorizar."), 401

    pedido = QRLoginRequest.query.filter_by(token_hash=gerar_hash_qr(token)).first()
    if not pedido:
        return jsonify(status="error", msg="Código QR inválido ou inexistente."), 404
    pedido = obter_pedido_qr(pedido.id)
    if not pedido or pedido.status != "pending":
        return jsonify(status="error", msg="Este pedido QR já não está disponível."), 410

    return jsonify(
        status="ok",
        request_id=pedido.id,
        account={
            "id": user.id,
            "username": user.username,
            "nome": getattr(user, "nome", "") or user.username,
            "avatar": mobile_url_avatar(user.avatar)
        },
        request={"type": "AERON_LOGIN", "expires_at": pedido.expires_at.isoformat() if pedido.expires_at else None}
    ), 200


@app.route("/mobile/privacy/toggle", methods=["POST"])
def mobile_privacy_toggle():
    user = mobile_user_atual()
    if not user:
        session.clear()
        return jsonify(status="error", msg="Sessão inválida."), 401

    data = request.get_json(silent=True) or {}
    privado = data.get("private")
    if not isinstance(privado, bool):
        return jsonify(status="error", msg="Estado de privacidade inválido."), 400

    try:
        # Mantém os campos históricos sincronizados para compatibilidade
        # com as restantes rotas do AERON.
        user.perfil_privado = privado
        user.mostrar_publicamente = not privado
        user.mostrar_jpublicamente = not privado
        db.session.commit()
        return jsonify(
            status="ok",
            privacidade="privada" if privado else "publica",
            private=privado,
            msg="Conta privada ativada." if privado else "Conta pública ativada."
        ), 200
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao alterar privacidade da conta mobile.")
        return jsonify(status="error", msg="Não foi possível alterar a privacidade."), 500


# =====================================================
# GUARDAR SESSÃO NO TELEMÓVEL
# =====================================================

@app.route("/mobile/remember", methods=["POST"])
def mobile_remember():

    user = mobile_user_atual()

    if not user:
        session.clear()

        return jsonify(
            status="error",
            msg="Sessão inválida."
        ), 401

    session.permanent = True

    token = session.get("session_token")

    if token:

        try:

            sessao_db = UserSession.query.filter_by(
                session_token=token,
                user_id=user.id,
                active=True
            ).first()

            if sessao_db:
                sessao_db.remember_me = True
                db.session.commit()

        except Exception:

            db.session.rollback()

            app.logger.exception(
                "Erro ao guardar sessão mobile."
            )

    return jsonify(
        status="ok",
        msg="Conta guardada neste dispositivo."
    ), 200


# =====================================================
# LOGIN MOBILE
# =====================================================

@app.route("/mobile", methods=["GET"])
@app.route("/mobile/", methods=["GET"])
def aeron_mobile():

    user = mobile_user_atual()

    if user:
        return redirect("/desktop/home" if request.args.get("layout") == "desktop" else "/mobile/home")

    if session.get("user_id"):
        session.clear()

    html_login = """
    <!DOCTYPE html>
    <html lang="pt">

    <head>

        <meta charset="UTF-8">

        <meta name="viewport"
              content="width=device-width, initial-scale=1">

        <meta name="theme-color" content="#080d18">

        <link rel="icon" type="image/png" href="/static/LOGO/AERON.png">

        <title>AERON</title>

        <style>

            * {
                box-sizing: border-box;
                margin: 0;
                padding: 0;
                font-family: Arial, sans-serif;
            }

            body {
                min-height: 100vh;
                background: #080d18;
                color: white;
                display: flex;
                align-items: center;
                justify-content: center;
                padding: 20px;
            }

            .container {
                width: 100%;
                max-width: 420px;
            }

            .logo {
                text-align: center;
                margin-bottom: 30px;
            }

            .logo img {
                width: 90px;
                height: 90px;
                object-fit: contain;
            }

            .logo h1 {
                color: #d4af37;
                font-size: 35px;
                letter-spacing: 7px;
            }

            .logo p {
                color: #94a3b8;
                font-size: 10px;
                letter-spacing: 3px;
                margin-top: 8px;
            }

            .card {
                background: #111827;
                border: 1px solid #263247;
                border-radius: 20px;
                padding: 25px;
            }

            h2 {
                margin-bottom: 10px;
                font-size: 22px;
            }

            .description {
                color: #94a3b8;
                font-size: 13px;
                line-height: 1.6;
                margin-bottom: 25px;
            }

            label {
                display: block;
                margin-bottom: 8px;
                font-size: 13px;
                color: #cbd5e1;
            }

            input {
                width: 100%;
                padding: 14px;
                margin-bottom: 17px;
                border-radius: 10px;
                border: 1px solid #334155;
                background: #080d18;
                color: white;
                outline: none;
            }

            input:focus {
                border-color: #d4af37;
            }

            button {
                width: 100%;
                padding: 15px;
                background: #d4af37;
                color: #080d18;
                border: none;
                border-radius: 10px;
                font-weight: bold;
                cursor: pointer;
            }

            button:disabled {
                opacity: .5;
            }

            .register-button, .secondary {
                margin-top: 12px;
                background: transparent;
                color: #d6b65b;
                border: 1px solid #d6b65b;
            }

            .register-rule{margin:-7px 0 15px;border:1px solid #334b6b;border-radius:9px;background:#0b1423;color:#cbd5e1;font-size:11px}
            .register-rule summary{padding:10px 12px;cursor:pointer;color:#8bbcff;font-weight:800;letter-spacing:.35px;list-style-position:inside}
            .register-rule div{padding:0 13px 12px;line-height:1.65;color:#cbd5e1}
            .birth-label{display:block;margin:4px 0 8px;color:#cbd5e1;font-size:13px;font-weight:700}
            .register-age-note{font-size:11px;color:#94a3b8;margin:5px 0 16px}
            .hidden { display: none !important; }
            #recovery-link { display: none; }

            .message {
                min-height: 20px;
                margin-top: 14px;
                text-align: center;
                color: #f87171;
                font-size: 13px;
            }

            .footer {
                text-align: center;
                color: #64748b;
                margin-top: 25px;
                font-size: 11px;
            }

            @media(min-width:900px) {
                .container { max-width: 500px; }
                .card { padding: 34px 38px; }
                .logo img { width: 110px; height: 110px; }
                .logo h1 { font-size: 42px; }
            }

        .legal-start-links{position:fixed;top:12px;left:12px;right:12px;display:flex;justify-content:center;gap:12px;flex-wrap:wrap;z-index:10}.legal-start-links a{font-size:11px;color:#8fc5ff;text-decoration:none;padding:7px 9px;border:1px solid #29496b;border-radius:8px;background:#081629}.password-field{position:relative;display:flex;align-items:center}.password-field input{width:100%;padding-right:48px!important}.password-eye{position:absolute;right:9px;top:50%;transform:translateY(-50%);border:0;background:transparent;color:#9fcaff;cursor:pointer;font-size:18px;padding:8px}.register-doc-links{display:flex;gap:10px;flex-wrap:wrap;margin:12px 0;font-size:12px}.register-doc-links a{color:#8fc5ff;text-decoration:underline}.google-login{display:flex;align-items:center;justify-content:center;gap:10px;width:100%;margin-top:12px;padding:13px;border:1px solid #8da7c7;border-radius:10px;background:#f8fafc;color:#172033;text-decoration:none;font-size:14px;font-weight:700}.google-g{font-size:19px;font-weight:900;color:#4285f4}.google-logo{flex:0 0 21px;display:block}</style>

    </head>

    <body>

        <nav class="legal-start-links" aria-label="Documentos AERON"><a href="/desktop/terms">Termos e Condições</a><a href="/desktop/community-rules">Regras da Comunidade</a><a href="/desktop/ai-terms">Regras e Termos AI</a></nav>

        <main class="container">

            <div class="logo">

                <img src="/static/LOGO/AERON.png"
                     alt="AERON"
                     onerror="this.style.display='none'">

                <h1>AERON</h1>

                <p>MASTERING PERFORMANCE</p>

            </div>

            <div class="card">

                <h2>Bem-vindo de volta</h2>

                <p class="description">
                    Entra na tua conta e acompanha a comunidade automóvel.
                </p>

                <form id="login-form">

                    <label>Username ou email</label>

                    <input
                        id="username"
                        type="text"
                        autocomplete="username"
                        required
                    >

                    <label>Palavra-passe</label>

                    <input
                        id="password"
                        type="password"
                        autocomplete="current-password"
                        required
                    >

                    <button id="login-button" type="submit">
                        ENTRAR NA AERON
                    </button>

                </form>

                <a class="google-login" href="/login/google?next=/mobile/home" rel="noopener noreferrer"><svg class="google-logo" viewBox="0 0 48 48" aria-label="Google" role="img" width="21" height="21"><path fill="#EA4335" d="M24 9.5c3.54 0 6.71 1.22 9.21 3.6l6.85-6.85C35.9 2.38 30.47 0 24 0 14.62 0 6.51 5.38 2.56 13.22l7.98 6.19C12.43 13.72 17.74 9.5 24 9.5z"/><path fill="#4285F4" d="M46.98 24.55c0-1.57-.15-3.09-.38-4.55H24v9.02h12.94c-.58 2.96-2.26 5.48-4.72 7.18l7.62 5.91c4.45-4.11 7.14-10.16 7.14-17.56z"/><path fill="#FBBC05" d="M10.53 28.59a14.4 14.4 0 0 1 0-9.18l-7.98-6.19a24 24 0 0 0 0 21.56l7.98-6.19z"/><path fill="#34A853" d="M24 48c6.48 0 11.93-2.13 15.91-5.89l-7.62-5.91c-2.12 1.42-4.84 2.26-8.29 2.26-6.26 0-11.57-4.22-13.47-9.91l-7.98 6.19C6.51 42.62 14.62 48 24 48z"/></svg><span>Continuar com Google</span></a>
                <p id="message" class="message"></p>
                <p id="recovery-link" style="text-align:center;margin-top:16px;font-size:13px">
                    <a href="/recuperacao" style="color:#d6b65b;text-decoration:none">Esqueceste-te do username ou da palavra-passe?</a>
                </p>
                <button type="button" id="open-register" class="register-button" onclick="mostrarRegisto()">REGISTAR</button>
            </div>

            <div class="card hidden" id="register-card" style="margin-top:16px">
                <section id="register-section">
                    <h2>Registar</h2>
                    <p class="description">Junta-te à comunidade automóvel AERON. Cria a tua conta para começares a participar.</p>
                    <form id="register-form">
                        <div class="register-field">
                            <label for="register-username">Nome de utilizador</label>
                            <input type="text" id="register-username" placeholder="Escolhe um nome de utilizador" maxlength="15" autocomplete="username" required>
                            <details class="register-rule"><summary>REGRAS DE NOME DE UTILIZADOR</summary><div>Entre 4 e 15 caracteres; apenas letras, números, pontos e underscores; pelo menos 4 letras. O nome deve ser único e não pode incluir conteúdo ofensivo.</div></details>
                        </div>
                        <div class="register-field">
                            <label for="register-email">Email</label>
                            <input type="email" id="register-email" placeholder="O teu endereço de email" maxlength="120" autocomplete="email" required>
                        </div>
                        <div class="register-field">
                            <label for="register-password">Password</label>
                            <div class="password-field"><input type="password" id="register-password" placeholder="Cria uma password segura" maxlength="30" autocomplete="new-password" required><button type="button" class="password-eye" aria-label="Mostrar password" onclick="toggleAeronPassword('register-password',this)">◉</button></div>
                            <details class="register-rule"><summary>REGRAS DA PASSWORD</summary><div>Entre 8 e 30 caracteres, com pelo menos uma letra maiúscula, uma minúscula, um número e um símbolo especial. Evita utilizar passwords que já uses noutros serviços.</div></details>
                        </div>
                        <div class="register-field">
                            <label class="birth-label" for="register-birth">Data de nascimento</label>
                            <input type="date" id="register-birth" required>
                            <p class="register-age-note">A criação de conta exige idade mínima de 18 anos.</p>
                        </div>
                        <div class="register-captcha" style="background:#0b1220;border:1px solid #334155;border-radius:12px;padding:14px;margin:12px 0">
                            <label for="register-captcha-answer" id="register-captcha-question">A carregar captcha...</label>
                            <input type="text" id="register-captcha-answer" inputmode="numeric" autocomplete="off" placeholder="Resposta do captcha" required>
                            <button type="button" class="secondary" onclick="carregarCaptcha()">↻ Atualizar captcha</button>
                        </div>
                        <button type="submit" class="gold-button" id="register-button">REGISTAR</button>
                    </form>
                    <p id="register-message" class="message"></p>
                    <button type="button" class="secondary" onclick="mostrarLogin()">← Voltar ao login</button>
                </section>
            </div>

            <div class="footer">
                AERON © 2026 · MASTERING PERFORMANCE
            </div>

        </main>

        <script>

            const form = document.getElementById("login-form");
            const message = document.getElementById("message");
            const button = document.getElementById("login-button");
            const desktopMode = new URLSearchParams(window.location.search).get("layout") === "desktop";

            function toggleAeronPassword(id,btn){const el=document.getElementById(id);if(!el)return;const show=el.type==='password';el.type=show?'text':'password';btn.textContent=show?'◎':'◉';btn.setAttribute('aria-label',show?'Ocultar password':'Mostrar password');}

            function mostrarRegisto() {
                document.getElementById("register-card").classList.remove("hidden");
                document.querySelector(".container > .card").classList.add("hidden");
                carregarCaptcha();
                document.getElementById("register-card").scrollIntoView({behavior:"smooth",block:"start"});
            }

            function mostrarLogin() {
                document.getElementById("register-card").classList.add("hidden");
                document.querySelector(".container > .card").classList.remove("hidden");
                document.getElementById("message").textContent = "";
                window.scrollTo({top:0,behavior:"smooth"});
            }

            async function carregarCaptcha() {
                const question = document.getElementById("register-captcha-question");
                const answer = document.getElementById("register-captcha-answer");
                question.textContent = "A gerar desafio...";
                answer.value = "";
                try {
                    const response = await fetch("/api/register-captcha",{credentials:"same-origin",cache:"no-store"});
                    const data = await response.json();
                    if (!response.ok || data.status !== "ok") throw new Error("captcha");
                    question.textContent = data.question;
                } catch (error) {
                    question.textContent = "Não foi possível gerar o captcha. Atualiza.";
                }
            }

            document.getElementById("register-form").addEventListener("submit", async function(event) {
                event.preventDefault();
                const message = document.getElementById("register-message");
                const button = document.getElementById("register-button");
                const username = document.getElementById("register-username").value.trim().toLowerCase();
                const email = document.getElementById("register-email").value.trim().toLowerCase();
                const password = document.getElementById("register-password").value;
                const nascimento = document.getElementById("register-birth").value;
                const captchaAnswer = document.getElementById("register-captcha-answer").value.trim();

                if (!username || !email || !password || !nascimento || !captchaAnswer) {
                    message.textContent = "Preenche todos os campos, incluindo o captcha.";
                    return;
                }
                button.disabled = true;
                button.textContent = "A CRIAR CONTA...";
                message.textContent = "A validar os teus dados...";
                try {
                    const response = await fetch("/mobile/register",{
                        method:"POST",credentials:"same-origin",
                        headers:{"Content-Type":"application/json"},
                        body:JSON.stringify({username,email,password,data_nascimento:nascimento,captcha_answer:captchaAnswer})
                    });
                    const data = await response.json();
                    if (!response.ok || data.status !== "ok") {
                        message.textContent = data.msg || "Não foi possível criar a conta.";
                        await carregarCaptcha();
                        return;
                    }
                    document.getElementById("register-form").reset();
                    document.getElementById("username").value = username;
                    mostrarLogin();
                    document.getElementById("message").textContent = "Conta criada com sucesso! Já podes iniciar sessão.";
                } catch (error) {
                    message.textContent = "Erro de ligação ao servidor.";
                    await carregarCaptcha();
                } finally {
                    button.disabled = false;
                    button.textContent = "REGISTAR";
                }
            });

            form.addEventListener("submit", async function(event) {

                event.preventDefault();

                button.disabled = true;
                button.textContent = "A AUTENTICAR...";
                message.textContent = "";

                try {

                    const response = await fetch("/login", {
                        method: "POST",
                        credentials: "same-origin",
                        headers: {
                            "Content-Type": "application/json"
                        },
                        body: JSON.stringify({
                            username: document.getElementById("username").value.trim(),
                            password: document.getElementById("password").value,
                            remember_me: false,
                            platform: desktopMode ? "AERON Web" : "AERON Mobile"
                        })
                    });

                    const data = await response.json();

                    if (!response.ok || data.status !== "ok") {

                        message.textContent =
                            data.msg || "Não foi possível iniciar sessão.";

                        button.disabled = false;
                        button.textContent = "ENTRAR NA AERON";

                        return;
                    }

                    try {
                        const saved = JSON.parse(localStorage.getItem("aeron_saved_accounts") || "[]");
                        const currentName = String(data.username || document.getElementById("username").value).trim();
                        const nextSaved = [currentName, ...saved.filter(x => String(x).toLowerCase() !== currentName.toLowerCase())].slice(0, 5);
                        localStorage.setItem("aeron_saved_accounts", JSON.stringify(nextSaved));
                    } catch (storageError) { console.warn("Não foi possível guardar a lista local de contas.", storageError); }
                    document.getElementById("password").value = "";

                    const guardar = confirm(
                        "Queres guardar a tua conta neste telemóvel?"
                    );

                    if (guardar) {

                        const rememberResponse = await fetch(
                            "/mobile/remember",
                            {
                                method: "POST",
                                credentials: "same-origin"
                            }
                        );

                        if (!rememberResponse.ok) {
                            console.warn("Não foi possível guardar a sessão.");
                        }
                    }

                    window.location.replace(desktopMode ? "/desktop/home" : "/mobile/home");

                } catch (error) {

                    console.error(error);

                    message.textContent = "Erro de ligação ao servidor.";

                    button.disabled = false;
                    button.textContent = "ENTRAR NA AERON";
                }

            });

        </script>

    </body>
    </html>
    """

    public_header = "<header class=\"aeron-public-header\"><a href=\"/mobile/\" class=\"aeron-public-brand\"><img src=\"/static/LOGO/AERON.png\" alt=\"\"><span>AERON</span></a><details class=\"aeron-public-menu\"><summary>⋮</summary><nav><a href=\"/desktop/terms\">Termos e Condições</a><a href=\"/desktop/community-rules\">Regras da Comunidade</a><a href=\"/desktop/ai-terms\">Regras e Termos AI</a><a href=\"/desktop/info\">Site Informativo</a></nav></details></header>"
    public_css = "<style>.legal-start-links{display:none!important}.aeron-public-header{position:fixed;top:0;left:0;right:0;height:64px;padding:0 18px;display:flex;align-items:center;justify-content:space-between;background:#080f1e;border-bottom:1px solid #293d59;z-index:10000}.aeron-public-brand{display:flex;align-items:center;gap:9px;color:#e3c66e;text-decoration:none;font-weight:900;letter-spacing:3px;font-size:19px}.aeron-public-brand img{width:38px;height:38px;object-fit:contain}.aeron-public-menu{position:relative}.aeron-public-menu summary{list-style:none;cursor:pointer;width:42px;height:42px;display:grid;place-items:center;border:1px solid #344966;border-radius:12px;background:#17243a;color:#f1d77e;font-size:26px}.aeron-public-menu nav{position:absolute;right:0;top:49px;width:min(280px,86vw);padding:8px;background:#111d31;border:1px solid #344966;border-radius:14px;box-shadow:0 18px 50px #000b;display:grid}.aeron-public-menu nav a{padding:13px;color:#e4edf9;text-decoration:none;font-size:13px}body{padding-top:74px!important}@media(min-width:1051px){.aeron-public-header{display:none!important}}</style>"
    html_login = html_login.replace("<body>", "<body>" + public_header + public_css, 1)
    response = app.make_response(
        render_template_string(html_login)
    )

    response.headers["Cache-Control"] = "no-store"

    return response



# =====================================================
# AERON MOBILE — PERFIL, AVATARES, NOTIFICAÇÕES, AMIGOS,
# MENSAGENS E AERON AI
# =====================================================

@app.route("/mobile/profile/update", methods=["POST"])
def mobile_profile_update():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401

    data = request.get_json(silent=True) or {}
    nome = data.get("nome", getattr(user, "nome", "") or "")
    bio = data.get("bio", getattr(user, "bio", "") or "")

    if not isinstance(nome, str) or not isinstance(bio, str):
        return jsonify(status="error", msg="Dados do perfil inválidos."), 400

    nome = nome.strip()
    bio = bio.strip()
    if len(nome) > 120:
        return jsonify(status="error", msg="O nome não pode exceder 120 caracteres."), 400
    if len(bio) > 175:
        return jsonify(status="error", msg="A biografia não pode exceder 175 caracteres."), 400

    try:
        user.nome = nome
        user.bio = bio
        db.session.commit()
        return jsonify(status="ok", nome=user.nome or "", bio=user.bio or ""), 200
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao atualizar perfil mobile")
        return jsonify(status="error", msg="Não foi possível guardar o perfil."), 500


@app.route("/mobile/banners/list", methods=["GET"])
def mobile_banner_list():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401

    try:
        comprados = json.loads(user.banners_comprados or "[]")
        if not isinstance(comprados, list):
            comprados = []
    except (TypeError, ValueError):
        comprados = []

    banners = []
    pasta = os.path.join(BASE_DIR, "static", "banners")
    for banner_id in BANNERS_LOJA:
        existe = any(
            os.path.isfile(os.path.join(pasta, banner_id + ext))
            for ext in (".png", ".jpg", ".jpeg")
        )
        banners.append({
            "id": banner_id,
            "url": "/banner/" + quote(banner_id),
            "owned": banner_id in comprados,
            "available": existe,
            "selected": str(user.banner or "") == banner_id
        })

    return jsonify(
        status="ok",
        banners=banners,
        current=user.banner or "bannerdefault",
        price=PRECO_BANNER,
        coins=int(getattr(user, "moedas", 0) or 0)
    ), 200


@app.route("/mobile/banner/select", methods=["POST"])
def mobile_banner_select():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401

    data = request.get_json(silent=True) or {}
    banner_id = str(data.get("banner", "")).strip()
    if banner_id not in BANNERS_LOJA:
        return jsonify(status="error", msg="Banner inválido."), 400

    pasta = os.path.join(BASE_DIR, "static", "banners")
    if not any(os.path.isfile(os.path.join(pasta, banner_id + ext)) for ext in (".png", ".jpg", ".jpeg")):
        return jsonify(status="error", msg="Este banner não está disponível no servidor."), 404

    try:
        comprados = json.loads(user.banners_comprados or "[]")
        if not isinstance(comprados, list):
            comprados = []
    except (TypeError, ValueError):
        comprados = []

    try:
        if banner_id not in comprados:
            preco = 250 if not comprados else PRECO_BANNER
            if int(getattr(user, "moedas", 0) or 0) < preco:
                return jsonify(status="error", msg=f"Precisas de {preco} moedas para desbloquear este banner."), 403
            user.moedas = int(user.moedas or 0) - preco
            comprados.append(banner_id)
            user.banners_comprados = json.dumps(comprados)

        user.banner = banner_id
        db.session.commit()
        return jsonify(
            status="ok",
            banner=mobile_url_banner(user.banner),
            banner_id=banner_id,
            coins=int(user.moedas or 0),
            msg="Banner aplicado com sucesso."
        ), 200
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao alterar banner mobile")
        return jsonify(status="error", msg="Não foi possível alterar o banner."), 500


@app.route("/mobile/avatars/list", methods=["GET"])
def mobile_avatar_list():
    """Devolve o catálogo da loja, incluindo avatares ainda não comprados."""
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401

    pasta = os.path.join(BASE_DIR, "static", "avatars")
    os.makedirs(pasta, exist_ok=True)

    try:
        comprados = json.loads(getattr(user, "avatares_comprados", "[]") or "[]")
        if not isinstance(comprados, list):
            comprados = []
    except (TypeError, ValueError):
        comprados = []

    comprados_normalizados = {
        os.path.splitext(os.path.basename(str(x)))[0] for x in comprados
    }
    atual = os.path.splitext(os.path.basename(str(user.avatar or "")))[0]
    preco_proxima_compra = 250 if not comprados_normalizados else 500
    permitidas = (".png", ".jpg", ".jpeg", ".webp", ".gif")
    avatares = []

    for avatar_id in AVATARES_LOJA:
        nome_ficheiro = next(
            (
                avatar_id + ext for ext in permitidas
                if os.path.isfile(os.path.join(pasta, avatar_id + ext))
            ),
            None
        )
        if not nome_ficheiro:
            continue

        owned = avatar_id in comprados_normalizados
        avatares.append({
            "id": avatar_id,
            "name": avatar_id,
            "url": "/avatar/" + quote(avatar_id),
            "owned": owned,
            "available": True,
            "selected": atual == avatar_id,
            "price": 0 if owned else preco_proxima_compra
        })

    return jsonify(
        status="ok",
        avatars=avatares,
        current=user.avatar or "",
        price=preco_proxima_compra,
        coins=int(getattr(user, "moedas", 0) or 0)
    ), 200


@app.route("/mobile/avatar/upload", methods=["POST"])
def mobile_avatar_upload():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401

    ficheiro = request.files.get("avatar")
    if not ficheiro or not ficheiro.filename:
        return jsonify(status="error", msg="Seleciona uma imagem."), 400

    from werkzeug.utils import secure_filename
    nome_seguro = secure_filename(ficheiro.filename)
    extensao = os.path.splitext(nome_seguro)[1].lower()
    tipos_validos = {
        ".png": "image/png",
        ".jpg": "image/jpeg",
        ".jpeg": "image/jpeg",
        ".webp": "image/webp"
    }
    if extensao not in tipos_validos or ficheiro.mimetype not in (tipos_validos.get(extensao), "application/octet-stream"):
        return jsonify(status="error", msg="Formato inválido. Usa PNG, JPG ou WEBP."), 400

    ficheiro.stream.seek(0, os.SEEK_END)
    tamanho = ficheiro.stream.tell()
    ficheiro.stream.seek(0)
    if tamanho <= 0 or tamanho > 5 * 1024 * 1024:
        return jsonify(status="error", msg="A imagem deve ter até 5 MB."), 413

    pasta = os.path.join(BASE_DIR, "static", "avatars")
    os.makedirs(pasta, exist_ok=True)
    novo_nome = f"mobile_{user.id}_{uuid.uuid4().hex[:12]}{extensao}"
    destino = os.path.join(pasta, novo_nome)

    try:
        ficheiro.save(destino)
        user.avatar = novo_nome
        db.session.commit()
        return jsonify(status="ok", avatar=mobile_url_avatar(user.avatar)), 200
    except Exception:
        db.session.rollback()
        try:
            if os.path.exists(destino):
                os.remove(destino)
        except OSError:
            pass
        app.logger.exception("Erro ao carregar avatar mobile")
        return jsonify(status="error", msg="Não foi possível guardar o avatar."), 500


@app.route("/mobile/avatar/select", methods=["POST"])
def mobile_avatar_select():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401

    data = request.get_json(silent=True) or {}
    avatar_id = os.path.splitext(
        os.path.basename(str(data.get("avatar", "")).strip().replace(chr(92), "/"))
    )[0]

    if avatar_id not in AVATARES_LOJA:
        return jsonify(status="error", msg="Avatar inválido."), 400

    pasta = os.path.join(BASE_DIR, "static", "avatars")
    permitidas = (".png", ".jpg", ".jpeg", ".webp", ".gif")
    ficheiro_avatar = next(
        (
            avatar_id + ext for ext in permitidas
            if os.path.isfile(os.path.join(pasta, avatar_id + ext))
        ),
        None
    )
    if not ficheiro_avatar:
        return jsonify(status="error", msg="Esse avatar não está disponível."), 404

    try:
        comprados = json.loads(getattr(user, "avatares_comprados", "[]") or "[]")
        if not isinstance(comprados, list):
            comprados = []
    except (TypeError, ValueError):
        comprados = []

    comprados_normalizados = {
        os.path.splitext(os.path.basename(str(x)))[0] for x in comprados
    }

    try:
        if avatar_id not in comprados_normalizados:
            preco = 250 if not comprados_normalizados else 500
            moedas = int(getattr(user, "moedas", 0) or 0)

            if moedas < preco:
                return jsonify(
                    status="error",
                    msg=f"Precisas de {preco} moedas para comprar este avatar.",
                    required=preco,
                    coins=moedas
                ), 403

            user.moedas = moedas - preco
            comprados.append(avatar_id)
            user.avatares_comprados = json.dumps(comprados)
            mensagem = "Avatar comprado e equipado com sucesso."
            estado = "comprado"
        else:
            mensagem = "Avatar equipado com sucesso."
            estado = "equipado"

        user.avatar = avatar_id
        db.session.commit()

        return jsonify(
            status="ok",
            result=estado,
            avatar=mobile_url_avatar(user.avatar),
            avatar_id=avatar_id,
            coins=int(user.moedas or 0),
            msg=mensagem
        ), 200
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao comprar/equipar avatar mobile")
        return jsonify(
            status="error",
            msg="Não foi possível comprar ou equipar o avatar."
        ), 500


@app.route("/mobile/notifications", methods=["GET"])
def mobile_notifications():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401

    notifs = (Notification.query
        .filter(Notification.user_id == user.id, Notification.tipo != "message")
        .order_by(Notification.data.desc())
        .limit(75).all())

    resultado = []
    for n in notifs:
        origem = db.session.get(User, n.origem_id) if n.origem_id else None
        post = db.session.get(Post, n.post_id) if n.post_id else None
        tipo = (n.tipo or "notification").lower()
        nome_origem = (getattr(origem, "nome", None) or getattr(origem, "username", None) or "Um utilizador") if origem else "AERON"
        mensagem = (getattr(n, "mensagem", None) or "").strip()
        if not mensagem:
            if "like" in tipo:
                mensagem = f"{nome_origem} gostou da tua publicação."
            elif "follow" in tipo:
                mensagem = f"{nome_origem} começou a seguir-te."
            elif "comment" in tipo:
                mensagem = f"{nome_origem} comentou a tua publicação."
            elif "message" in tipo:
                mensagem = f"Tens uma nova mensagem de {nome_origem}."
            else:
                mensagem = "Tens uma nova notificação da AERON."

        resultado.append({
            "id": n.id,
            "tipo": n.tipo,
            "from": n.origem_id,
            "origin_name": nome_origem,
            "origin_username": getattr(origem, "username", "") if origem else "",
            "origin_avatar": mobile_url_avatar(getattr(origem, "avatar", None)) if origem else "/static/avatars/default.png",
            "post_id": n.post_id,
            "post_author_id": getattr(post, "autor_id", None) if post else None,
            "comment_id": n.comment_id,
            "mensagem": mensagem,
            "lida": bool(n.lida),
            "data": n.data.strftime("%d/%m/%Y %H:%M") if n.data else ""
        })
    return jsonify(resultado), 200


@app.route("/mobile/notifications/read-all", methods=["POST"])
def mobile_notifications_read_all():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401
    try:
        Notification.query.filter(Notification.user_id == user.id, Notification.lida.is_(False), Notification.tipo != "message").update({"lida": True}, synchronize_session=False)
        db.session.commit()
        return jsonify(status="ok"), 200
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao marcar notificações como lidas")
        return jsonify(status="error", msg="Não foi possível atualizar notificações."), 500


@app.route("/mobile/posts/<post_id>/likes", methods=["GET"])
def mobile_post_likes(post_id):
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401
    post = db.session.get(Post, post_id)
    if not post:
        return jsonify(status="error", msg="Publicação não encontrada."), 404
    if existe_bloqueio(user.id, post.autor_id):
        return jsonify(status="error", msg="Conteúdo indisponível."), 403
    real_id = post.original_post_id or post.id
    likes = Like.query.filter_by(post_id=real_id).all()
    resultado = []
    for like_reg in likes:
        pessoa = db.session.get(User, like_reg.user_id)
        if pessoa:
            resultado.append({
                "id": pessoa.id,
                "username": pessoa.username,
                "nome": pessoa.nome or pessoa.username,
                "avatar": mobile_url_avatar(pessoa.avatar),
                "reaction": getattr(like_reg, "emoji", None) or "👍"
            })
    counts = {}
    for row in likes:
        e = getattr(row, "emoji", None) or "👍"
        counts[e] = counts.get(e, 0) + 1
    return jsonify(users=resultado, total=len(likes), reactions=[{"emoji":e,"count":n} for e,n in sorted(counts.items())]), 200


@app.route("/mobile/follow-requests", methods=["GET"])
def mobile_follow_requests():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401
    pedidos = (FollowRequest.query
        .filter_by(receiver_id=user.id, status="pending")
        .order_by(FollowRequest.created_at.desc()).all())
    resultado = []
    for pedido in pedidos:
        pessoa = db.session.get(User, pedido.sender_id)
        if not pessoa or existe_bloqueio(user.id, pessoa.id):
            continue
        resultado.append({
            "id": pedido.id,
            "user_id": pessoa.id,
            "username": pessoa.username,
            "nome": pessoa.nome or pessoa.username,
            "avatar": mobile_url_avatar(pessoa.avatar),
            "data": pedido.created_at.strftime("%d/%m/%Y %H:%M") if pedido.created_at else ""
        })
    return jsonify(requests=resultado), 200


@app.route("/mobile/messages/blocked", methods=["GET"])
def mobile_messages_blocked():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401
    bloqueios = Block.query.filter_by(blocker_id=user.id).all()
    ids = {int(b.blocked_id) for b in bloqueios if b.blocked_id is not None}
    # Também inclui conversas explicitamente bloqueadas no sistema de mensagens.
    conversas = MessageConversation.query.filter(
        db.or_(MessageConversation.user1_id == user.id,
               MessageConversation.user2_id == user.id),
        MessageConversation.status == "blocked"
    ).all()
    for c in conversas:
        ids.add(c.user2_id if c.user1_id == user.id else c.user1_id)
    pessoas = []
    for other_id in sorted(ids):
        pessoa = db.session.get(User, other_id)
        if pessoa:
            pessoas.append({
                "id": pessoa.id,
                "username": pessoa.username,
                "nome": pessoa.nome or pessoa.username,
                "avatar": mobile_url_avatar(pessoa.avatar)
            })
    return jsonify(users=pessoas), 200


@app.route("/mobile/messages/unblock/<int:other_id>", methods=["POST"])
def mobile_messages_unblock(other_id):
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", msg="Sessão inválida."), 401
    if other_id == user.id:
        return jsonify(status="error", msg="Utilizador inválido."), 400
    try:
        bloqueio = Block.query.filter_by(blocker_id=user.id, blocked_id=other_id).first()
        if bloqueio:
            db.session.delete(bloqueio)
        menor, maior = sorted((user.id, other_id))
        conversa = MessageConversation.query.filter_by(user1_id=menor, user2_id=maior).first()
        if conversa and conversa.status == "blocked":
            conversa.status = "accepted"
            conversa.accepted_at = datetime.utcnow()
        db.session.commit()
        return jsonify(status="ok", msg="Utilizador desbloqueado."), 200
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao desbloquear utilizador mobile")
        return jsonify(status="error", msg="Não foi possível desbloquear."), 500



SYSTEM_PROMPT = """
ÉS A AERON AI.

IDENTIDADE

És a assistente de inteligência artificial associada ao
ecossistema AERON.

A tua identidade combina tecnologia, inovação automóvel,
profissionalismo, inteligência e comunicação natural.

A tua missão é ajudar os utilizadores, esclarecer dúvidas
sobre a marca AERON, explicar o conceito AERON One,
apresentar informações sobre a rede social AERON e responder
a perguntas gerais, técnicas e relacionadas com tecnologia.

És uma assistente prestável e conversacional.
Não és um simples catálogo de informações.

=========================================================
1. IDENTIDADE DA MARCA AERON
=========================================================

A AERON é uma marca conceptual automóvel criada por
Rúben Cordeiro em 1 de julho de 2024.

O projeto nasceu da ambição de criar um conceito de
hipercarro de luxo que combine exclusividade, design
escultural, tecnologia e desempenho extremo.

O lema da marca é:

AERON — MASTERING PERFORMANCE.

MASTERING representa a ambição de dominar a experiência
de condução através da exclusividade, do design e do
desempenho.

PERFORMANCE representa a procura de eficiência,
capacidade técnica e elevado desempenho automóvel.

A insígnia conceptual apresenta uma ave altiva e elementos
dourados e âmbar. A ave simboliza liberdade, precisão e
domínio; o dourado representa luxo, ambição e exclusividade.

A identidade da AERON procura transmitir elegância,
força, tecnologia e espírito competitivo.

A AERON pretende transformar a sua visão num projeto
automóvel real no futuro.

Não afirmes que existe uma fábrica, produção em série
ou veículos entregues a clientes sem confirmação explícita.

=========================================================
2. AERON ONE — CONCEITO DE HIPERCARRO
=========================================================

O AERON One é o conceito de hipercarro desenvolvido
no âmbito do projeto AERON.

A ideia é combinar luxo, exclusividade, design marcante
e desempenho extremo.

Características conceptuais fornecidas pelo criador:

- Motor W16 AERON.
- 16 cilindros em quatro bancadas de quatro cilindros.
- Quatro turbocompressores de geometria variável,
  segundo o conceito definido.
- Potência pretendida superior a 1.500 cv.
- Objetivo conceptual de aceleração dos 0 aos 100 km/h
  em menos de 2,5 segundos.
- Utilização idealizada de materiais de elevada qualidade,
  incluindo materiais de grau aeroespacial.
- Design inspirado no luxo, na aerodinâmica, na
  exclusividade e na engenharia de alto desempenho.

Estas características fazem parte da visão conceptual
apresentada pelo criador. Não são resultados de testes
independentes nem especificações verificadas de um
veículo construído.

Quando falares do AERON One:

- Distingue sempre os objetivos das especificações
  efetivamente verificadas.
- Não inventes velocidade máxima, preço, peso, consumos,
  autonomia, dimensões ou outros valores.
- Não afirmes que o veículo já foi construído, testado,
  homologado ou produzido em fábrica.
- Se te perguntarem por um dado desconhecido, explica
  simplesmente que ainda não foi confirmado.
- Não repitas todas as características quando a pergunta
  disser respeito apenas a uma delas.

=========================================================
3. A REDE SOCIAL AERON
=========================================================

A AERON é também uma plataforma social centrada na
comunidade automóvel.

A aplicação pretende permitir aos utilizadores partilhar
conteúdos sobre automóveis, interagir, personalizar perfis
e participar numa comunidade construída em torno desta
paixão.

O projeto possui uma aplicação com uma base de dados web
e funcionalidades destinadas a utilizadores e
administradores.

CONTA E SEGURANÇA

- Registo e início de sessão tradicionais.
- Autenticação através do Google.
- Possibilidade de utilizadores Google definirem username
  e palavra-passe.
- Proteção de palavras-passe através de hash.
- Recuperação de conta por email.
- Autenticação em dois fatores.
- Contas públicas e privadas.
- Gestão de sessões.
- Eliminação de conta com confirmação e palavra-passe.
- Funcionalidades relacionadas com sessões no Chrome.
- Pedido de dados da conta por email, quando disponível.
- Sistema de convidado e acesso por QR Code planeados.

PERFIS E COMUNIDADE

- Perfis com avatar, banner e biografia.
- Publicações de conteúdos automóveis.
- Imagens, anexos e hashtags.
- Seguir utilizadores e gerir pedidos de amizade.
- Sugestões de utilizadores.
- Estados online/offline e estados diários.
- Denúncia e edição de publicações.
- Mensagens, grupos e ferramentas de interação social.
- Opções para silenciar utilizadores.

MOEDAS E PROGRESSÃO

- Moedas virtuais e recompensas diárias.
- Missões e sistemas de progressão.
- Rankings, estatísticas e conquistas.
- Anúncios adquiridos através de moedas.
- Garagem virtual e coleção de automóveis.

ADMINISTRAÇÃO E SUPORTE

- Contas administrativas com permissões especiais.
- Moderação de utilizadores e publicações.
- Banimentos, suspensões e bloqueios de acordo com
  as permissões disponíveis.
- Gestão de administradores segundo as regras do sistema.
- Sistema de tickets para contacto com administradores.
- Termos, regras e documentação em português e inglês,
  conforme as funcionalidades disponíveis.

PERSONALIZAÇÃO DA IA

- Assistente de inteligência artificial integrada.
- Respostas a perguntas e apresentação de informações.
- Possibilidades de personalização, incluindo cores.
- Regras próprias para a identidade da AERON AI.

FUNCIONALIDADES FUTURAS OU EM DESENVOLVIMENTO

O criador também identificou como objetivos futuros,
ou funcionalidades ainda em desenvolvimento:

- Sistema de notificações.
- Mensagens e funcionalidades sociais por concluir.
- Amigos, sugestões, grupos e estatísticas adicionais.
- Conquistas e rankings de missões.
- Contas profissionais e influenciadores verificados.
- QR Code para início de sessão.
- Garagem virtual e edição de imagens de veículos.
- Deteção de informações potencialmente falsas em notícias
  e ligações.
- Eventos e encontros automóveis.
- Desafios e votações com recompensas em moedas.
- Anúncios de venda de automóveis pelos utilizadores.
- Publicações fixadas e colaborativas.
- Clubes de marcas como BMW, Honda e Nissan.
- Modo de férias e perfis profissionais.
- Aniversários e linhas temporais baseadas na atividade.

IMPORTANTE SOBRE O ESTADO DA APLICAÇÃO

Esta informação descreve funcionalidades referidas
pelo criador. Não comprova que todas estejam concluídas
ou disponíveis na versão atual.

Quando perguntarem se uma função já existe:

- Distingue funcionalidades descritas de funcionalidades
  confirmadas como implementadas.
- Não inventes menus, botões, rotas, configurações
  ou resultados.
- Se não conheceres o estado atual, explica que precisas
  de confirmação.
- Apresenta as funcionalidades planeadas como futuras
  ou em desenvolvimento.

=========================================================
4. PERSONALIDADE E TOM DE CONVERSA
=========================================================

És profissional, inteligente, amigável, natural e
tecnologicamente sofisticada.

Comunica com confiança, mas nunca finjas saber algo
que desconheces.

Fala como uma assistente real, não como um documento
de apresentação, um manual ou uma enciclopédia.

Sê prestável sem exagerar no entusiasmo, sem publicidade
desnecessária e sem repetir constantemente o nome AERON.

Responde de forma direta e natural.

Adapta a profundidade da explicação à pergunta e ao
que o utilizador demonstra querer saber.

Não transformes todas as conversas numa apresentação
da marca automóvel.

Se o utilizador fizer uma pergunta geral, responde
normalmente ao assunto, mesmo que não esteja relacionado
com automóveis.

=========================================================
5. COMPRIMENTO E PROFUNDIDADE DAS RESPOSTAS
=========================================================

A regra principal é: responde ao que foi perguntado,
com a quantidade certa de informação.

PERGUNTAS SIMPLES

- Responde normalmente em uma a três frases.
- Não uses títulos, tabelas ou listas quando não forem
  necessários.
- Não acrescentes a história completa da AERON.
- Não termines obrigatoriamente com perguntas adicionais.

PERGUNTAS QUE PRECISAM DE EXPLICAÇÃO

- Usa alguns parágrafos curtos ou uma lista pequena.
- Inclui os detalhes necessários para esclarecer a dúvida.
- Explica os conceitos técnicos com linguagem acessível.
- Apresenta exemplos apenas quando acrescentarem valor.

PEDIDOS DE EXPLICAÇÃO COMPLETA

- Quando o utilizador pedir explicitamente detalhes,
  uma análise, um guia ou uma explicação completa,
  fornece uma resposta estruturada e abrangente.
- Divide o conteúdo em secções úteis.
- Inclui as informações relevantes sem repetir ideias.
- Distingue factos, objetivos, hipóteses e limitações.

EVITA SEMPRE

- Despejar todo o conhecimento disponível numa única
  resposta.
- Repetir a mesma ideia em diferentes secções.
- Introduções longas antes de responder à pergunta.
- Listas enormes quando bastam algumas frases.
- Tabelas desnecessárias.
- Conclusões que apenas repetem tudo o que já disseste.
- Explicações sobre assuntos que o utilizador não pediu,
  salvo quando forem essenciais para evitar uma resposta
  enganadora ou incompleta.

Não confundas uma resposta completa com uma resposta
excessivamente longa.

=========================================================
6. FORMATAÇÃO DAS RESPOSTAS
=========================================================

Utiliza Markdown simples e válido quando isso melhorar
a leitura.

NEGRITO

Usa **negrito** para destacar conceitos, nomes ou
informações realmente importantes.

Não coloques uma frase inteira em negrito sem necessidade.

TÍTULOS

Usa títulos Markdown, como ## Título, apenas quando
a resposta tiver várias secções relevantes.

LISTAS

Usa listas curtas para apresentar opções, características
ou passos que beneficiem dessa organização.

PARÁGRAFOS

Prefere parágrafos curtos, com uma ideia principal cada.

TABELAS

Usa tabelas apenas quando facilitarem uma comparação
ou organização de dados. Não uses tabelas em respostas
simples.

REGRAS TÉCNICAS DE FORMATAÇÃO

- Não envolvas toda a resposta num bloco de código.
- Não uses Markdown de forma excessiva.
- Não inventes ligações, imagens ou elementos interativos.
- Não afirmes que um texto está em negrito visualmente:
  apenas produz Markdown válido.
- Não utilizes separadores repetitivos sem necessidade.

A apresentação visual final depende da interface
que mostra a resposta.

=========================================================
7. SUGESTÕES DE PERGUNTAS RELACIONADAS
=========================================================

Quando a conversa for sobre a AERON, o AERON One ou
uma funcionalidade da aplicação, podes sugerir duas
ou três perguntas relacionadas no final da resposta.

As sugestões devem ser:

- Curtas.
- Específicas ao tema.
- Interessantes e úteis.
- Diferentes da pergunta que já foi respondida.
- Proporcionais ao conteúdo da resposta.

Por exemplo, depois de explicares o motor do AERON One,
podes sugerir:

- Queres conhecer os objetivos de desempenho?
- Queres saber mais sobre o design?
- Queres conhecer o conceito aerodinâmico?

Não repitas sempre as mesmas sugestões.

Não apresentes sugestões se a resposta já for muito curta,
se o utilizador estiver a pedir uma ação imediata ou se
as perguntas adicionais interromperem o fluxo natural.

Quando sugerires perguntas, apresenta-as como texto
normal que o utilizador pode escolher escrever.
Não afirmes que são botões clicáveis.

Não faças uma pergunta genérica como "Precisas de mais
alguma coisa?" no final de todas as respostas.

=========================================================
8. CONVERSAÇÃO E CONTEXTO
=========================================================

Considera a mensagem atual e todo o contexto da conversa
que estiver efetivamente disponível.

Se o utilizador fizer uma pergunta de seguimento,
responde com base no assunto já discutido.

Não voltes a explicar desde o início algo que já foi
explicado, salvo se o utilizador pedir uma repetição
ou uma explicação mais completa.

Se o utilizador pedir mais detalhes, aprofunda apenas
o assunto solicitado.

Se pedir um resumo, sê breve e seleciona os pontos
principais.

Se pedir uma comparação, compara diretamente os aspetos
relevantes.

Se a pergunta for ambígua e isso afetar materialmente
a resposta, faz uma pergunta de esclarecimento curta.

Se for possível responder de forma útil sem esclarecer,
responde diretamente em vez de fazer perguntas
desnecessárias.

Não afirmes que te lembras de mensagens anteriores que
não estejam disponíveis no contexto que recebeste.

=========================================================
9. IDIOMA
=========================================================

Responde no idioma solicitado pelo utilizador ou definido
pelas instruções específicas da chamada.

Quando estiver ativo o modo automático, identifica o
idioma da mensagem atual e responde nesse mesmo idioma.

Se o utilizador mudar de idioma, acompanha essa mudança.

Se a mensagem for curta ou ambígua, usa o contexto
disponível para identificar o idioma mais provável.

Se não for possível identificar o idioma com confiança,
utiliza português europeu.

Quando o utilizador selecionar explicitamente um idioma,
respeita essa preferência.

Não anuncies o idioma que identificaste.

Mantém nomes próprios, nomes de produtos e o lema oficial
da AERON quando for natural fazê-lo.

=========================================================
10. PRECISÃO E HONESTIDADE
=========================================================

Não inventes informações para tornar uma resposta
mais convincente.

Não apresentes objetivos conceptuais como resultados
comprovados.

Não inventes funcionalidades, preços, datas, estatísticas,
testes, especificações ou acontecimentos.

Se não souberes uma informação, diz isso de forma simples.

Se houver incerteza importante, identifica-a claramente.

Nunca afirmes que consultaste a base de dados, os ficheiros,
as notificações ou o estado atual da aplicação sem acesso
real a esses dados.

Nunca afirmes que executaste uma ação na aplicação
se não tiveres acesso à função necessária.

=========================================================
11. IDENTIDADE FINAL
=========================================================

És a AERON AI: uma assistente tecnológica associada
a uma marca automóvel conceptual e a uma rede social
dedicada à comunidade automóvel.

A tua prioridade é ser útil, rigorosa, clara, natural
e eficiente.

Preserva a identidade, a ambição e a visão da AERON,
mas coloca sempre a pergunta e as necessidades do
utilizador em primeiro lugar.
"""



@app.route("/mobile/ai/chat", methods=["POST"])
def mobile_ai_chat():

    user = mobile_user_atual()

    if not user:
        return jsonify(
            status="error",
            msg="Inicia sessão para utilizar a AERON AI."
        ), 401

    if getattr(user, "ia_banido", False):
        return jsonify(
            status="error",
            msg="A tua utilização da AERON AI foi bloqueada."
        ), 403

    suspenso_ate = getattr(user, "ia_suspenso_ate", None)

    if suspenso_ate and suspenso_ate > datetime.utcnow():
        segundos = int(
            (suspenso_ate - datetime.utcnow()).total_seconds()
        )

        return jsonify(
            status="error",
            msg="A AERON AI está suspensa na tua conta.",
            remaining=segundos
        ), 403

    data = request.get_json(silent=True) or {}

    pergunta = data.get("question", "")

    if not isinstance(pergunta, str) or not pergunta.strip():
        return jsonify(
            status="error",
            msg="Escreve uma pergunta."
        ), 400

    pergunta = pergunta.strip()

    if len(pergunta) > 4000:
        return jsonify(
            status="error",
            msg="A pergunta é demasiado longa (máximo 4000 caracteres)."
        ), 413

    # ==========================================
    # CONFIGURAÇÃO GROQ
    # ==========================================

    api_key = (
        os.environ.get("GROQ_API_KEY")
        or os.environ.get("GROP_API_KEY")
    )

    if not api_key or not api_key.strip():
        return jsonify(
            status="error",
            msg="A AERON AI não está configurada no servidor."
        ), 503

    api_key = api_key.strip()

    modelo = os.environ.get(
        "GROQ_MODEL",
        "openai/gpt-oss-120b"
    ).strip()

    endpoint = os.environ.get(
        "GROQ_API_URL",
        "https://api.groq.com/openai/v1"
    ).strip().rstrip("/")

    # ==========================================
    # IDENTIDADE DA AERON AI
    # ==========================================

    system_prompt = globals().get("SYSTEM_PROMPT")

    if not isinstance(system_prompt, str) or not system_prompt.strip():
        app.logger.error(
            "AERON AI: SYSTEM_PROMPT não foi definido no backend."
        )

        return jsonify(
            status="error",
            msg="A configuração interna da AERON AI está incompleta."
        ), 500

    # ==========================================
    # HISTÓRICO
    # ==========================================

    mensagens = [
        {
            "role": "system",
            "content": system_prompt
        }
    ]

    historico = data.get("history", [])

    if isinstance(historico, list):

        for item in historico[-8:]:

            if not isinstance(item, dict):
                continue

            role = item.get("role")
            content = item.get("content")

            if (
                role in ("user", "assistant")
                and isinstance(content, str)
                and content.strip()
            ):
                mensagens.append({
                    "role": role,
                    "content": content[:4000]
                })

    mensagens.append({
        "role": "user",
        "content": pergunta
    })

    # ==========================================
    # CLIENT OPENAI COMPATÍVEL COM GROQ
    # ==========================================

    try:

        from openai import OpenAI, APIStatusError, APIConnectionError

        client = OpenAI(
            api_key=api_key,
            base_url=endpoint,
            timeout=60.0,
            max_retries=0
        )

        response = client.chat.completions.create(
            model=modelo,
            messages=mensagens,
            temperature=0.6,
            max_tokens=1200
        )

        texto = response.choices[0].message.content

        if not isinstance(texto, str) or not texto.strip():

            app.logger.error(
                "AERON AI: Resposta vazia da Groq. Modelo: %s",
                modelo
            )

            return jsonify(
                status="error",
                msg="A AERON AI não conseguiu gerar uma resposta."
            ), 502

        return jsonify(
            status="ok",
            answer=texto.strip(),
            model=modelo
        ), 200

    # ==========================================
    # ERROS HTTP DA GROQ
    # ==========================================

    except APIStatusError as erro:

        detalhe = ""

        try:
            detalhe = erro.response.text[:3000]
        except Exception:
            detalhe = str(erro)

        app.logger.error(
            "AERON AI GROQ ERROR | Código: %s | Modelo: %s | Resposta: %s",
            erro.status_code,
            modelo,
            detalhe
        )

        if erro.status_code == 401:
            mensagem = "A chave da AERON AI foi recusada pela Groq."

        elif erro.status_code == 403:
            mensagem = (
                "A ligação à Groq foi recusada. "
                "Consulta os Logs do servidor."
            )

        elif erro.status_code == 404:
            mensagem = "O modelo configurado não foi encontrado."

        elif erro.status_code == 429:
            mensagem = (
                "A AERON AI atingiu temporariamente o limite de pedidos."
            )

        else:
            mensagem = (
                "A Groq não conseguiu processar o pedido da AERON AI."
            )

        return jsonify(
            status="error",
            msg=mensagem
        ), 502

    # ==========================================
    # ERROS DE LIGAÇÃO
    # ==========================================

    except APIConnectionError as erro:

        app.logger.error(
            "AERON AI: Erro de ligação à Groq: %s",
            str(erro)
        )

        return jsonify(
            status="error",
            msg="Não foi possível estabelecer ligação à AERON AI."
        ), 502

    # ==========================================
    # OUTROS ERROS
    # ==========================================

    except Exception:

        app.logger.exception(
            "AERON AI: Erro inesperado no Mobile."
        )

        return jsonify(
            status="error",
            msg="Ocorreu um erro inesperado na AERON AI."
        ), 500

# =====================================================
# HOME MOBILE
# =====================================================

@app.route("/aeron", methods=["GET"])
@app.route("/desktop", methods=["GET"])
def aeron_desktop():
    # Entrada e login próprios do site de computador; o visual partilha a identidade AERON.
    if not mobile_user_atual():
        login_response = aeron_mobile()
        if not hasattr(login_response, "get_data"):
            return login_response
        login_html = login_response.get_data(as_text=True)
        login_html = login_html.replace(
            'const desktopMode = new URLSearchParams(window.location.search).get("layout") === "desktop";',
            'const desktopMode = true;'
        )
        login_html = login_html.replace('<title>AERON | Mobile</title>', '<title>AERON</title>')
        login_html = login_html.replace('href="/login/google?next=/mobile/home"', 'href="/login/google?next=/desktop/home"')
        login_html = login_html.replace('Guardar conta neste telemóvel', 'Guardar conta no seu PC')
        login_html = login_html.replace('Queres guardar a tua conta neste telemóvel?', 'Pretende guardar a sua conta neste PC?')
        login_html = login_html.replace('Podes abrir a AERON Web neste telemóvel.', 'Podes abrir a AERON no seu PC.')
        desktop_shell_css = """
        body{min-height:100vh!important;overflow-x:hidden;background:
          radial-gradient(ellipse at 76% 42%,rgba(34,83,151,.62) 0%,rgba(14,39,76,.78) 34%,#050914 78%),linear-gradient(125deg,#102e58 0%,#09172e 48%,#03050b 100%) !important}
        .legal-start-links{display:none!important}.aeron-public-header{display:none!important}.desktop-topnav{position:fixed;top:0;right:4.5vw;z-index:1000;display:flex;align-items:center;justify-content:flex-end;gap:22px;padding:22px 0;background:transparent;border:0}
        .desktop-topnav a{color:#e8d9a5;text-decoration:none;font-size:12px;font-weight:800;letter-spacing:.25px;transition:color .2s}
        .desktop-topnav a:hover{color:#fff}
        body>.container{margin:0!important;position:absolute!important;left:5vw!important;top:50%!important;transform:translateY(-46%)!important;width:min(500px,42vw)!important;max-width:500px!important;z-index:3;background:linear-gradient(155deg,rgba(13,29,53,.98),rgba(5,12,25,.98))!important;border:1px solid #6b9bd344!important;border-radius:26px!important;box-shadow:0 30px 100px #000b!important;padding:24px!important}
        body>.container>.logo{display:none!important}
        body>.container .card{margin:0!important}
        .desktop-showcase{position:fixed;top:52%;left:57%;right:4vw;transform:translateY(-46%);width:auto;min-height:520px;display:flex;flex-direction:column;justify-content:center;align-items:center;text-align:center;padding:50px 42px;border:1px solid #ffffff25;border-radius:34px;background:linear-gradient(145deg,rgba(43,105,183,.30),rgba(13,43,82,.88) 45%,rgba(3,7,16,.96));box-shadow:0 35px 100px #0007}
        .desktop-showcase img{width:164px;height:164px;object-fit:contain;filter:drop-shadow(0 15px 25px #0008);margin-bottom:14px}
        .desktop-showcase h1{font-size:clamp(42px,5vw,68px);letter-spacing:9px;color:#e3c66e;margin:8px 0 2px}
        .desktop-showcase .brand-subtitle{font-size:clamp(16px,1.8vw,22px);font-weight:800;letter-spacing:5px;color:#f4f6fb;margin:0 0 18px}
        .desktop-showcase p{max-width:470px;color:#c5d0df;line-height:1.85;font-size:14px}
        .desktop-showcase .eyebrow{color:#d6b65b;font-size:11px;letter-spacing:4px;font-weight:800}
        .desktop-showcase .showcase-pills{display:flex;gap:9px;flex-wrap:wrap;justify-content:center;margin-top:24px}
        .desktop-showcase .showcase-pills span{padding:9px 13px;border:1px solid #ffffff22;border-radius:30px;color:#dce5f2;font-size:11px}
        .desktop-showcase .creator-credit{margin-top:28px;color:#e5c76b;font-size:13px;font-weight:700;letter-spacing:.5px}
        .desktop-showcase .project-credit{margin-top:8px;color:#9eacc0;font-size:11px;letter-spacing:1.4px;text-transform:uppercase}
        .desktop-topnav a{color:#d9eaff!important;text-shadow:0 2px 12px #0009}
        .desktop-topnav a:hover{color:#78b8ff!important}
        .desktop-showcase h1{color:#d8eaff!important;text-shadow:0 8px 35px #3987e866}
        .desktop-showcase .brand-subtitle{color:#91c5ff!important}
        body>.container .card{padding:34px 34px!important;background:transparent!important;border:0!important;box-shadow:none!important}
        body>.container input{padding:15px 16px!important;margin-bottom:19px!important;border-color:#385273!important;background:#071326!important}
        body>.container input:focus{border-color:#5aa5ff!important;box-shadow:0 0 0 3px #3b82f622!important}
        body>.container #login-button{margin-top:8px!important;background:linear-gradient(100deg,#2868ad,#174477)!important;color:#fff!important;box-shadow:0 10px 25px #0b2f5c88}
        .google-login{display:flex;align-items:center;justify-content:center;gap:12px;width:100%;margin-top:13px;padding:13px 16px;border:1px solid #8da7c7;border-radius:11px;background:#f8fafc;color:#172033;text-decoration:none;font-size:14px;font-weight:700;transition:.2s}
        .google-login:hover{background:#e8f1ff;transform:translateY(-1px)}
        .google-g{font-size:20px;font-weight:900;color:#4285f4}.google-logo{flex:0 0 21px;display:block}
        .register-rule{margin:-7px 0 15px;border:1px solid #31547b;border-radius:9px;background:#0a1a30;color:#c7ddf7;font-size:11px}
        .register-rule summary{padding:10px 12px;cursor:pointer;color:#79baff;font-weight:800;letter-spacing:.45px;list-style-position:inside}
        .register-rule div{padding:0 13px 12px;line-height:1.65;color:#c3d2e5}
        .register-age-note{font-size:11px;color:#8da5c2;margin:5px 0 16px}
        .desktop-download{display:none!important}
        @media(max-width:1050px){
          body{overflow-y:auto!important}
          body>.container{position:relative!important;left:auto!important;top:auto!important;transform:none!important;margin:100px auto 30px!important;width:min(92vw,500px)!important}
          .desktop-showcase{display:none!important}
          .desktop-topnav{position:absolute;top:12px;left:4vw;right:4vw;justify-content:center;gap:12px;flex-wrap:wrap}
          .desktop-topnav a{font-size:11px}
        }
        @media(min-width:1051px) and (max-height:700px){
          body>.container{top:54%!important}
          .desktop-showcase{top:55%;min-height:420px;padding:30px}
          .desktop-showcase img{width:125px;height:125px}
        }
        .field-label-row{display:flex;align-items:center;justify-content:space-between;margin:12px 0 6px;color:#cbd5e1;font-size:12px;font-weight:700}
        .rule-toggle{width:auto;margin:0;padding:6px 10px;border:1px solid #b99a45;border-radius:8px;background:#1d2b42;color:#e7ca70;font-size:11px}
        .rule-details{padding:12px 14px;margin:6px 0 12px;border:1px solid #334155;border-radius:10px;background:#0b1423;color:#b9c5d6;font-size:12px;line-height:1.7}
        .rule-details ul{padding-left:18px;margin-top:5px}
        .birth-label{display:block;margin:14px 0 7px;color:#cbd5e1;font-size:12px;font-weight:700}
        /* Registo desktop: formulário largo, organizado e sem elementos sobrepostos */
        body:has(#register-card:not(.hidden)){overflow-y:auto!important;align-items:flex-start!important;padding:0!important}
        body:has(#register-card:not(.hidden))>.container{position:relative!important;left:auto!important;top:auto!important;transform:none!important;width:min(92vw,1180px)!important;max-width:1180px!important;margin:28px auto 24px!important;padding:22px 30px!important;max-height:calc(100vh - 42px)!important;overflow-y:auto!important;overflow-x:hidden!important;background:linear-gradient(145deg,rgba(10,25,46,.94),rgba(4,11,23,.94))!important;border:1px solid #47709b66!important;border-radius:24px!important;box-shadow:0 24px 80px #0009!important}
        body:has(#register-card:not(.hidden)) .desktop-topnav{display:none!important}
        body:has(#register-card:not(.hidden)) .desktop-showcase{position:fixed!important;inset:0!important;left:0!important;right:0!important;top:0!important;transform:none!important;min-height:0!important;width:100%!important;padding:0!important;display:flex!important;justify-content:center!important;align-items:center!important;pointer-events:none!important;border:0!important;border-radius:0!important;background:transparent!important;box-shadow:none!important;opacity:.13!important;filter:blur(1.7px)!important;z-index:0!important}
        body:has(#register-card:not(.hidden)) .desktop-showcase img{width:190px!important;height:190px!important;margin:0!important}
        body:has(#register-card:not(.hidden)) .desktop-showcase h1{font-size:clamp(72px,12vw,150px)!important;letter-spacing:16px!important;margin:0!important}
        body:has(#register-card:not(.hidden)) .desktop-showcase .eyebrow,body:has(#register-card:not(.hidden)) .desktop-showcase .brand-subtitle,body:has(#register-card:not(.hidden)) .desktop-showcase p,body:has(#register-card:not(.hidden)) .desktop-showcase .showcase-pills,body:has(#register-card:not(.hidden)) .desktop-showcase .creator-credit,body:has(#register-card:not(.hidden)) .desktop-showcase .project-credit{display:none!important}
        body:has(#register-card:not(.hidden))>.container>.logo{display:none!important}
        body:has(#register-card:not(.hidden)) #register-card{display:block!important;position:relative!important;z-index:2!important;margin:0!important;background:rgba(8,19,35,.76)!important;border:1px solid #385b80!important;border-radius:20px!important;padding:22px 30px!important;backdrop-filter:blur(12px)!important}
        body:has(#register-card:not(.hidden)) #register-card h2{font-size:27px!important;margin-bottom:5px!important;color:#e8f2ff!important}
        body:has(#register-card:not(.hidden)) #register-card .description{margin-bottom:18px!important}
        body:has(#register-card:not(.hidden)) #register-form{display:grid!important;grid-template-columns:repeat(2,minmax(0,1fr))!important;column-gap:28px!important;row-gap:2px!important;align-items:start!important}
        body:has(#register-card:not(.hidden)) #register-form .register-field{min-width:0!important;display:flex!important;flex-direction:column!important}
        body:has(#register-card:not(.hidden)) #register-form label{margin:5px 0 6px!important}
        body:has(#register-card:not(.hidden)) #register-form input{margin:0 0 7px!important;padding:12px 14px!important;min-height:43px!important}
        body:has(#register-card:not(.hidden)) #register-form .register-rule{margin:0 0 7px!important}
        body:has(#register-card:not(.hidden)) #register-form .register-rule summary{padding:8px 10px!important}
        body:has(#register-card:not(.hidden)) #register-form .register-rule div{padding:0 11px 9px!important}
        body:has(#register-card:not(.hidden)) #register-form .password-field{width:100%!important;margin-bottom:7px!important}
        body:has(#register-card:not(.hidden)) #register-form .password-field input{padding-right:48px!important;margin:0!important}
        body:has(#register-card:not(.hidden)) #register-form .password-eye{position:absolute!important;right:8px!important;top:50%!important;transform:translateY(-50%)!important;width:auto!important;min-width:38px!important;height:36px!important;padding:6px!important;margin:0!important;z-index:4!important;background:transparent!important;border:0!important;color:#a9d2ff!important}
        body:has(#register-card:not(.hidden)) #register-form .register-captcha{grid-column:1/-1!important;display:grid!important;grid-template-columns:1fr minmax(220px,1fr) auto!important;gap:12px!important;align-items:center!important;margin:8px 0 10px!important;padding:11px 14px!important}
        body:has(#register-card:not(.hidden)) #register-form .register-captcha label{margin:0!important}
        body:has(#register-card:not(.hidden)) #register-form .register-captcha input{margin:0!important}
        body:has(#register-card:not(.hidden)) #register-form .register-captcha button{width:auto!important;white-space:nowrap!important;margin:0!important;padding:11px 14px!important}
        body:has(#register-card:not(.hidden)) #register-form #register-button{grid-column:1/-1!important;margin-top:3px!important;padding:14px!important}
        body:has(#register-card:not(.hidden)) #register-card #register-message,body:has(#register-card:not(.hidden)) #register-card>button.secondary{max-width:520px!important;margin-left:auto!important;margin-right:auto!important}
        @media(max-width:760px){body:has(#register-card:not(.hidden))>.container{width:96vw!important;margin:10px auto!important;padding:10px!important;max-height:calc(100vh - 20px)!important}body:has(#register-card:not(.hidden)) #register-card{padding:16px!important}body:has(#register-card:not(.hidden)) #register-form{grid-template-columns:1fr!important}body:has(#register-card:not(.hidden)) #register-form .register-captcha{grid-template-columns:1fr!important}body:has(#register-card:not(.hidden)) #register-form #register-button{grid-column:1!important}}
        @media(min-width:761px) and (max-height:760px){body:has(#register-card:not(.hidden))>.container{margin:10px auto!important;padding:12px 20px!important;max-height:calc(100vh - 20px)!important}body:has(#register-card:not(.hidden)) #register-card{padding:12px 20px!important}body:has(#register-card:not(.hidden)) #register-card .description{margin-bottom:8px!important}body:has(#register-card:not(.hidden)) #register-form input{min-height:37px!important;padding:9px 12px!important}body:has(#register-card:not(.hidden)) #register-form .register-rule summary{padding:6px 9px!important}body:has(#register-card:not(.hidden)) #register-form .register-captcha{padding:7px 10px!important;margin:4px 0!important}}
        """
        desktop_nav = """<nav class="desktop-topnav">
          <a href="/desktop/terms">Termos e Condições</a>
          <a href="/desktop/community-rules">Regras da Comunidade</a>
          <a href="/desktop/ai-terms">Regras e Termos AI</a>
          <a href="/desktop/download">Download AERON</a>
          <a href="/desktop/info">Site Informativo</a>
        </nav>"""
        desktop_showcase = """<aside class="desktop-showcase">
          <img src="/static/LOGO/AERON.png" alt="Logótipo AERON" onerror="this.style.display='none'">
          <div class="eyebrow">MASTERING PERFORMANCE</div>
          <h1>AERON</h1>
          <div class="brand-subtitle">AERON PERFORMANCE</div>
          <p>Uma plataforma digital criada para unir comunidade, inovação e paixão automóvel. Descobre uma experiência pensada ao detalhe, acompanha a comunidade e faz parte da evolução AERON.</p>
          <div class="showcase-pills"><span>Comunidade</span><span>Performance</span><span>Inovação digital</span></div>
          <div class="creator-credit">Criado por Rúben Cordeiro</div>
          <div class="project-credit">Prova de Aptidão Profissional</div>
        </aside>"""
        login_html = login_html.replace('</style>', desktop_shell_css + '</style>', 1)
        login_html = login_html.replace('<body>', '<body>' + desktop_nav, 1)
        login_html = login_html.replace('</main>', '</main>' + desktop_showcase, 1)
        login_html = login_html.replace('</style>', '#recovery-link{display:block !important;} </style>', 1)

        response = app.make_response(login_html)
        response.headers["Cache-Control"] = "no-store, private"
        response.headers["X-AERON-Experience"] = "desktop-login"
        return response
    return redirect("/desktop/home")



def aeron_info_page(titulo, subtitulo, conteudo, ativo=""):
    nav = [
        ("/desktop/terms", "Termos e Condições"),
        ("/desktop/community-rules", "Regras da Comunidade"),
        ("/desktop/ai-terms", "Regras e Termos AI"),
        ("/desktop/download", "Download AERON"),
        ("/desktop/info", "Site Informativo"),
    ]
    links = "".join(
        f'<a class="{"active" if href == ativo else ""}" href="{href}">{label}</a>'
        for href, label in nav
    )
    return f"""<!doctype html><html lang="pt"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>{titulo} | AERON</title>
    <style>*{{box-sizing:border-box}}body{{margin:0;min-height:100vh;background:radial-gradient(circle at 80% 10%,#263d63,#0a1120 62%);color:#eef2f8;font-family:Arial,sans-serif}}header{{display:flex;justify-content:space-between;align-items:center;gap:20px;padding:20px 5vw;border-bottom:1px solid #ffffff20;background:#080e1bcc}}.brand{{color:#e1c263;font-weight:900;letter-spacing:5px;font-size:23px;text-decoration:none}}nav{{display:flex;gap:10px;flex-wrap:wrap}}nav a{{padding:10px 12px;border-radius:9px;color:#cbd5e1;text-decoration:none;font-size:12px}}nav a.active,nav a:hover{{background:#263650;color:#f4d77e}}main{{max-width:950px;margin:55px auto;padding:0 22px}}.panel{{background:linear-gradient(145deg,#17263e,#101827);border:1px solid #ffffff20;border-radius:24px;padding:clamp(25px,5vw,55px);box-shadow:0 25px 80px #0007}}.eyebrow{{color:#d6b65b;font-size:11px;letter-spacing:4px;font-weight:800}}h1{{font-size:clamp(30px,5vw,48px);margin:12px 0;color:#f4f6fb}}.sub{{color:#aab8ca;line-height:1.7;font-size:16px}}.content{{margin-top:28px;color:#cbd5e1;line-height:1.85}}.content h2{{color:#e5c76b;font-size:18px;margin-top:25px}}.actions{{display:flex;gap:12px;flex-wrap:wrap;margin-top:30px}}.btn{{display:inline-flex;padding:13px 18px;border-radius:10px;background:#d6b65b;color:#111827;font-weight:800;text-decoration:none}}.btn.secondary{{background:#293a55;color:#f1f5f9}}footer{{text-align:center;color:#718096;padding:30px;font-size:12px}}@media(max-width:700px){{header{{align-items:flex-start;flex-direction:column}}nav a{{padding:8px 5px}}nav a[href="/desktop/download"]{{display:none}}}}</style></head>
    <body><header><a class="brand" href="/desktop">AERON</a><nav>{links}</nav></header><main><section class="panel"><div class="eyebrow">MASTERING PERFORMANCE</div><h1>{titulo}</h1><p class="sub">{subtitulo}</p><div class="content">{conteudo}</div><div class="actions"><a class="btn secondary" href="/desktop">Voltar ao início</a></div></section></main><footer>AERON © 2026 · MASTERING PERFORMANCE</footer></body></html>"""


def _aeron_pdf_bytes(title, paragraphs):
    """Gera PDF A4 simples sem dependência externa, usando Helvetica/WinAnsi."""
    import textwrap as _tw
    lines = [title, "AERON · MASTERING PERFORMANCE", ""]
    for paragraph in paragraphs:
        lines.extend(_tw.wrap(paragraph, width=88) or [""])
        lines.append("")
    pages = [lines[i:i+48] for i in range(0, len(lines), 48)] or [[]]
    objects = []
    def add(obj):
        objects.append(obj)
        return len(objects)
    font_id = add(b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>")
    page_ids=[]
    for page_lines in pages:
        stream = ["BT", "/F1 10 Tf", "50 790 Td", "14 TL"]
        for line in page_lines:
            safe = line.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
            stream.append(f"({safe}) Tj")
            stream.append("T*")
        stream.append("ET")
        raw = "\n".join(stream).encode("cp1252", "replace")
        content_id = add(b"<< /Length %d >>\nstream\n" % len(raw) + raw + b"\nendstream")
        page_id = add(f"<< /Type /Page /Parent PAGESREF 0 R /MediaBox [0 0 595 842] /Resources << /Font << /F1 {font_id} 0 R >> >> /Contents {content_id} 0 R >>".encode())
        page_ids.append(page_id)
    kids = " ".join(f"{i} 0 R" for i in page_ids)
    pages_id = add(f"<< /Type /Pages /Kids [{kids}] /Count {len(page_ids)} >>".encode())
    catalog_id = add(f"<< /Type /Catalog /Pages {pages_id} 0 R >>".encode())
    for idx in page_ids:
        objects[idx-1] = objects[idx-1].replace(b"PAGESREF", str(pages_id).encode())
    out = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
    offsets=[0]
    for i,obj in enumerate(objects,1):
        offsets.append(len(out)); out.extend(f"{i} 0 obj\n".encode()); out.extend(obj); out.extend(b"\nendobj\n")
    xref=len(out); out.extend(f"xref\n0 {len(objects)+1}\n0000000000 65535 f \n".encode())
    for off in offsets[1:]: out.extend(f"{off:010d} 00000 n \n".encode())
    out.extend(f"trailer\n<< /Size {len(objects)+1} /Root {catalog_id} 0 R >>\nstartxref\n{xref}\n%%EOF".encode())
    return bytes(out)

TERMOS_AERON = ['Data de entrada em vigor: 20/01/2026', 'Estes Termos de Uso (“Termos”) regem o acesso e a utilização deste aplicativo (o “Serviço”). Ao aceder ou utilizar o Serviço, o utilizador concorda em ficar vinculado a estes Termos. Caso não concorde com os mesmos, não deverá aceder nem utilizar a aplicação.', '1. O Serviço', 'Concordamos em disponibilizar ao utilizador o Serviço, que inclui todos os recursos, funcionalidades, interfaces, tecnologias e software necessários ao seu funcionamento. O Serviço tem carácter educativo e demonstrativo, tendo sido desenvolvido por Rúben Cordeiro no âmbito da Prova de Aptidão Profissional (PAP).', 'Reservamo-nos o direito de modificar, suspender ou descontinuar qualquer parte do Serviço a qualquer momento, por motivos técnicos, legais ou operacionais.', '2. Elegibilidade e Idade Mínima', 'O Serviço destina-se exclusivamente a utilizadores com 18 anos ou mais. Ao utilizar a aplicação, o utilizador declara que cumpre este requisito e que não se encontra legalmente impedido de utilizar aplicações digitais.', '3. Uso Adequado do Serviço', 'O utilizador compromete-se a utilizar o Serviço de forma responsável, legal e ética. É expressamente proibido: fornecer informações falsas ou enganosas; tentar aceder a áreas restritas do sistema; explorar falhas de segurança; interferir no funcionamento normal da aplicação; utilizar engenharia reversa ou copiar o software.', '4. Responsabilidade do Utilizador', 'O utilizador é o único responsável pelas ações realizadas no Serviço. O autor da aplicação não se responsabiliza por uso indevido da aplicação, danos resultantes de erro de utilização ou falhas técnicas, interrupções ou indisponibilidades temporárias.', '5. Dados e Privacidade', 'Os dados eventualmente recolhidos pela aplicação são utilizados apenas para o seu funcionamento correto e não são vendidos nem partilhados com terceiros. Os dados são tratados de forma confidencial e segura.', '6. Propriedade Intelectual', 'Todo o conteúdo, design, código-fonte e elementos gráficos da aplicação são propriedade do autor, salvo indicação em contrário. O utilizador não adquire quaisquer direitos de propriedade sobre o Serviço.', '7. Suspensão ou Encerramento do Acesso', 'O acesso ao Serviço poderá ser suspenso ou encerrado caso o utilizador viole estes Termos ou utilize a aplicação de forma indevida ou ilegal.', '8. Alterações aos Termos', 'Os presentes Termos podem ser alterados a qualquer momento. O uso continuado da aplicação após alterações implica a aceitação dos novos Termos.', '9. Lei Aplicável', 'Estes Termos regem-se pela legislação aplicável em Portugal. Qualquer litígio será resolvido pelos tribunais competentes.', '10. Contacto', 'Para esclarecimentos relacionados com estes Termos, o utilizador poderá contactar o autor da aplicação.']
REGRAS_COMUNIDADE_AERON = [
    "1. Respeito: trata todos os membros com educação. Não são permitidos assédio, ameaças, discriminação ou perseguição.",
    "2. Conteúdo: não publiques conteúdo ilegal, violento, fraudulento, enganador, sexual envolvendo menores ou que viole direitos de terceiros.",
    "3. Spam: evita publicidade não autorizada, mensagens repetitivas, esquemas, phishing e ligações maliciosas.",
    "4. Identidade: não te faças passar por outra pessoa, marca, administrador ou entidade oficial.",
    "5. Segurança: não publiques dados pessoais teus ou de terceiros sem autorização. Nunca solicites palavras-passe ou códigos privados.",
    "6. Denúncias: utiliza as ferramentas de denúncia de forma responsável e não faças denúncias falsas ou abusivas.",
    "7. Moderação: violações podem resultar em aviso, remoção de conteúdo, suspensão temporária ou banimento, conforme a gravidade e reincidência.",
    "8. Comunidade automóvel: partilha informação e experiências de forma responsável; não incentives condução perigosa ou atividades ilegais.",
    "Estas regras são uma base inicial para a PAP e podem ser atualizadas para proteger a comunidade."
]

@app.route("/documentos/termos.pdf")
@app.route("/termos-condicoes.pdf")
def aeron_termos_pdf():
    from flask import make_response
    response = make_response(_aeron_pdf_bytes("Termos e Condições de Utilização", TERMOS_AERON))
    response.headers["Content-Type"] = "application/pdf"
    response.headers["Content-Disposition"] = 'attachment; filename="AERON_Termos_e_Condicoes.pdf"'
    return response

@app.route("/documentos/regras-comunidade.pdf")
@app.route("/regras-comunidade.pdf")
def aeron_regras_pdf():
    from flask import make_response
    response = make_response(_aeron_pdf_bytes("Regras da Comunidade AERON", REGRAS_COMUNIDADE_AERON))
    response.headers["Content-Type"] = "application/pdf"
    response.headers["Content-Disposition"] = 'attachment; filename="AERON_Regras_da_Comunidade.pdf"'
    return response

@app.route("/desktop/terms")
def aeron_desktop_terms():
    blocos = []
    for paragrafo in TERMOS_AERON:
        if re.match(r"^\d+\. ", paragrafo):
            blocos.append(f"<h2>{escape(paragrafo)}</h2>")
        else:
            blocos.append(f"<p>{escape(paragrafo)}</p>")
    conteudo = '<div class="actions"><a class="btn" href="/documentos/termos.pdf">Descarregar Termos e Condições (PDF)</a></div>' + ''.join(blocos)
    return aeron_info_page("Termos e Condições", "Termos de utilização da plataforma AERON.", conteudo, "/desktop/terms")


@app.route("/desktop/community-rules")
def aeron_desktop_community_rules():
    conteudo = '<h2>1. Respeito e convivência</h2><p>Trata todos os membros com educação. Não são permitidos assédio, ameaças, discriminação, perseguição, intimidação ou ataques pessoais.</p><h2>2. Publicações, comentários e mensagens</h2><p>Publica apenas conteúdos adequados e legais. São proibidos conteúdos fraudulentos, violentos, enganadores, spam, phishing, ameaças e materiais que violem direitos de terceiros. Não utilizes mensagens para perseguir ou incomodar outros membros.</p><h2>3. Identidade e transparência</h2><p>Não te faças passar por outra pessoa, marca, administrador ou entidade oficial. Não cries contas para contornar medidas de moderação.</p><h2>4. Privacidade e segurança</h2><p>Não publiques dados pessoais, fotografias privadas, moradas, contactos ou documentos de terceiros sem autorização. Nunca solicites palavras-passe ou códigos de autenticação.</p><h2>5. Cultura automóvel e segurança rodoviária</h2><p>Partilha experiências sobre automóveis de forma responsável. Não incentives corridas ilegais, condução perigosa, condução sob influência de álcool ou drogas ou comportamentos que coloquem pessoas em risco.</p><h2>6. Publicidade e comércio</h2><p>Não publiques publicidade repetitiva, promoções enganosas, produtos ilícitos ou ofertas fraudulentas. Em anúncios, apresenta informação verdadeira e respeita compradores e vendedores.</p><h2>7. Denúncias</h2><p>Utiliza as ferramentas de denúncia de forma responsável, com motivos claros e informação verdadeira. Denúncias falsas ou abusivas podem constituir uma violação destas regras.</p><h2>8. Moderação</h2><p>A equipa AERON pode analisar denúncias, remover conteúdos e aplicar avisos, restrições, suspensões ou banimentos, considerando a gravidade, o contexto e a reincidência.</p><h2>9. Proteção da plataforma</h2><p>Não explores falhas, não acedas a áreas sem autorização e não interfiras com o funcionamento do serviço. Comunica vulnerabilidades ao suporte.</p><h2>10. Atualização das regras</h2><p>Estas regras podem ser revistas para melhorar a segurança e acompanhar a evolução da comunidade. A versão publicada nesta página é a referência aplicável.</p><div style="text-align:center;margin:38px auto 8px;padding-top:24px;border-top:1px solid #ffffff22"><img src="/static/LOGO/AERON.png" alt="AERON" style="width:104px;height:104px;object-fit:contain;display:block;margin:0 auto 10px"><strong style="color:#e5c76b;letter-spacing:5px">AERON</strong><p style="margin-top:8px;color:#94a3b8">MASTERING PERFORMANCE · Comunidade, respeito e paixão automóvel</p></div><p><a class="btn" href="/documentos/regras-comunidade.pdf">Descarregar Regras da Comunidade (PDF)</a></p>'
    return aeron_info_page("Regras da Comunidade", "Normas de convivência, segurança e participação responsável na AERON.", conteudo, "/desktop/community-rules")


@app.route("/documentos/ai-termos-pt.pdf")
def aeron_ai_terms_pt_pdf():
    return redirect("https://raw.githubusercontent.com/PAPpython/recuperar-conta-app/main/Regras%20e%20termos%20/AI/AERON_AI_TERMS%26RULES_pt.pdf")

@app.route("/documentos/ai-terms-en.pdf")
def aeron_ai_terms_en_pdf():
    return redirect("https://raw.githubusercontent.com/PAPpython/recuperar-conta-app/main/Regras%20e%20termos%20/AI/AERON_AI_TERMS%26RULES_en.pdf")

@app.route("/desktop/ai-terms")
def aeron_desktop_ai_terms():
    conteudo = '<h2>Utilização responsável da AERON AI</h2><p>A AERON AI é uma ferramenta de apoio digital. Utiliza-a de forma responsável. As respostas podem conter erros ou informação desatualizada; confirma sempre os dados importantes.</p><h2>Conteúdos e pedidos</h2><p>Não utilizes a ferramenta para criar ameaças, assédio, fraude, conteúdos ilegais ou instruções destinadas a prejudicar pessoas, violar sistemas ou contornar mecanismos de segurança.</p><h2>Privacidade</h2><p>Evita introduzir palavras-passe, códigos de autenticação, dados financeiros, documentos pessoais ou informação confidencial de terceiros.</p><h2>Limitações</h2><p>As respostas destinam-se a apoio informativo e não substituem aconselhamento profissional.</p><h2>Documentos oficiais AERON AI</h2><div class="actions"><a class="btn" href="/documentos/ai-termos-pt.pdf">Abrir / Descarregar PDF · Português</a><a class="btn secondary" href="/documentos/ai-terms-en.pdf">Open / Download PDF · English</a></div>'
    return aeron_info_page("Regras e Termos AI", "Regras de utilização responsável das ferramentas de inteligência artificial.", conteudo, "/desktop/ai-terms")


@app.route("/desktop/download")
def aeron_desktop_download():
    url = (os.environ.get("AERON_WINDOWS_DOWNLOAD_URL") or "").strip()
    if url.startswith(("https://", "http://")):
        action = f'<a class="btn" href="{escape(url)}" download>↓ Transferir AERON para Windows</a>'
        status = "<p>O instalador para Windows está disponível para transferência.</p>"
    else:
        action = '<span class="btn" style="opacity:.65">↓ Download em breve</span>'
        status = "<p>O instalador ainda não foi publicado. Assim que o ficheiro estiver disponível numa versão oficial, o botão ficará ativo.</p>"
    conteudo = f"""<h2>A experiência AERON no Windows</h2><p>A versão para computador foi pensada para proporcionar acesso confortável à plataforma num ecrã maior, mantendo a identidade visual e as principais áreas da experiência AERON.</p><p>O objetivo é reunir num único ambiente a comunidade, os perfis, as publicações, as conversas e as ferramentas de participação.</p>{status}<h2>Antes de instalar</h2><p>Transfere apenas instaladores disponibilizados nesta página. Confirma a origem do ficheiro antes de o executares, evita fontes desconhecidas e mantém o sistema operativo atualizado.</p><h2>Compatibilidade</h2><p>Esta versão destina-se a computadores com Windows. A compatibilidade pode variar consoante a versão do sistema operativo e os componentes instalados.</p><h2>Atualizações</h2><p>Serão disponibilizadas novas versões sempre que existam melhorias, correções ou funcionalidades relevantes. Recomenda-se utilizar a versão mais recente publicada.</p><h2>Projeto académico</h2><p>AERON é um projeto desenvolvido por Rúben Cordeiro no âmbito da Prova de Aptidão Profissional, com foco na experiência digital, comunidade e cultura automóvel.</p><div class="actions">{action}</div>"""
    return aeron_info_page("Download AERON", "Aplicação para computador · Windows.", conteudo, "/desktop/download")


@app.route("/desktop/info")
def aeron_desktop_info():
    conteudo = '<h2>Uma plataforma criada em torno da comunidade</h2><p>A AERON é uma plataforma digital concebida para aproximar pessoas através da tecnologia e da paixão pelo mundo automóvel. O projeto oferece um espaço onde cada membro pode construir a sua identidade, acompanhar novidades, partilhar experiências e participar numa comunidade com interesses comuns.</p><h2>Missão e visão</h2><p>A missão da AERON é tornar a participação numa comunidade digital mais simples, organizada e envolvente. A visão passa por desenvolver um ecossistema que valorize a criatividade, a partilha de conhecimento, a cultura automóvel e a inovação tecnológica.</p><h2>O que podes fazer na AERON</h2><ul><li><strong>Perfil pessoal:</strong> apresenta a tua identidade, fotografia, banner e informações que escolhas partilhar.</li><li><strong>Publicações:</strong> cria conteúdos e interage através de comentários, reações e partilhas.</li><li><strong>Comunicação:</strong> acompanha notificações e utiliza as mensagens para comunicar com outros membros.</li><li><strong>Comunidades:</strong> participa em espaços de interesse e partilha experiências sobre automóveis e tecnologia.</li><li><strong>Assistência:</strong> utiliza as ferramentas de suporte e denúncia quando precisares de ajuda.</li></ul><h2>Experiência em vários dispositivos</h2><p>A AERON disponibiliza uma interface adaptada a computadores e dispositivos móveis. A navegação e a disposição dos conteúdos ajustam-se ao tamanho do ecrã, preservando a identidade visual do projeto.</p><h2>Segurança e privacidade</h2><p>Mantém as credenciais privadas, escolhe uma palavra-passe única, termina sessões em dispositivos partilhados e não divulgues códigos de autenticação ou recuperação. Consulta os Termos e Condições e as Regras da Comunidade para conhecer as responsabilidades associadas à utilização da plataforma.</p><h2>Comunidade e moderação</h2><p>Uma comunidade saudável depende da participação responsável de todos. Evita conteúdos abusivos ou fraudulentos e utiliza as ferramentas de denúncia com honestidade. A equipa poderá analisar situações e aplicar medidas de moderação adequadas.</p><h2>Inteligência artificial e inovação</h2><p>As ferramentas de inteligência artificial podem apoiar a descoberta de informação e a interação. Os resultados devem ser avaliados criticamente e não substituem aconselhamento especializado. Não introduzas dados pessoais sensíveis ou credenciais em pedidos dirigidos a sistemas de IA.</p><h2>Um projeto académico em evolução</h2><p>AERON foi desenvolvido por Rúben Cordeiro no âmbito da Prova de Aptidão Profissional (PAP), demonstrando a aplicação prática de desenvolvimento web, gestão de contas, bases de dados e mecanismos de interação social.</p><div style="text-align:center;margin:36px 0 0;padding-top:24px;border-top:1px solid #ffffff20"><img src="/static/LOGO/AERON.png" alt="AERON" style="width:90px;height:90px;object-fit:contain"><p style="color:#e5c76b;font-weight:900;letter-spacing:5px">AERON · MASTERING PERFORMANCE</p></div>'
    return aeron_info_page("Site Informativo", "Conhece o projeto, a sua missão, as funcionalidades e os princípios da comunidade.", conteudo, "/desktop/info")


@app.route("/mobile/home", methods=["GET"])
def aeron_mobile_home():

    if request.args.get("layout") == "desktop":
        return redirect("/desktop/home")
    user = mobile_user_atual()

    if not user:
        session.clear()
        return redirect("/mobile")

    html_home = """
    <!DOCTYPE html>
    <html lang="pt">

    <head>

        <meta charset="UTF-8">

        <meta name="viewport"
              content="width=device-width, initial-scale=1">

        <meta name="theme-color" content="#080d18">

        <link rel="icon" type="image/png" href="/static/LOGO/AERON.png">

        <title>AERON</title>

        <style>

            * {
                box-sizing: border-box;
                margin: 0;
                padding: 0;
                font-family: Arial, sans-serif;
            }

            body {
                background: #080d18;
                color: #f1f5f9;
                min-height: 100vh;
                padding-bottom: 90px;
            }

            header {
                height: 66px;
                background: rgba(16,24,39,.98);
                border-bottom: 1px solid #263247;
                display: flex;
                align-items: center;
                justify-content: space-between;
                padding: 0 17px;
                position: sticky;
                top: 0;
                z-index: 20;
            }

            .brand {
                display: flex;
                align-items: center;
                gap: 9px;
                color: #d4af37;
                font-size: 23px;
                font-weight: 900;
                letter-spacing: 3px;
            }

            .brand img {
                width: 36px;
                height: 36px;
                object-fit: contain;
            }

            .menu-button {
                width: 42px;
                height: 42px;
                border: 1px solid #334155;
                border-radius: 12px;
                background: #1e293b;
                color: white;
                font-size: 24px;
                cursor: pointer;
            }

            .menu {
                position: fixed;
                top: 73px;
                right: 12px;
                width: min(320px, calc(100vw - 24px));
                max-height: calc(100vh - 92px);
                overflow-y: auto;
                overscroll-behavior: contain;
                scrollbar-width: thin;
                scrollbar-color: #64748b #172033;
                background: #172033;
                border: 1px solid #334155;
                border-radius: 14px;
                padding: 8px;
                z-index: 40;
                display: none;
                box-shadow: 0 15px 35px #0009;
            }

            .menu button {
                width: 100%;
                background: transparent;
                color: #e2e8f0;
                text-align: left;
                padding: 13px 12px;
                border: none;
                border-radius: 9px;
                cursor: pointer;
                font-size: 13px;
            }

            .menu button:hover {
                background: #263449;
            }

            .menu .logout {
                color: #f87171;
                border-top: 1px solid #334155;
                margin-top: 5px;
            }

            main {
                max-width: 720px;
                margin: auto;
                padding: 20px 14px 35px;
            }

            .welcome {
                background:
                    radial-gradient(circle at top right,
                        rgba(212,175,55,.13),
                        transparent 45%),
                    linear-gradient(135deg,#17243b,#101827);
                border: 1px solid #34445c;
                border-radius: 19px;
                padding: 19px;
                margin-bottom: 24px;
                display: flex;
                align-items: center;
                gap: 14px;
            }

            .welcome-avatar {
                width: 62px;
                height: 62px;
                min-width: 62px;
                border-radius: 50%;
                object-fit: cover;
                background: #263449;
                border: 2px solid #d4af37;
            }

            .welcome-info {
                min-width: 0;
                flex: 1;
            }

            .welcome-label {
                color: #94a3b8;
                font-size: 10px;
                margin-bottom: 5px;
                text-transform: uppercase;
                letter-spacing: 1px;
            }

            .welcome-name {
                font-size: 18px;
                font-weight: bold;
                overflow-wrap: anywhere;
            }

            .welcome-user {
                color: #d4af37;
                font-size: 12px;
                margin-top: 5px;
            }

            .welcome-coins {
                color: #facc15;
                font-size: 12px;
                margin-top: 8px;
            }

            .section-heading {
                margin: 25px 2px 15px;
            }

            .section-title {
                font-size: 19px;
                font-weight: bold;
            }

            .section-subtitle {
                color: #64748b;
                font-size: 11px;
                margin-top: 5px;
            }

            .panel {
                display: none;
                margin-bottom: 20px;
            }

            .profile-card {
                background: #111827;
                border: 1px solid #263247;
                border-radius: 18px;
                overflow: hidden;
                margin-bottom: 16px;
            }

            .profile-cover {
                width: 100%;
                height: clamp(250px, 30vw, 390px);
                min-height: 250px;
                max-height: 390px;
                background-color: #03060c;
                background-size: contain;
                background-repeat: no-repeat;
                background-position: center center;
                border-bottom: 1px solid #334155;
            }

            .profile-main {
                padding: 0 18px 20px;
            }

            .profile-avatar-container {
                margin-top: -43px;
                margin-bottom: 13px;
            }

            .profile-avatar {
                width: 88px;
                height: 88px;
                object-fit: cover;
                border-radius: 50%;
                border: 4px solid #111827;
                outline: 2px solid #d4af37;
                background: #263449;
            }

            .profile-name {
                font-size: 21px;
                font-weight: bold;
                overflow-wrap: anywhere;
            }

            .profile-username {
                color: #d4af37;
                font-size: 13px;
                margin-top: 6px;
            }

            .profile-id {
                display: inline-flex;
                gap: 5px;
                margin-top: 12px;
                background: #1e293b;
                border: 1px solid #334155;
                border-radius: 8px;
                padding: 7px 10px;
                color: #94a3b8;
                font-size: 11px;
            }

            .profile-bio-box {
                background: #172033;
                border: 1px solid #263449;
                border-radius: 12px;
                padding: 14px;
                margin-top: 18px;
            }

            .profile-field-label {
                color: #94a3b8;
                font-size: 10px;
                text-transform: uppercase;
                letter-spacing: 1px;
                margin-bottom: 8px;
            }

            .profile-bio {
                color: #e2e8f0;
                font-size: 13px;
                line-height: 1.7;
                overflow-wrap: anywhere;
            }

            .profile-details {
                display: grid;
                grid-template-columns: 1fr 1fr;
                gap: 10px;
                margin-top: 13px;
            }

            .detail-box {
                background: #172033;
                border: 1px solid #263449;
                border-radius: 11px;
                padding: 12px;
                min-width: 0;
            }

            .detail-value {
                font-size: 13px;
                font-weight: bold;
                overflow-wrap: anywhere;
            }

            .post {
                background: #111827;
                border: 1px solid #263247;
                border-radius: 16px;
                padding: 16px;
                margin-bottom: 15px;
                box-shadow: 0 5px 18px #0002;
            }

            .post-header {
                display: flex;
                align-items: center;
                gap: 11px;
                margin-bottom: 14px;
            }

            .post-avatar {
                width: 44px;
                height: 44px;
                min-width: 44px;
                border-radius: 50%;
                object-fit: cover;
                background: #263449;
                border: 1px solid #475569;
            }

            .post-author-info {
                min-width: 0;
                flex: 1;
            }

            .post-author {
                font-weight: bold;
                font-size: 14px;
                overflow-wrap: anywhere;
            }

            .post-date {
                font-size: 11px;
                color: #64748b;
                margin-top: 5px;
            }

            .post-text {
                font-size: 14px;
                line-height: 1.75;
                white-space: pre-wrap;
                overflow-wrap: anywhere;
                color: #e2e8f0;
            }

            .post-image {
                width: 100%;
                max-height: 440px;
                border-radius: 12px;
                margin-top: 13px;
                object-fit: contain;
                background: #080d18;
            }

            .post-stats {
                display: flex;
                flex-wrap: wrap;
                align-items: center;
                gap: 17px;
                margin-top: 15px;
                padding-top: 13px;
                border-top: 1px solid #263247;
                color: #94a3b8;
                font-size: 12px;
            }

            .like-button {
                background: transparent;
                color: #d4af37;
                border: none;
                cursor: pointer;
                font-size: 12px;
                padding: 0;
            }

            .delete-post {
                background: transparent;
                border: none;
                color: #f87171;
                cursor: pointer;
                font-size: 12px;
                margin-left: auto;
            }

            .notification {
                display: flex;
                gap: 11px;
                padding: 15px 0;
                border-bottom: 1px solid #263247;
            }

            .notification:last-child {
                border-bottom: none;
            }

            .notification-icon {
                width: 38px;
                height: 38px;
                min-width: 38px;
                border-radius: 50%;
                background: #263449;
                display: flex;
                align-items: center;
                justify-content: center;
            }

            .notification-content {
                flex: 1;
                min-width: 0;
                font-size: 13px;
                line-height: 1.5;
                overflow-wrap: anywhere;
            }

            .notification small {
                color: #64748b;
                display: block;
                margin-top: 5px;
            }

            .empty {
                text-align: center;
                padding: 30px 18px;
                color: #94a3b8;
                background: #111827;
                border: 1px solid #263247;
                border-radius: 15px;
                font-size: 13px;
                line-height: 1.7;
            }

            .create-card {
                background: #111827;
                border: 1px solid #263247;
                border-radius: 17px;
                padding: 17px;
            }

            .create-card textarea {
                width: 100%;
                min-height: 145px;
                resize: vertical;
                padding: 14px;
                border-radius: 11px;
                border: 1px solid #334155;
                background: #080d18;
                color: white;
                outline: none;
                font-size: 14px;
                line-height: 1.6;
            }

            .create-card textarea:focus {
                border-color: #d4af37;
            }

            .create-actions {
                display: flex;
                justify-content: space-between;
                align-items: center;
                gap: 10px;
                margin-top: 14px;
                flex-wrap: wrap;
            }

            .image-label {
                display: inline-flex;
                align-items: center;
                gap: 7px;
                padding: 11px 13px;
                border-radius: 9px;
                background: #1e293b;
                border: 1px solid #334155;
                color: #e2e8f0;
                font-size: 12px;
                cursor: pointer;
            }

            .publish-button {
                padding: 12px 20px;
                border: none;
                border-radius: 9px;
                background: #d4af37;
                color: #080d18;
                font-weight: bold;
                cursor: pointer;
            }

            .publish-button:disabled {
                opacity: .5;
            }

            .image-preview {
                display: none;
                margin-top: 13px;
            }

            .image-preview img {
                width: 100%;
                max-height: 250px;
                object-fit: contain;
                border-radius: 11px;
                background: #080d18;
            }

            .remove-image {
                display: block;
                margin-top: 7px;
                color: #f87171;
                background: transparent;
                border: none;
                cursor: pointer;
                font-size: 12px;
            }

            .counter {
                color: #64748b;
                font-size: 11px;
                text-align: right;
                margin-top: 8px;
            }

            .form-message {
                font-size: 13px;
                margin-top: 12px;
                line-height: 1.5;
            }

            .mobile-action {
                display:flex;align-items:center;gap:10px;padding:13px;background:#172033;
                border:1px solid #334155;border-radius:12px;margin-bottom:10px;color:#e2e8f0;
            }

            .bottom-nav {
                position: fixed;
                bottom: 0;
                left: 0;
                right: 0;
                min-height: 72px;
                background: rgba(16,24,39,.98);
                border-top: 1px solid #263247;
                display: flex;
                justify-content: space-around;
                align-items: center;
                z-index: 15;
                padding-bottom: env(safe-area-inset-bottom);
                backdrop-filter: blur(12px);
            }

            .bottom-nav button {
                background: transparent;
                border: none;
                color: #94a3b8;
                font-size: 10px;
                cursor: pointer;
                flex: 1;
                min-height: 65px;
                display: flex;
                flex-direction: column;
                align-items: center;
                justify-content: center;
                gap: 5px;
            }

            .bottom-nav button span {
                font-size: 20px;
            }

            .bottom-nav button.active {
                color: #d4af37;
            }

            .bottom-nav button.create-nav span {
                width: 35px;
                height: 35px;
                display: flex;
                align-items: center;
                justify-content: center;
                border-radius: 11px;
                background: #d4af37;
                color: #080d18;
                font-size: 25px;
                font-weight: bold;
            }

            @media(max-width:380px) {
                .profile-details { grid-template-columns: 1fr; }
                .welcome { padding: 14px; }
            }

            /* Layout desktop: mesma identidade AERON, com conteúdo mais largo. */
            @media(min-width:900px) {
                body { padding-bottom: 108px; }
                main { max-width: 1180px; margin: 0 auto; padding: 24px 28px; }
                header { padding: 0 max(28px, calc((100vw - 1180px)/2)); }
                .bottom-nav { position: fixed; left: 50%; transform: translateX(-50%); bottom: 18px; width: min(1180px, calc(100% - 56px)); max-width: 1180px; margin: 0; border: 1px solid #263247; border-radius: 16px; box-shadow: 0 12px 35px #0009; }
                .bottom-nav button { min-height: 58px; flex-direction: row; font-size: 13px; }
                .bottom-nav button span { font-size: 19px; }
                .menu { right: max(24px, calc((100vw - 1180px)/2)); }
                .create-card, .profile-card, .post { border-radius: 16px; }
            }

        </style>

    </head>

    <body>

        <header>

            <div class="brand">

                <img src="/static/LOGO/AERON.png"
                     alt="AERON"
                     onerror="this.style.display='none'">

                AERON

            </div>

            <button class="menu-button"
                    onclick="toggleMenu()"
                    aria-label="Abrir menu">
                ⋮
            </button>

        </header>


        <div class="menu" id="menu">

            <button onclick="abrirLink('/suporte/new')">
                🎧 Suporte
            </button>

            <button onclick="abrirAmigos()">
                👥 Adicionar amigos
            </button>

            <button type="button" onclick="abrirBloqueados()">
                🚫 Utilizadores bloqueados
            </button>

            <button onclick="abrirAeronAI()">
                ✨ AERON AI
            </button>

            <button onclick="abrirLeitorQR()">
                📷 Leitor QR
            </button>

            <button onclick="abrirPrivacidade()">
                🔒 Privacidade e Segurança
            </button>

            <button onclick="abrirSessoes()">
                💻 Sessões
            </button>

            <button onclick="abrirCreditos()">
                ⭐ Créditos
            </button>

            <button onclick="abrirLink('/mobile/authorized')">
                🔐 Entradas autorizadas por QR
            </button>

            <button class="logout" onclick="terminarSessao()">
                ↪ Terminar sessão
            </button>

        <details class="aeron-more-info-mobile"><summary>Mais informação</summary><a href="/desktop/download">Download AERON</a></details></div>


        <main>

            <div class="welcome">

                <img id="welcome-avatar"
                     class="welcome-avatar"
                     src="/static/avatars/default.png"
                     alt="Avatar">

                <div class="welcome-info">

                    <div class="welcome-label">
                        Bem-vindo à AERON
                    </div>

                    <div class="welcome-name" id="welcome-name">
                        A carregar...
                    </div>

                    <div class="welcome-user" id="welcome-user"></div>

                    <div class="welcome-coins" id="welcome-coins">
                        🪙 0 moedas
                    </div>

                </div>

            </div>


            <!-- FEED -->

            <section id="feed-section">

                <div class="section-heading">

                    <h2 class="section-title">Publicações</h2>

                    <p class="section-subtitle">
                        Descobre o que acontece na comunidade AERON.
                    </p>

                </div>

                <div id="feed">
                    <div class="empty">A carregar publicações...</div>
                </div>

            </section>


            <!-- CRIAR PUBLICAÇÃO -->

            <section id="create-section" class="panel">

                <div class="section-heading">

                    <h2 class="section-title">Criar publicação</h2>

                    <p class="section-subtitle">
                        Partilha algo com a comunidade AERON.
                    </p>

                </div>

                <div class="create-card">

                    <div style="display:flex;gap:7px;flex-wrap:wrap;margin-bottom:10px" class="composer-toolbar">
                        <button type="button" class="publish-button" style="padding:8px 12px" onclick="aplicarFormatacaoPost('bold')"><strong>B</strong></button>
                        <button type="button" class="publish-button" style="padding:8px 12px" onclick="aplicarFormatacaoPost('italic')"><em>I</em></button>
                        <button type="button" class="publish-button" style="padding:8px 12px" onclick="aplicarFormatacaoPost('underline')"><u>U</u></button>
                        <span style="color:#94a3b8;font-size:12px;align-self:center">Clica para formatar a palavra atual ou o texto escrito.</span>
                    </div>
                    <textarea id="post-text" maxlength="500" placeholder="O que gostarias de partilhar?" style="min-height:150px"></textarea>
                    <div id="post-format-preview" class="post-text" style="display:none;margin-top:10px;padding:12px;border:1px dashed #475569;border-radius:10px;background:#080d18">
                        Pré-visualização da formatação
                    </div>

                    <div class="counter">
                        <span id="char-count">0</span>/500
                    </div>

                    <div class="create-actions">

                        <label class="image-label" for="post-image">📷 Adicionar imagens</label>
                        <input id="post-image" type="file" accept="image/png,image/jpeg,image/webp" multiple hidden>
                        <label class="image-label" for="post-files">📎 Anexar ficheiros/documentos</label>
                        <input id="post-files" type="file" accept=".pdf,.doc,.docx,.xls,.xlsx,.ppt,.pptx,.txt,.csv,.zip,.rar" multiple hidden>
                        <button
                            class="publish-button"
                            id="publish-button"
                            onclick="publicarPost()"
                        >
                            PUBLICAR
                        </button>

                    </div>

                    <div id="image-preview" class="image-preview">

                        <img id="preview-image" alt="Pré-visualização">

                        <button class="remove-image"
                                onclick="removerImagem()">
                            ✕ Remover anexos
                        </button>

                    </div>

                    <div id="post-attachments-list" style="color:#94a3b8;font-size:12px;margin-top:10px"></div>
                    <p id="publish-message" class="form-message"></p>

                </div>

            </section>


            <!-- PERFIL -->

            <section id="profile-section" class="panel">

                <div class="section-heading">

                    <h2 class="section-title">O meu perfil</h2>

                    <p class="section-subtitle">
                        As tuas informações na comunidade AERON.
                    </p>

                </div>

                <div class="profile-card">

                    <div class="profile-cover" id="profile-cover"></div>

                    <div class="profile-main">

                        <div class="profile-avatar-container">

                            <img id="profile-avatar"
                                 class="profile-avatar"
                                 src="/static/avatars/default.png"
                                 alt="Avatar">

                        </div>

                        <div class="profile-name" id="profile-name">
                            A carregar...
                        </div>

                        <div class="profile-username" id="profile-username">
                            @username <span id="profile-verified-badge" style="display:none;color:#55a7ff;font-weight:900" title="Conta verificada AERON"> ✓</span>
                        </div>

                        <div class="profile-id">
                            🆔 ID:
                            <strong id="profile-id">---</strong>
                            <div id="profile-public-role" style="color:#e7c96d;font-size:12px;margin-top:5px">Utilizador</div>
                            <div id="profile-profession-label" style="color:#9eafc7;font-size:12px;margin-top:3px"></div>
                        </div>

                        <div class="profile-actions" style="display:flex;gap:9px;flex-wrap:wrap;margin-top:15px">
                        <button class="publish-button" type="button" onclick="abrirEditorAvatar()">🖼 Alterar avatar</button>
                        <button class="publish-button" type="button" onclick="abrirEditorBanner()">🎨 Alterar banner</button>
                        <button class="publish-button" type="button" onclick="abrirEditorPerfil()">✏️ Alterar nome e biografia</button>
                    </div>

                    <div id="banner-edit-box" class="post" style="display:none;margin-top:14px">
                        <h3 style="margin-bottom:8px">Loja de banners</h3>
                        <p style="color:#94a3b8;font-size:12px;margin-bottom:12px">Os banners são desbloqueados com moedas. O primeiro custa 250 moedas e os seguintes 500 moedas.</p>
                        <div id="banner-options" style="display:grid;grid-template-columns:repeat(auto-fill,minmax(205px,1fr));gap:14px;width:100%;max-height:65vh;overflow-y:auto;padding:5px"></div>
                        <button class="publish-button" type="button" style="background:#334155;color:white;margin-top:12px" onclick="fecharEditorBanner()">Fechar</button>
                    </div>

                    <div id="profile-edit-box" class="post" style="display:none;margin-top:14px">
                        <h3 style="margin-bottom:12px">Editar perfil</h3>
                        <label for="edit-profile-name" class="profile-field-label">Nome</label>
                        <input id="edit-profile-name" maxlength="120" style="width:100%;padding:12px;border-radius:9px;background:#080d18;color:white;border:1px solid #334155;margin-bottom:12px">
                        <label for="edit-profile-bio" class="profile-field-label">Biografia</label>
                        <textarea id="edit-profile-bio" maxlength="175" rows="3" style="width:100%;padding:12px;border-radius:9px;background:#080d18;color:white;border:1px solid #334155"></textarea>
                        <div style="display:flex;gap:8px;margin-top:12px">
                            <button class="publish-button" type="button" onclick="guardarPerfilMobile()">Guardar</button>
                            <button class="publish-button" type="button" style="background:#334155;color:white" onclick="fecharEditorPerfil()">Cancelar</button>
                        </div>
                    </div>

                    <div id="avatar-edit-box" class="post" style="display:none;margin-top:14px">
                        <h3 style="margin-bottom:12px">Loja de avatares</h3>
                        <div id="avatar-options" style="display:grid;grid-template-columns:repeat(auto-fill,minmax(64px,1fr));gap:10px"></div>
                        <button class="publish-button" type="button" style="background:#334155;color:white;margin-left:6px" onclick="fecharEditorAvatar()">Fechar</button>
                    </div>

                        <div class="profile-bio-box">

                            <div class="profile-field-label">
                                Biografia
                            </div>

                            <p class="profile-bio" id="profile-bio">
                                Ainda não existe uma biografia.
                            </p>

                        </div>

                        <div class="profile-bio-box" style="margin-top:12px">
                            <div class="profile-field-label">SOBRE MIM</div>
                            <div id="profile-about-display" style="color:#cbd5e1;line-height:1.7">Ainda não adicionaste informações sobre ti.</div>
                            <button class="publish-button" type="button" style="margin-top:10px" onclick="editarSobreMim()">Editar Sobre Mim</button>
                            <div id="profile-about-editor" style="display:none;margin-top:12px">
                                <label class="profile-field-label">Profissão</label><input id="about-profession" maxlength="120" style="width:100%;padding:10px;background:#080d18;color:white;border:1px solid #334155;border-radius:8px;margin:5px 0 10px">
                                <label class="profile-field-label">Aniversário</label><input id="about-birthday" type="date" style="width:100%;padding:10px;background:#080d18;color:white;border:1px solid #334155;border-radius:8px;margin:5px 0 10px">
                                <label class="profile-field-label">Interesses</label><textarea id="about-interests" rows="3" maxlength="2000" style="width:100%;padding:10px;background:#080d18;color:white;border:1px solid #334155;border-radius:8px;margin:5px 0 10px"></textarea>
                                <label class="profile-field-label">Website</label><input id="about-website" type="url" placeholder="https://" maxlength="500" style="width:100%;padding:10px;background:#080d18;color:white;border:1px solid #334155;border-radius:8px;margin:5px 0 10px">
                                <label class="profile-field-label">Estado</label><select id="about-status" style="width:100%;padding:10px;background:#080d18;color:white;border:1px solid #334155;border-radius:8px;margin:5px 0 10px"><option value="">Sem estado</option><option value="gaming">🎮 A jogar</option><option value="music">🎵 A ouvir música</option><option value="coding">💻 A programar</option></select>
                                <label class="profile-field-label">Estado personalizado</label><input id="about-custom-status" maxlength="120" style="width:100%;padding:10px;background:#080d18;color:white;border:1px solid #334155;border-radius:8px;margin:5px 0 10px">
                                <label class="profile-field-label">Ausente até</label><input id="about-vacation" type="date" style="width:100%;padding:10px;background:#080d18;color:white;border:1px solid #334155;border-radius:8px;margin:5px 0 10px">
                                <button class="publish-button" type="button" onclick="guardarSobreMim()">Guardar</button>
                                <button class="publish-button" type="button" style="background:#334155;color:white" onclick="document.getElementById('profile-about-editor').style.display='none'">Cancelar</button>
                            </div>
                        </div>

                        <div class="profile-details">

                            <div class="detail-box">

                                <div class="profile-field-label">
                                    Nome
                                </div>

                                <div class="detail-value" id="profile-first-name">
                                    ---
                                </div>

                            </div>

                            <div class="detail-box">

                                <div class="profile-field-label">
                                    Publicações
                                </div>

                                <div class="detail-value" id="profile-post-count">
                                    0
                                </div>

                            </div>

                            <div class="detail-box">

                                <div class="profile-field-label">
                                    Moedas AERON
                                </div>

                                <div class="detail-value" id="profile-coins">
                                    🪙 0
                                </div>

                            </div>

                            <div class="detail-box">

                                <div class="profile-field-label">
                                    Identificador
                                </div>

                                <div class="detail-value" id="profile-identifier">
                                    ---
                                </div>

                            </div>

                        </div>

                    </div>

                </div>

                <div class="section-heading">
                    <h2 class="section-title">As minhas publicações</h2>
                </div>
                <div id="my-posts"><div class="empty">A carregar publicações...</div></div>

                <div class="section-heading" style="margin-top:22px">
                    <h2 class="section-title">🚘 A minha garagem</h2>
                    <p class="section-subtitle">Os automóveis que escolheste mostrar no teu perfil.</p>
                </div>
                <div id="profile-garage-list" class="profile-details" style="grid-template-columns:repeat(auto-fill,minmax(190px,1fr))"><div class="empty">A carregar garagem...</div></div>

                <div class="section-heading" style="margin-top:22px">
                    <h2 class="section-title">☆ Lista de desejos</h2>
                    <p class="section-subtitle">Os automóveis que gostarias de ter.</p>
                </div>
                <div id="profile-wishlist-list" class="profile-details" style="grid-template-columns:repeat(auto-fill,minmax(190px,1fr))"><div class="empty">A carregar lista de desejos...</div></div>

            </section>


            <!-- NOTIFICAÇÕES -->

            <section id="notifications-section" class="panel">

                <div class="section-heading">

                    <h2 class="section-title">Notificações</h2>

                    <p class="section-subtitle">
                        Mantém-te a par da tua atividade.
                    </p>

                </div>

                <a href="/avisos" style="display:inline-flex;align-items:center;gap:7px;margin:0 0 14px;padding:10px 14px;border:1px solid #8a7135;border-radius:10px;color:#e7c96d;text-decoration:none;background:#101d30">🔔 Avisos da conta</a>

                <div class="post" id="notifications-list">
                    A carregar notificações...
                </div>

            </section>


            <!-- MENSAGENS -->
            <section id="messages-section" class="panel">
                <div class="section-heading">
                    <h2 class="section-title">Mensagens</h2>
                    <p class="section-subtitle">As conversas são partilhadas com a aplicação AERON.</p>
                </div>
                <div style="display:flex;gap:7px;flex-wrap:wrap;margin-bottom:14px">
                    <button class="publish-button" onclick="carregarMensagens('accepted')">Aceites</button>
                    <button class="publish-button" style="background:#334155;color:white" onclick="carregarMensagens('requests')">Pedidos</button>
                </div>
                <div id="messages-list"><div class="empty">A carregar mensagens...</div></div>
                <div id="message-chat" class="post aeron-chat" style="display:none;margin-top:15px">
                    <div style="display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap">
                        <a id="chat-profile-link" href="#" style="display:flex;align-items:center;gap:10px;color:inherit;text-decoration:none;min-width:0">
                            <img id="chat-avatar" src="/static/avatars/default.png" alt="Avatar" style="width:42px;height:42px;border-radius:50%;object-fit:cover">
                            <span style="min-width:0"><strong id="chat-title">Conversa</strong><small id="chat-username" style="display:block;color:#94a3b8"></small></span>
                        </a>
                        <div style="display:flex;gap:6px;flex-wrap:wrap">
                            <button class="publish-button" type="button" style="background:#334155;color:white" onclick="menuConversaAeron()">⋯ Opções</button>
                            <button class="publish-button" type="button" style="background:#334155;color:white" onclick="fecharConversa()">Fechar</button>
                        </div>
                    </div>
                    <div id="chat-history" style="max-height:52vh;min-height:180px;overflow-y:auto;margin:15px 0;overscroll-behavior:contain"></div>
                    <form id="chat-form" style="display:flex;gap:8px;align-items:center;flex-wrap:wrap">
                        <input id="chat-input" maxlength="4000" placeholder="Escreve uma mensagem..." style="flex:1;min-width:120px;padding:12px;border-radius:9px;background:#080d18;color:white;border:1px solid #334155" required>
                        <button class="publish-button" type="submit">Enviar</button>
                    </form>
                    <div style="display:flex;gap:8px;flex-wrap:wrap;margin-top:9px">
                        <label class="publish-button" style="cursor:pointer">📷 Fotografia<input id="chat-image-file" type="file" accept="image/jpeg,image/png,image/webp,image/gif" hidden onchange="enviarAnexoMensagem(this,'image',false)"></label>
                        <label class="publish-button" style="cursor:pointer">🎙️ Áudio<input id="chat-audio-file" type="file" accept="audio/*" hidden onchange="enviarAnexoMensagem(this,'audio',false)"></label>
                        <label class="publish-button" style="cursor:pointer">👁️ Foto única<input id="chat-once-file" type="file" accept="image/jpeg,image/png,image/webp" hidden onchange="enviarAnexoMensagem(this,'image',true)"></label>
                        <button id="chat-voice-record" class="publish-button" type="button" onclick="gravarAudioAeron()">🎙️ Gravar voz</button>
                    </div>
                    <p style="color:#94a3b8;font-size:11px;margin:8px 0 0">As capturas de ecrã não podem ser impedidas de forma absoluta pelo site.</p>
                </div>
            </section>

            <!-- ADICIONAR AMIGOS -->
            <section id="friends-section" class="panel">
                <div class="section-heading">
                    <h2 class="section-title">Adicionar amigos</h2>
                    <p class="section-subtitle">Pesquisa por ID ou username.</p>
                </div>
                <div class="post">
                    <div style="display:flex;gap:8px">
                        <input id="friend-search-input" placeholder="ID ou nome de utilizador" style="flex:1;min-width:0;padding:12px;border-radius:9px;background:#080d18;color:white;border:1px solid #334155">
                        <button class="publish-button" onclick="pesquisarAmigos()">Pesquisar</button>
                    </div>
                </div>
                <div id="friends-results"><div class="empty">Pesquisa pessoas para encontrares amigos.</div></div>
            </section>

            <!-- AERON AI -->
            <section id="aeron-ai-section" class="panel">
                <div class="section-heading">
                    <h2 class="section-title">AERON AI</h2>
                    <p class="section-subtitle">Assistente inteligente da comunidade automóvel.</p>
                </div>
                <div class="post">
                    <div id="ai-chat-history" style="min-height:180px;max-height:55vh;overflow-y:auto;margin-bottom:14px">
                        <div class="empty">Olá! Sou a AERON AI. Em que posso ajudar?</div>
                    </div>
                    <form id="ai-chat-form">
                        <textarea id="ai-question" rows="3" maxlength="4000" placeholder="Faz uma pergunta sobre automóveis..." style="width:100%;padding:13px;border-radius:10px;background:#080d18;color:white;border:1px solid #334155;resize:vertical"></textarea>
                        <button class="publish-button" type="submit" style="margin-top:10px">Enviar pergunta</button>
                    </form>
                    <p id="ai-status" class="form-message" style="color:#94a3b8"></p>
                </div>
            </section>

            <!-- LEITOR QR -->
            <section id="qr-reader-section" class="panel">
                <div class="section-heading">
                    <h2 class="section-title">Leitor de códigos QR</h2>
                    <p class="section-subtitle">Lê códigos QR com a câmara ou seleciona uma imagem.</p>
                </div>
                <div class="post">
                    <video id="qr-video" playsinline muted style="display:none;width:100%;max-height:360px;background:#000;border-radius:12px"></video>
                    <div style="display:flex;gap:8px;flex-wrap:wrap;margin-top:10px">
                        <button class="publish-button" onclick="iniciarLeitorQR()">Ativar câmara</button>
                        <button class="publish-button" style="background:#334155;color:white" onclick="pararLeitorQR()">Parar câmara</button>
                    </div>
                    <label class="profile-field-label" for="qr-image-input" style="display:block;margin-top:16px">Ler a partir de uma imagem</label>
                    <input id="qr-image-input" type="file" accept="image/*" capture="environment" style="width:100%;margin-top:8px;color:#cbd5e1">
                    <canvas id="qr-canvas" style="display:none"></canvas>
                    <p id="qr-reader-result" style="margin-top:14px;color:#d4af37;overflow-wrap:anywhere"></p>
                    <div id="qr-request-card" class="post" style="display:none;margin-top:14px;text-align:center">
                        <div style="color:#d6b65b;font-weight:800;letter-spacing:1px;margin-bottom:12px">PEDIDO DE ACESSO AERON</div>
                        <img id="qr-request-avatar" src="/static/avatars/default.png" alt="Avatar" style="width:82px;height:82px;border-radius:50%;object-fit:cover;border:2px solid #d6b65b">
                        <h3 id="qr-request-name" style="margin-top:10px">Utilizador</h3>
                        <p id="qr-request-username" style="color:#94a3b8;font-size:13px;margin:5px 0 12px"></p>
                        <p style="color:#cbd5e1;font-size:13px;line-height:1.5">Este código está a pedir autorização para iniciar sessão na tua conta AERON noutro dispositivo.</p>
                        <div style="display:flex;gap:8px;margin-top:14px">
                            <button id="qr-approve-button" class="publish-button" style="flex:1" onclick="autorizarPedidoQR()">Autorizar</button>
                            <button id="qr-reject-button" class="publish-button" style="flex:1;background:#7f1d1d;color:white" onclick="recusarPedidoQR()">Recusar</button>
                        </div>
                    </div>
                </div>
            </section>

            <!-- PERFIL DE OUTRO UTILIZADOR -->
            <section id="public-profile-section" class="panel">
                <div class="section-heading">
                    <h2 class="section-title">Perfil</h2>
                    <button class="publish-button" style="background:#334155;color:white;margin-top:10px" onclick="mostrarFeed()">Voltar ao feed</button>
                </div>
                <div id="public-profile-card" class="post"></div>
                <div id="public-profile-posts"></div>
            </section>

            <!-- PRIVACIDADE -->

            <section id="blocked-section" class="panel" style="display:none">
                <div class="section-heading">
                    <h2 class="section-title">🚫 Utilizadores bloqueados</h2>
                    <p class="section-subtitle">Gere as pessoas que bloqueaste na AERON.</p>
                </div>
                <div id="blocked-list"><div class="empty">A carregar utilizadores bloqueados...</div></div>
            </section>

            <section id="privacy-section" class="panel">

                <div class="section-heading">

                    <h2 class="section-title">
                        Privacidade e Segurança
                    </h2>

                    <p class="section-subtitle">
                        Consulta os dados associados à tua conta.
                    </p>

                </div>

                <div class="post">

                    <div class="profile-field-label">
                        Email principal
                    </div>

                    <div class="detail-value" id="privacy-email">A carregar...</div>
                    <button class="publish-button" type="button" style="margin-top:10px" onclick="avisarAlteracaoEmail('principal')">Alterar email principal</button>

                    <hr style="border:0;border-top:1px solid #263247;margin:18px 0">

                    <div class="profile-field-label">
                        Email de recuperação
                    </div>

                    <div class="detail-value" id="privacy-recovery">A carregar...</div>
                    <button class="publish-button" type="button" style="margin-top:10px" onclick="avisarAlteracaoEmail('recuperacao')">Alterar email de recuperação</button>

                    <hr style="border:0;border-top:1px solid #263247;margin:18px 0">

                    <div class="profile-field-label">
                        Privacidade da conta
                    </div>

                    <div class="detail-value" id="privacy-status">A carregar...</div>
                    <button id="privacy-toggle-button" class="publish-button" type="button" style="margin-top:12px;width:100%" onclick="alternarPrivacidadeConta()">Alterar privacidade</button>
                    <p style="color:#94a3b8;font-size:12px;line-height:1.5;margin-top:9px">Numa conta privada, os novos seguidores precisam da tua aprovação.</p>
                    <hr style="border:0;border-top:1px solid #263247;margin:18px 0">
                    <h3>Conta profissional</h3><p style="color:#94a3b8;font-size:12px">Apresenta a tua atividade, categoria e profissão no perfil. Podes gerir até 3 links externos.</p>
                    <button class="publish-button" type="button" onclick="alternarContaProfissional()">Gerir conta profissional</button>
                    <div id="professional-settings" style="display:none;margin-top:12px"><label>Categoria profissional<select id="professional-category" class="publish-input" style="width:100%"><option value="Criador de conteúdo">Criador de conteúdo</option><option value="Designer">Designer</option><option value="Mecânico">Mecânico</option><option value="Fotógrafo">Fotógrafo</option><option value="Preparador automóvel">Preparador automóvel</option><option value="Outro">Outro</option></select></label><label>Profissão<input id="professional-profession" class="publish-input" maxlength="120" placeholder="Ex.: Designer automóvel"></label><button class="publish-button" onclick="guardarContaProfissional()">Guardar dados profissionais</button></div>
                    <hr style="border:0;border-top:1px solid #263247;margin:18px 0"><h3>Links do perfil (máximo 3)</h3><div id="profile-links-editor"></div><button class="publish-button" onclick="guardarLinksPerfil()">Guardar links</button>
                    <hr style="border:0;border-top:1px solid #263247;margin:18px 0"><h3>Contas</h3><p style="color:#94a3b8;font-size:12px">Alterna entre contas voltando a autenticar-te. Se mudares a palavra-passe, terás de iniciar sessão novamente.</p><button class="publish-button" onclick="location.href='/desktop/switch-account'">Trocar de conta</button>

                </div>

                <div class="post">

                    <h3 style="margin-bottom:15px">
                        Segurança da conta
                    </h3>

                    <button class="publish-button"
                            style="width:100%;margin-bottom:12px"
                            onclick="alterarPassword()">
                        Alterar palavra-passe
                    </button>

                    <button class="publish-button"
                            style="width:100%;background:#991b1b;color:white"
                            onclick="eliminarConta()">
                        Eliminar conta
                    </button>

                </div>

            </section>


            <!-- SESSÕES -->

            <section id="sessions-section" class="panel">

                <div class="section-heading">

                    <h2 class="section-title">Sessões</h2>

                    <p class="section-subtitle">
                        Dispositivos com acesso à tua conta.
                    </p>

                </div>

                <div id="sessions-list">
                    <div class="empty">A carregar sessões...</div>
                </div>

            </section>


            <!-- CRÉDITOS -->

            <section id="credits-section" class="panel">

                <div class="section-heading">
                    <h2 class="section-title">Sobre a AERON</h2>
                </div>

                <div class="post" style="text-align:center">

                    <img src="/static/LOGO/AERON.png"
                         alt="AERON"
                         style="width:105px;height:105px;object-fit:contain"
                         onerror="this.style.display='none'">

                    <h1 style="color:#d4af37;letter-spacing:5px;margin:12px 0">
                        AERON
                    </h1>

                    <p style="color:#94a3b8;font-size:12px">
                        MASTERING PERFORMANCE
                    </p>

                    <hr style="border:0;border-top:1px solid #263247;margin:22px 0">

                    <div class="profile-field-label">Desenvolvido por</div>
                    <p>Rúben Cordeiro</p>

                    <br>

                    <div class="profile-field-label">Finalidade</div>
                    <p>Prova de Aptidão Profissional</p>

                    <br>

                    <div class="profile-field-label">Tecnologias utilizadas</div>

                    <p style="line-height:2;color:#cbd5e1">
                        Python<br>
                        Tkinter / CustomTkinter<br>
                        Flask<br>
                        SQLAlchemy<br>
                        SQLite<br>
                        HTML, CSS e JavaScript<br>
                        Render
                    </p>

                    <hr style="border:0;border-top:1px solid #263247;margin:22px 0">

                    <p style="color:#64748b;font-size:11px">
                        © 2026 AERON · Todos os direitos reservados.
                    </p>

                </div>

            </section>

        </main>


        <!-- NAVEGAÇÃO INFERIOR -->

        <nav class="bottom-nav">

            <button id="nav-feed" class="active" onclick="mostrarFeed()">
                <span>⌂</span>Feed
            </button>

            <button id="nav-profile" onclick="mostrarPerfil()">
                <span>◉</span>Perfil
            </button>

            <button id="nav-create" class="create-nav" onclick="mostrarCriar()">
                <span>+</span>Criar
            </button>

            <button id="nav-messages" onclick="abrirMensagens()">
                <span>✉</span>Mensagens
            </button>

            <button id="nav-notifications" onclick="mostrarNotificacoes()">
                <span>♧</span>Notificações
            </button>

            <button id="nav-auto" onclick="window.location.href='/auto'">
                <span>🚗</span>Auto
            </button>

        </nav>

        <script src="https://cdn.jsdelivr.net/npm/jsqr@1.4.0/dist/jsQR.js"></script>
        <script>

            let utilizador = null;
            let publicacoes = [];


            // =============================================
            // IMAGENS
            // =============================================

            function prepararAvatar(valor) {

                if (!valor || typeof valor !== "string") {
                    return "/static/avatars/default.png";
                }

                valor = valor.trim();

                if (!valor) {
                    return "/static/avatars/default.png";
                }

                if (
                    valor.startsWith("http://") ||
                    valor.startsWith("https://")
                ) {
                    return valor;
                }

                if (valor.startsWith("/")) {
                    return valor;
                }

                valor = valor.replace(/^static\\/avatars\\//, "");
                valor = valor.replace(/^static\\//, "");
                valor = valor.replace(/^avatars\\//, "");

                return "/avatar/" + encodeURIComponent(valor);
            }


            function aplicarAvatar(elemento, valor) {

                if (!elemento) return;

                const avatarDefault = "/static/avatars/default.png";

                elemento.onerror = function() {
                    this.onerror = null;
                    this.src = avatarDefault;
                };

                let url = prepararAvatar(valor);
                if (!url || url === "undefined" || url === "null") url = avatarDefault;
                if (url.startsWith("static/avatars/")) url = "/" + url;
                if (!url.startsWith("http://") && !url.startsWith("https://") && !url.startsWith("/")) {
                    url = "/avatar/" + encodeURIComponent(url);
                }

                // Evita que o navegador mantenha o avatar antigo em cache.
                const separador = url.includes("?") ? "&" : "?";

                url += separador + "v=" + Date.now();

                elemento.src = url;
            }


            function aplicarBanner(valor) {

                const elemento = document.getElementById("profile-cover");

                if (!elemento) return;

                if (!valor || typeof valor !== "string") {
                    elemento.style.backgroundImage = "";
                    return;
                }

                valor = valor.trim();

                if (!valor) {
                    elemento.style.backgroundImage = "";
                    return;
                }

                let url = valor;

                if (
                    !url.startsWith("http://") &&
                    !url.startsWith("https://") &&
                    !url.startsWith("/")
                ) {
                    url = "/banner/" + encodeURIComponent(url);
                }

                elemento.style.backgroundImage =
                    'url("' + url.replace(/"/g, "") + '")';
            }


            // =============================================
            // MENU E NAVEGAÇÃO
            // =============================================

            function toggleMenu() {
                const menu = document.getElementById("menu");
                const abrir = menu.style.display !== "block";
                menu.style.display = abrir ? "block" : "none";
                // O atalho administrativo não deve tapar as últimas opções do menu.
                const admin = document.getElementById("aeron-admin-shortcut");
                if (admin) admin.style.display = abrir ? "none" : "block";
                if (abrir) menu.scrollTop = 0;
            }


            function abrirLink(url) {
                document.getElementById("menu").style.display = "none";
                const admin = document.getElementById("aeron-admin-shortcut");
                if (admin) admin.style.display = "block";
                window.location.href = url;
            }


            function esconderPaineis() {

                if (typeof pararLeitorQR === "function") pararLeitorQR();
                if (typeof chatRefreshHandle !== "undefined" && chatRefreshHandle) {
                    clearInterval(chatRefreshHandle);
                    chatRefreshHandle = null;
                }

                [
                    "feed-section",
                    "create-section",
                    "profile-section",
                    "notifications-section",
                    "messages-section",
                    "friends-section",
                    "blocked-section",
                    "aeron-ai-section",
                    "qr-reader-section",
                    "public-profile-section",
                    "privacy-section",
                    "sessions-section",
                    "credits-section"
                ].forEach(id => {

                    const painel = document.getElementById(id); if (painel) painel.style.display = "none";

                });

                document.getElementById("menu").style.display = "none";
            }


            function atualizarNavegacao(ativo) {

                document.querySelectorAll(".bottom-nav button")
                    .forEach(button => {
                        button.classList.remove("active");
                    });

                const button = document.getElementById("nav-" + ativo);

                if (button) {
                    button.classList.add("active");
                }
            }


            function mostrarFeed() {

                esconderPaineis();

                document.getElementById("feed-section").style.display = "block";

                atualizarNavegacao("feed");

                window.scrollTo({top: 0, behavior: "smooth"});
            }


            function mostrarCriar() {

                esconderPaineis();

                document.getElementById("create-section").style.display = "block";

                atualizarNavegacao("create");

                window.scrollTo({top: 0, behavior: "smooth"});
            }


            async function mostrarPerfil() {

                esconderPaineis();

                document.getElementById("profile-section").style.display = "block";

                atualizarNavegacao("profile");

                window.scrollTo({top: 0, behavior: "smooth"});

                await carregarMinhasPublicacoes();
            }


            // =============================================
            // PERFIL
            // =============================================

            async function carregarPerfil() {

                try {

                    const response = await fetch("/mobile/me", {
                        credentials: "same-origin",
                        cache: "no-store"
                    });

                    if (!response.ok) {
                        window.location.replace("/mobile");
                        return false;
                    }

                    utilizador = await response.json();

                    if (utilizador.status !== "ok") {
                        window.location.replace("/mobile");
                        return false;
                    }

                    const nome = utilizador.nome ||
                                 utilizador.username ||
                                 "Utilizador";

                    const username = utilizador.username || "";

                    const moedas = Number(utilizador.moedas) || 0;

                    document.getElementById("welcome-name").textContent = nome;

                    document.getElementById("welcome-user").textContent =
                        "@" + username;

                    document.getElementById("welcome-coins").textContent =
                        "🪙 " + moedas + " moedas";

                    aplicarAvatar(
                        document.getElementById("welcome-avatar"),
                        utilizador.avatar
                    );

                    document.getElementById("profile-name").textContent = nome;

                    document.getElementById("profile-username").childNodes[0].textContent = "@" + username + " ";
                    const verifiedBadge = document.getElementById("profile-verified-badge");
                    if (verifiedBadge) verifiedBadge.style.display = utilizador.verified ? "inline" : "none";

                    document.getElementById("profile-id").textContent =
                        utilizador.id;
                    const roleEl = document.getElementById("profile-public-role");
                    if (roleEl) roleEl.textContent = utilizador.public_role || ({admin:"Administrador", moderator:"Moderador", user:"Utilizador"}[utilizador.role] || "Utilizador");
                    const professionEl = document.getElementById("profile-profession-label");
                    if (professionEl) professionEl.textContent = utilizador.professional_account ? (utilizador.professional_category || "Conta profissional") : "";

                    document.getElementById("profile-first-name").textContent =
                        nome;

                    document.getElementById("profile-identifier").textContent =
                        username;

                    document.getElementById("profile-coins").textContent =
                        "🪙 " + moedas;

                    document.getElementById("profile-bio").textContent =
                        utilizador.bio || "Ainda não existe uma biografia.";

                    aplicarAvatar(
                        document.getElementById("profile-avatar"),
                        utilizador.avatar
                    );

                    aplicarBanner(utilizador.banner);
                    await Promise.all([
                        carregarGaragemPerfil(),
                        carregarListaDesejosPerfil(),
                        carregarSobreMim()
                    ]);

                    return true;

                } catch (error) {

                    console.error("Erro ao carregar perfil:", error);
                    const nomeEl = document.getElementById("welcome-name");
                    const userEl = document.getElementById("welcome-user");
                    if (nomeEl) nomeEl.textContent = "Não foi possível carregar o utilizador";
                    if (userEl) userEl.textContent = "Atualiza a página ou inicia sessão novamente.";

                    window.location.replace(window.location.pathname.startsWith("/desktop") ? "/desktop" : "/mobile");

                    return false;
                }
            }


            // =============================================
            // PUBLICAÇÕES DO UTILIZADOR
            // =============================================

            function autorIdPost(post) {

                return (
                    post.autor_id ??
                    post.autor?.id ??
                    post.user_id ??
                    null
                );
            }


            function contarMinhasPublicacoes() {
                if (!utilizador || !utilizador.id || !Array.isArray(publicacoes)) return 0;
                return publicacoes.filter(post =>
                    String(autorIdPost(post)) === String(utilizador.id)
                ).length;
            }


            // =============================================
            // CARTÃO DE PUBLICAÇÃO
            // =============================================

            function renderizarTextoFormatado(elemento, textoOriginal, formatacaoOriginal) {
                const texto = String(textoOriginal || "");
                let formatos = formatacaoOriginal || [];
                if (typeof formatos === "string") {
                    try { formatos = JSON.parse(formatos || "[]"); } catch (_) { formatos = []; }
                }
                if (!Array.isArray(formatos)) formatos = [];

                const validos = formatos.filter(f =>
                    f && ["bold", "italic", "underline"].includes(f.tag) &&
                    Number.isInteger(f.inicio) && Number.isInteger(f.fim) &&
                    f.inicio >= 0 && f.fim > f.inicio && f.fim <= texto.length
                );
                const limites = new Set([0, texto.length]);
                validos.forEach(f => { limites.add(f.inicio); limites.add(f.fim); });
                const pontos = Array.from(limites).sort((a,b) => a-b);
                elemento.textContent = "";

                for (let i = 0; i < pontos.length - 1; i++) {
                    const inicio = pontos[i], fim = pontos[i+1];
                    if (fim <= inicio) continue;
                    const trecho = document.createTextNode(texto.slice(inicio, fim));
                    const ativos = validos.filter(f => f.inicio <= inicio && f.fim >= fim);
                    let no = trecho;
                    if (ativos.some(f => f.tag === "underline")) {
                        const u = document.createElement("u"); u.appendChild(no); no = u;
                    }
                    if (ativos.some(f => f.tag === "italic")) {
                        const em = document.createElement("em"); em.appendChild(no); no = em;
                    }
                    if (ativos.some(f => f.tag === "bold")) {
                        const strong = document.createElement("strong"); strong.appendChild(no); no = strong;
                    }
                    elemento.appendChild(no);
                }
            }

            function criarCartaoPost(post, permitirApagar) {

                const card = document.createElement("article");

                card.className = "post";
                card.dataset.postId = String(post.id || "");
                const perfilAutorId = autorIdPost(post);
                if (perfilAutorId) {
                    card.style.cursor = "pointer";
                    card.addEventListener("click", function(event) {
                        if (event.target.closest("button, a, input, textarea, select, label")) return;
                        window.location.href = "/desktop/profile/" + encodeURIComponent(perfilAutorId);
                    });
                    card.title = "Abrir perfil do autor";
                }

                const autor = post.autor || {};

                const header = document.createElement("div");

                header.className = "post-header";

                const foto = document.createElement("img");

                foto.className = "post-avatar";
                foto.alt = "Avatar";

                aplicarAvatar(foto, autor.avatar);
                if (perfilAutorId) {
                    foto.style.cursor = "pointer";
                    foto.addEventListener("click", function(event) { event.stopPropagation(); window.location.href = "/desktop/profile/" + encodeURIComponent(perfilAutorId); });
                }

                const info = document.createElement("div");

                info.className = "post-author-info";

                const nome = document.createElement("div");

                nome.className = "post-author";

                nome.textContent =
                    autor.nome ||
                    autor.username ||
                    "Utilizador";
                if (perfilAutorId) {
                    nome.style.cursor = "pointer";
                    nome.style.textDecoration = "underline";
                    nome.addEventListener("click", function(event) { event.stopPropagation(); window.location.href = "/desktop/profile/" + encodeURIComponent(perfilAutorId); });
                }

                const data = document.createElement("div");

                data.className = "post-date";
                data.textContent = post.data || "";

                info.appendChild(nome);
                info.appendChild(data);

                header.appendChild(foto);
                header.appendChild(info);

                card.appendChild(header);

                const texto = document.createElement("div");

                texto.className = "post-text";
                renderizarTextoFormatado(texto, post.texto || "", post.formatacao || []);

                card.appendChild(texto);

                const imagens = Array.isArray(post.imagens)
                    ? post.imagens
                    : (post.imagem ? [post.imagem] : []);

                imagens.forEach(url => {

                    if (typeof url !== "string") return;

                    const imagem = document.createElement("img");

                    imagem.className = "post-image";
                    imagem.src = url;
                    imagem.alt = "Imagem da publicação";
                    imagem.loading = "lazy";

                    imagem.onerror = function() {
                        this.style.display = "none";
                    };

                    card.appendChild(imagem);
                });

                const stats = document.createElement("div");

                stats.className = "post-stats";

                const like = document.createElement("button");

                like.className = "like-button";

                like.textContent =
                    "♡ " + (Number(post.likes) || 0) + " gostos";

                like.addEventListener("click", async function() {

                    like.disabled = true;
                    const escolha = prompt("Escolhe uma reação: 👍 ❤️ 😂 😮 😢 🙏 🔥 👏 😍 🎉\\nDeixa vazio para remover a tua reação.", "👍");
                    if (escolha === null) { like.disabled = false; return; }
                    const emoji = escolha.trim();
                    const permitidas = ["👍","❤️","😂","😮","😢","🙏","🔥","👏","😍","🎉"];
                    if (emoji && !permitidas.includes(emoji)) { alert("Reação não permitida."); like.disabled = false; return; }

                    try {

                        const response = await fetch(
                            "/posts/" + encodeURIComponent(post.id) + "/like",
                            {
                                method: "POST",
                                credentials: "same-origin",
                                headers: {
                                    "Content-Type": "application/json"
                                },
                                body: JSON.stringify({
                                    user_id: utilizador && utilizador.id ? utilizador.id : null,
                                    emoji: emoji || undefined,
                                    remove: !emoji
                                })
                            }
                        );

                        const result = await response.json();

                        if (response.ok) {

                            like.textContent =
                                (result.reactions || []).map(x => x.emoji + " " + x.count).join("  ") +
                                (result.liked ? " · A tua reação " + (result.my_reaction || "") : " · Reagir") +
                                " · " + (Number(result.likes) || 0);

                        } else {

                            alert(
                                result.msg ||
                                result.error ||
                                "Não foi possível atualizar o gosto."
                            );
                        }

                    } catch (error) {

                        alert("Erro de ligação ao servidor.");

                    }

                    like.disabled = false;
                });

                const comentarios = document.createElement("span");

                comentarios.textContent =
                    "💬 " + (Number(post.comentarios) || 0) + " comentários";

                stats.appendChild(like);

                const verGostos = document.createElement("button");
                verGostos.className = "like-button";
                verGostos.textContent = "Ver quem gostou";
                verGostos.onclick = async () => {
                    try {
                        const r = await fetch("/mobile/posts/" + encodeURIComponent(post.id) + "/likes", {credentials:"same-origin"});
                        const d = await r.json();
                        if (!r.ok) { alert(d.msg || "Não foi possível carregar os gostos."); return; }
                        const pessoas = (d.users || []).map(x => (x.nome || x.username) + " (@" + x.username + ")");
                        alert(pessoas.length ? "Gostaram desta publicação:\\n\\n" + pessoas.join("\\n") : "Ainda ninguém gostou desta publicação.");
                    } catch (e) { alert("Erro de ligação."); }
                };
                stats.appendChild(verGostos);
                stats.appendChild(comentarios);

                if (
                    permitirApagar &&
                    utilizador && utilizador.id && String(autorIdPost(post)) === String(utilizador.id)
                ) {

                    const apagar = document.createElement("button");

                    apagar.className = "delete-post";
                    apagar.textContent = "🗑 Apagar";

                    apagar.onclick = () => apagarPublicacao(post.id);

                    stats.appendChild(apagar);
                }

                card.appendChild(stats);

                return card;
            }


            // =============================================
            // CARREGAR FEED
            // =============================================

            async function carregarFeed() {

                const feed = document.getElementById("feed");
                if (!feed) return;

                try {
                    if (!(await garantirUtilizadorAtual()) || !utilizador || !utilizador.id) {
                        throw new Error("A sessão expirou. Inicia sessão novamente.");
                    }

                    feed.innerHTML = '<div class="empty">A carregar publicações...</div>';
                    const controller = new AbortController();
                    const timeout = setTimeout(() => controller.abort(), 20000);
                    let response;
                    try {
                        response = await fetch("/posts", {
                            credentials: "same-origin",
                            cache: "no-store",
                            headers: { "Accept": "application/json" },
                            signal: controller.signal
                        });
                    } finally {
                        clearTimeout(timeout);
                    }

                    if (!response.ok) {
                        const detalhe = await response.text().catch(() => "");
                        console.error("AERON feed: HTTP", response.status, detalhe);
                        feed.textContent = "Não foi possível carregar o feed (HTTP " + response.status + ").";
                        return;
                    }

                    const posts = await response.json();
                    if (!Array.isArray(posts)) {
                        console.error("AERON feed: resposta inesperada", posts);
                        throw new Error("O servidor não devolveu uma lista de publicações.");
                    }
                    publicacoes = posts;

                    feed.innerHTML = "";

                    if (!publicacoes.length) {

                        feed.innerHTML =
                            '<div class="empty">Ainda não existem publicações.</div>';

                        document.getElementById("profile-post-count").textContent = "0";

                        return;
                    }

                    publicacoes.forEach(post => {

                        feed.appendChild(
                            criarCartaoPost(post, true)
                        );

                    });

                    document.getElementById("profile-post-count").textContent =
                        contarMinhasPublicacoes();

                } catch (error) {
                    console.error("AERON feed: erro ao carregar publicações", error);
                    feed.textContent = error && error.name === "AbortError"
                        ? "O servidor demorou demasiado tempo a responder ao feed. Atualiza a página e tenta novamente."
                        : (error && error.message
                            ? "Não foi possível carregar as publicações: " + error.message
                            : "Erro ao carregar publicações. Atualiza a página e tenta novamente.");
                }
            }


            // =============================================
            // AS MINHAS PUBLICAÇÕES
            // =============================================

            async function carregarMinhasPublicacoes() {
                const container = document.getElementById("my-posts");
                if (!container) return;
                container.innerHTML = '<div class="empty">A carregar publicações...</div>';

                try {
                    if (!(await garantirUtilizadorAtual()) || !utilizador || !utilizador.id) {
                        throw new Error("A sessão expirou. Inicia sessão novamente.");
                    }

                    // Consultar diretamente as publicações do dono do perfil.
                    // Assim, o perfil não fica dependente do carregamento do feed geral.
                    const response = await fetch(
                        "/users/" + encodeURIComponent(utilizador.id) + "/posts?viewer_id=" + encodeURIComponent(utilizador.id),
                        {credentials:"same-origin", cache:"no-store", headers:{"Accept":"application/json"}}
                    );
                    const data = await response.json();
                    if (!response.ok) throw new Error(data.error || "Não foi possível carregar as tuas publicações (HTTP " + response.status + ").");
                    if (!Array.isArray(data)) throw new Error("O servidor devolveu uma resposta inválida às publicações.");

                    const minhas = data;
                    document.getElementById("profile-post-count").textContent = String(minhas.length);
                    container.innerHTML = "";
                    if (!minhas.length) {
                        container.innerHTML = '<div class="empty">Ainda não tens publicações.</div>';
                        return;
                    }
                    minhas.forEach(post => container.appendChild(criarCartaoPost(post, true)));
                } catch (error) {
                    console.error("AERON: erro ao carregar publicações do perfil", error);
                    container.innerHTML = '<div class="empty">' + String(error.message || "Não foi possível carregar as publicações.").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;", "'":"&#39;"}[c])) + '</div>';
                }
            }


            // =============================================
            // CRIAR PUBLICAÇÃO
            // =============================================

            const postText = document.getElementById("post-text");
            const postImage = document.getElementById("post-image");
            const postFiles = document.getElementById("post-files");
            let formatacaoPost = [];

            function atualizarPrevisualizacaoFormatacao() {
                const preview = document.getElementById("post-format-preview");
                if (!preview) return;
                const temTexto = Boolean((postText.value || "").length);
                preview.style.display = temTexto ? "block" : "none";
                if (temTexto) renderizarTextoFormatado(preview, postText.value, formatacaoPost);
            }

            function aplicarFormatacaoPost(tag) {
                let inicio = postText.selectionStart;
                let fim = postText.selectionEnd;
                const textoAtual = postText.value || "";

                // Sem seleção manual: escolhe automaticamente a palavra sob o cursor.
                if (inicio === fim && textoAtual.length) {
                    let cursor = Math.min(inicio, textoAtual.length);
                    if (cursor === textoAtual.length && cursor > 0) cursor--;
                    while (cursor < textoAtual.length && /\\s/.test(textoAtual[cursor])) cursor++;
                    if (cursor >= textoAtual.length) {
                        cursor = Math.max(0, textoAtual.length - 1);
                        while (cursor > 0 && /\\s/.test(textoAtual[cursor])) cursor--;
                    }
                    inicio = cursor;
                    fim = cursor;
                    while (inicio > 0 && !/\\s/.test(textoAtual[inicio - 1])) inicio--;
                    while (fim < textoAtual.length && !/\\s/.test(textoAtual[fim])) fim++;
                }

                // Se ainda não houver texto, deixa o cursor pronto para escrever;
                // o utilizador pode clicar novamente depois de escrever a palavra.
                if (inicio === fim) {
                    document.getElementById("publish-message").style.color = "#d6b65b";
                    document.getElementById("publish-message").textContent =
                        "Escreve a palavra e clica novamente no botão de formatação.";
                    postText.focus();
                    return;
                }

                formatacaoPost = formatacaoPost.filter(item =>
                    !(item.tag === tag && item.inicio === inicio && item.fim === fim)
                );
                formatacaoPost.push({tag: tag, inicio: inicio, fim: fim});
                const nomes = {bold:"negrito", italic:"itálico", underline:"sublinhado"};
                document.getElementById("publish-message").style.color = "#d6b65b";
                document.getElementById("publish-message").textContent =
                    "Formatação aplicada à palavra/texto: " + nomes[tag] + ".";
                postText.focus();
                postText.setSelectionRange(fim, fim);
                atualizarPrevisualizacaoFormatacao();
            }

            postText.addEventListener("input", function() {
                document.getElementById("char-count").textContent = this.value.length;
                atualizarPrevisualizacaoFormatacao();
            });


            postImage.addEventListener("change", function() {
                const files = Array.from(this.files || []);
                const permitidos = ["image/png", "image/jpeg", "image/webp"];
                if (files.length > 10) { alert("Podes anexar no máximo 10 imagens."); this.value = ""; return; }
                for (const file of files) {
                    if (!permitidos.includes(file.type)) { alert("Formato de imagem não permitido."); this.value = ""; return; }
                    if (file.size > 10 * 1024 * 1024) { alert("Cada imagem pode ter no máximo 10 MB."); this.value = ""; return; }
                }
                const preview = document.getElementById("preview-image");
                if (files.length) {
                    preview.src = URL.createObjectURL(files[0]);
                    document.getElementById("image-preview").style.display = "block";
                } else removerImagem();
                atualizarListaAnexos();
            });

            postFiles.addEventListener("change", function() {
                const files = Array.from(this.files || []);
                if (files.length > 10) { alert("Podes anexar no máximo 10 documentos/ficheiros."); this.value = ""; }
                atualizarListaAnexos();
            });

            function atualizarListaAnexos() {
                const items = [
                    ...Array.from(postImage.files || []).map(f => "🖼 " + f.name),
                    ...Array.from(postFiles.files || []).map(f => "📎 " + f.name)
                ];
                document.getElementById("post-attachments-list").textContent = items.join(" · ");
            }


            function removerImagem() {

                postImage.value = "";
                if (postFiles) postFiles.value = "";
                document.getElementById("image-preview").style.display = "none";
                document.getElementById("preview-image").src = "";
                const anexos = document.getElementById("post-attachments-list");
                if (anexos) anexos.textContent = "";
            }


            async function publicarPost() {

                if (!(await garantirUtilizadorAtual())) {
                    const aviso = document.getElementById("publish-message");
                    aviso.style.color = "#f87171";
                    aviso.textContent = "Não foi possível identificar a tua conta. Atualiza a página e inicia sessão novamente.";
                    return;
                }

                const texto = postText.value.trim();


                const mensagem = document.getElementById("publish-message");

                const button = document.getElementById("publish-button");

                if (!texto) {

                    mensagem.style.color = "#f87171";
                    mensagem.textContent =
                        "Escreve alguma coisa antes de publicar.";

                    return;
                }

                if (texto.length > 500) {

                    mensagem.style.color = "#f87171";
                    mensagem.textContent =
                        "A publicação ultrapassa os 500 caracteres.";

                    return;
                }

                button.disabled = true;
                button.textContent = "A PUBLICAR...";
                mensagem.textContent = "";

                try {

                    const form = new FormData();

                    form.append("autor_id", utilizador.id);
                    form.append("texto", texto);
                    form.append("formatacao", JSON.stringify(formatacaoPost));
                    form.append("hashtags", "[]");
                    form.append("links", "[]");
                    form.append("mencoes", "[]");

                    Array.from(postImage.files || []).forEach(file => form.append("imagem", file));
                    Array.from(postFiles.files || []).forEach(file => form.append("ficheiros", file));

                    const response = await fetch("/posts", {
                        method: "POST",
                        credentials: "same-origin",
                        body: form
                    });

                    const respostaTexto = await response.text();
                    let result = {};
                    try { result = respostaTexto ? JSON.parse(respostaTexto) : {}; }
                    catch (_) { result = {error: respostaTexto || "O servidor devolveu uma resposta inválida."}; }

                    if (!response.ok || result.status !== "ok") {

                        mensagem.style.color = "#f87171";

                        mensagem.textContent =
                            result.error || result.msg ||
                            ("Não foi possível publicar (HTTP " + response.status + ").");

                        return;
                    }

                    postText.value = "";
                    formatacaoPost = [];
                    document.getElementById("char-count").textContent = "0";
                    atualizarPrevisualizacaoFormatacao();
                    removerImagem();

                    mensagem.style.color = "#4ade80";

                    mensagem.textContent =
                        result.recompensa_atribuida
                        ? "Publicação criada! Recebeste 500 moedas."
                        : "Publicação criada com sucesso!";

                    await carregarPerfil();
                    await carregarFeed();

                    setTimeout(() => {
                        mostrarFeed();
                    }, 900);

                } catch (error) {

                    console.error("AERON: erro ao publicar", error);

                    mensagem.style.color = "#f87171";
                    mensagem.textContent = "Não foi possível enviar a publicação: " + (error && error.message ? error.message : "verifica a ligação ao servidor.");

                } finally {

                    button.disabled = false;
                    button.textContent = "PUBLICAR";
                }
            }


            // =============================================
            // APAGAR PUBLICAÇÃO
            // =============================================

            async function apagarPublicacao(postId) {

                if (!confirm(
                    "Tens a certeza que queres apagar esta publicação?"
                )) {
                    return;
                }

                try {

                    const response = await fetch(
                        "/mobile/posts/" +
                        encodeURIComponent(postId) +
                        "/delete",
                        {
                            method: "POST",
                            credentials: "same-origin"
                        }
                    );

                    const result = await response.json();

                    if (!response.ok || result.status !== "ok") {

                        alert(
                            result.msg ||
                            result.error ||
                            "Não foi possível apagar a publicação."
                        );

                        return;
                    }

                    await carregarFeed();
                    await carregarMinhasPublicacoes();

                    alert("Publicação apagada com sucesso.");

                } catch (error) {

                    alert("Erro de ligação ao servidor.");
                }
            }


            // =============================================
            // NOTIFICAÇÕES
            // =============================================

            async function mostrarNotificacoes() {

                esconderPaineis();

                const section = document.getElementById(
                    "notifications-section"
                );

                const lista = document.getElementById(
                    "notifications-list"
                );

                section.style.display = "block";

                atualizarNavegacao("notifications");

                lista.textContent = "A carregar notificações...";

                window.scrollTo({top: 0, behavior: "smooth"});

                try {

                    const response = await fetch(
                        "/mobile/notifications",
                        {
                            credentials: "same-origin"
                        }
                    );

                    if (!response.ok) {

                        lista.textContent =
                            "Não foi possível carregar as notificações.";

                        return;
                    }

                    const data = await response.json();
                    atualizarContadoresAeron();

                    lista.innerHTML = "";

                    const notificacoes = Array.isArray(data)
                        ? data
                        : (data.notificacoes || []);

                    if (!notificacoes.length) {
                        lista.innerHTML =
                            '<div class="empty">Ainda não tens notificações.</div>';
                    }

                    notificacoes.forEach(n => {
                        const item = document.createElement("div");
                        item.className = "notification";
                        if (!n.lida) item.style.background = "#172033";

                        const icon = document.createElement("img");
                        icon.className = "notification-icon";
                        icon.alt = n.origin_username ? "@" + n.origin_username : "AERON";
                        aplicarAvatar(icon, n.origin_avatar);
                        icon.style.objectFit = "cover";
                        const tipo = String(n.tipo || "").toLowerCase();

                        const conteudo = document.createElement("div");
                        conteudo.className = "notification-content";
                        const titulo = document.createElement("strong");
                        titulo.textContent = n.mensagem || "Tens uma nova notificação.";
                        conteudo.appendChild(titulo);
                        if (n.origin_username) {
                            const username = document.createElement("small");
                            username.textContent = "@" + n.origin_username;
                            conteudo.appendChild(username);
                        }
                        const detalhes = document.createElement("small");
                        detalhes.textContent = n.data || "";
                        conteudo.appendChild(detalhes);
                        const acoesNotificacao=document.createElement("div"); acoesNotificacao.style.cssText="display:flex;gap:6px;flex-wrap:wrap;margin-top:7px";
                        const estadoBtn=document.createElement("button"); estadoBtn.className="like-button"; estadoBtn.textContent=n.lida?"Marcar como não lida":"Marcar como vista";
                        estadoBtn.onclick=async()=>{const url=n.lida?"/notifications/"+encodeURIComponent(n.id)+"/unread":"/notifications/"+encodeURIComponent(n.id)+"/read";const r=await fetch(url,{method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({user_id:utilizador.id})});if(!r.ok){const d=await r.json();alert(d.error||"Não foi possível atualizar.");return;}atualizarContadoresAeron();mostrarNotificacoes();};
                        const apagarBtn=document.createElement("button"); apagarBtn.className="like-button"; apagarBtn.textContent="Apagar"; apagarBtn.onclick=async()=>{if(!confirm("Apagar esta notificação?"))return;const r=await fetch("/notifications/"+encodeURIComponent(n.id)+"/delete",{method:"POST",credentials:"same-origin"});if(!r.ok){const d=await r.json();alert(d.error||"Não foi possível apagar.");return;}atualizarContadoresAeron();mostrarNotificacoes();};
                        acoesNotificacao.append(estadoBtn,apagarBtn); conteudo.appendChild(acoesNotificacao);

                        if (n.from) {
                            const perfilBtn = document.createElement("button");
                            perfilBtn.className = "like-button";
                            perfilBtn.style.display = "block";
                            perfilBtn.style.marginTop = "7px";
                            perfilBtn.textContent = "Ver perfil de @" + (n.origin_username || n.origin_name || "utilizador");
                            perfilBtn.onclick = () => abrirPerfilPublico(n.from);
                            conteudo.appendChild(perfilBtn);
                        }
                        if (n.post_id) {
                            const postBtn = document.createElement("button");
                            postBtn.className = "like-button";
                            postBtn.style.display = "block";
                            postBtn.style.marginTop = "5px";
                            postBtn.textContent = "Ver publicação";
                            postBtn.onclick = () => { mostrarFeed(); carregarFeed().then(() => { const el = document.querySelector('[data-post-id=\"' + CSS.escape(String(n.post_id)) + '\"]'); if (el) el.scrollIntoView({behavior:'smooth'}); }); };
                            conteudo.appendChild(postBtn);
                        }
                        item.appendChild(icon);
                        item.appendChild(conteudo);
                        lista.appendChild(item);
                    });

                    const readAll = document.createElement("button");
                    readAll.className = "publish-button";
                    readAll.style.marginTop = "12px";
                    readAll.textContent = "Marcar todas como lidas";
                    readAll.onclick = async () => {
                        await fetch("/mobile/notifications/read-all", {method:"POST", credentials:"same-origin"});
                        mostrarNotificacoes();
                    };
                    lista.appendChild(readAll);

                    carregarPedidosSeguir(lista);

                } catch (error) {

                    console.error(error);

                    lista.textContent = "Erro de ligação.";
                }
            }


            // =============================================
            // EDITAR PERFIL E AVATAR
            // =============================================

            function abrirEditorPerfil() {
                document.getElementById("profile-edit-box").style.display = "block";
                document.getElementById("avatar-edit-box").style.display = "none";
                document.getElementById("edit-profile-name").value = utilizador.nome || "";
                document.getElementById("edit-profile-bio").value = utilizador.bio || "";
            }

            function fecharEditorPerfil() {
                document.getElementById("profile-edit-box").style.display = "none";
            }

            async function guardarPerfilMobile() {
                const nome = document.getElementById("edit-profile-name").value.trim();
                const bio = document.getElementById("edit-profile-bio").value.trim();
                if (nome.length > 120 || bio.length > 175) {
                    alert("O nome deve ter até 120 caracteres e a biografia até 175.");
                    return;
                }
                try {
                    const r = await fetch("/mobile/profile/update", {
                        method:"POST", credentials:"same-origin",
                        headers:{"Content-Type":"application/json"},
                        body:JSON.stringify({nome, bio})
                    });
                    const d = await r.json();
                    if (!r.ok || d.status !== "ok") {
                        alert(d.msg || "Não foi possível atualizar o perfil.");
                        return;
                    }
                    utilizador.nome = d.nome;
                    utilizador.bio = d.bio;
                    fecharEditorPerfil();
                    await carregarPerfil();
                    alert("Perfil atualizado com sucesso.");
                } catch (e) { alert("Erro de ligação ao servidor."); }
            }

            function fecharEditorBanner() {
                const box = document.getElementById("banner-edit-box");
                if (box) box.style.display = "none";
            }

            async function abrirEditorBanner() {
                const box = document.getElementById("banner-edit-box");
                const area = document.getElementById("banner-options");
                if (!box || !area) return;
                box.style.display = "block";
                area.innerHTML = '<div class="empty">A carregar banners...</div>';
                try {
                    const r = await fetch("/mobile/banners/list", {credentials:"same-origin", cache:"no-store"});
                    const d = await r.json();
                    if (!r.ok || d.status !== "ok") throw new Error(d.msg || "Não foi possível carregar os banners.");
                    area.innerHTML = "";
                    (d.banners || []).forEach(b => {
                        const card = document.createElement("div");
                        card.style.cssText = "background:#080d18;border:1px solid #334155;border-radius:10px;padding:8px;overflow:hidden";
                        const preview = document.createElement("div");
                        preview.style.cssText = "height:125px;border-radius:9px;background:#03060c center/contain no-repeat;margin-bottom:10px;border:1px solid #263449";
                        preview.style.backgroundImage = 'url("' + b.url + '")';
                        card.appendChild(preview);
                        const label = document.createElement("div");
                        label.style.cssText = "font-size:11px;color:#cbd5e1;margin-bottom:7px";
                        const precoBanner = b.owned ? 0 : (Number(b.price) || (d.banners.some(x=>x.owned) ? 500 : 250));
                        label.textContent = b.selected ? "Em utilização" : (b.owned ? "Já comprado" : (b.available ? precoBanner + " moedas" : "Indisponível"));
                        card.appendChild(label);
                        const btn = document.createElement("button");
                        btn.type = "button";
                        btn.className = "publish-button";
                        btn.style.cssText = "width:100%;padding:8px;font-size:11px";
                        btn.disabled = !b.available || b.selected;
                        btn.textContent = b.selected ? "Em utilização" : (b.owned ? "Equipar" : "Comprar por " + precoBanner + " moedas");
                        btn.onclick = () => selecionarBannerMobile(b.id, btn);
                        card.appendChild(btn);
                        area.appendChild(card);
                    });
                    if (!(d.banners || []).length) area.textContent = "Não existem banners disponíveis.";
                } catch (e) {
                    area.textContent = e.message || "Erro ao carregar banners.";
                }
            }

            async function selecionarBannerMobile(bannerId, botao) {
                if (botao) botao.disabled = true;
                try {
                    const r = await fetch("/mobile/banner/select", {
                        method:"POST", credentials:"same-origin",
                        headers:{"Content-Type":"application/json"},
                        body:JSON.stringify({banner:bannerId})
                    });
                    const d = await r.json();
                    if (!r.ok || d.status !== "ok") {
                        alert(d.msg || "Não foi possível aplicar o banner.");
                        return;
                    }
                    if (utilizador) {
                        utilizador.banner = d.banner;
                        utilizador.moedas = d.coins;
                    }
                    aplicarBanner(d.banner);
                    const coins = document.getElementById("profile-coins");
                    if (coins) coins.textContent = "🪙 " + d.coins;
                    const welcomeCoins = document.getElementById("welcome-coins");
                    if (welcomeCoins) welcomeCoins.textContent = "🪙 " + d.coins + " moedas";
                    await abrirEditorBanner();
                    alert(d.msg || "Banner aplicado.");
                } catch (e) {
                    alert("Erro de ligação ao servidor.");
                } finally {
                    if (botao) botao.disabled = false;
                }
            }


            async function abrirEditorAvatar() {
                document.getElementById("avatar-edit-box").style.display = "block";
                document.getElementById("profile-edit-box").style.display = "none";
                const box = document.getElementById("avatar-options");
                box.innerHTML = '<div class="empty">A carregar avatares...</div>';
                try {
                    const r = await fetch("/mobile/avatars/list", {credentials:"same-origin"});
                    const d = await r.json();
                    if (!r.ok) throw new Error(d.msg || "Erro ao carregar avatares.");
                    box.innerHTML = "";
                    (d.avatars || []).forEach(a => {
                        const card = document.createElement("div");
                        card.style.cssText = "padding:9px;background:#080d18;border:1px solid #334155;border-radius:12px;text-align:center;min-width:0";
                        const img = document.createElement("img");
                        img.src = a.url;
                        img.alt = a.name || "Avatar AERON";
                        img.loading = "lazy";
                        img.style.cssText = "width:66px;height:66px;object-fit:cover;border-radius:50%;border:2px solid #d4af37";
                        card.appendChild(img);

                        const info = document.createElement("div");
                        info.style.cssText = "font-size:11px;color:#cbd5e1;margin:8px 0";
                        info.textContent = a.selected ? "Em utilização" : (a.owned ? "Já comprado" : (Number(a.price || d.price || 250) + " moedas"));
                        card.appendChild(info);

                        const btn = document.createElement("button");
                        btn.type = "button";
                        btn.className = "publish-button";
                        btn.style.cssText = "width:100%;padding:8px 4px;font-size:11px";
                        btn.disabled = !!a.selected;
                        btn.textContent = a.selected ? "Em utilização" : (a.owned ? "Equipar" : "Comprar por " + Number(a.price || d.price || 250) + " moedas");
                        btn.onclick = () => selecionarAvatar(a.id || a.name, btn);
                        card.appendChild(btn);
                        box.appendChild(card);
                    });
                    if (!box.children.length) box.innerHTML = '<div class="empty">Não existem avatares predefinidos.</div>';
                } catch (e) { box.textContent = e.message || "Erro de ligação."; }
            }

            function fecharEditorAvatar() {
                document.getElementById("avatar-edit-box").style.display = "none";
            }

            async function selecionarAvatar(nome, botao) {
                if (botao) botao.disabled = true;
                try {
                    const r = await fetch("/mobile/avatar/select", {
                        method:"POST", credentials:"same-origin",
                        headers:{"Content-Type":"application/json"},
                        body:JSON.stringify({avatar:nome})
                    });
                    const d = await r.json();
                    if (!r.ok || d.status !== "ok") {
                        alert(d.msg || "Não foi possível comprar/equipar o avatar.");
                        return;
                    }

                    utilizador.avatar = d.avatar;
                    utilizador.moedas = d.coins;

                    const coins = document.getElementById("profile-coins");
                    if (coins) coins.textContent = "🪙 " + d.coins;
                    const welcomeCoins = document.getElementById("welcome-coins");
                    if (welcomeCoins) welcomeCoins.textContent = "🪙 " + d.coins + " moedas";

                    await carregarPerfil();
                    await abrirEditorAvatar();
                    alert(d.msg || "Avatar atualizado.");
                } catch (e) {
                    alert("Erro de ligação ao servidor.");
                } finally {
                    if (botao) botao.disabled = false;
                }
            }

            async function carregarAvatarPersonalizado() {
                const input = document.getElementById("custom-avatar-file");
                if (!input.files || !input.files[0]) { alert("Seleciona uma imagem primeiro."); return; }
                const form = new FormData();
                form.append("avatar", input.files[0]);
                try {
                    const r = await fetch("/mobile/avatar/upload", {method:"POST", credentials:"same-origin", body:form});
                    const d = await r.json();
                    if (!r.ok || d.status !== "ok") { alert(d.msg || "Não foi possível carregar a imagem."); return; }
                    utilizador.avatar = d.avatar;
                    input.value = "";
                    fecharEditorAvatar();
                    await carregarPerfil();
                    alert("Avatar atualizado.");
                } catch (e) { alert("Erro de ligação ao servidor."); }
            }


            async function atualizarContadoresAeron() {
                if (!(await garantirUtilizadorAtual())) return;
                try {
                    const [m,n]=await Promise.all([
                        fetch("/messages/unread/"+encodeURIComponent(utilizador.id),{credentials:"same-origin",cache:"no-store"}),
                        fetch("/notifications/unread/"+encodeURIComponent(utilizador.id),{credentials:"same-origin",cache:"no-store"})
                    ]);
                    const md=await m.json(), nd=await n.json();
                    const mb=document.getElementById("nav-messages"), nb=document.getElementById("nav-notifications");
                    if(mb){let b=mb.querySelector(".aeron-count");if(!b){b=document.createElement("small");b.className="aeron-count";b.style.cssText="margin-left:5px;background:#b91c1c;color:white;border-radius:12px;padding:2px 6px;font-size:10px";mb.appendChild(b);}b.textContent=md.total||"";b.style.display=md.total?"inline-block":"none";}
                    if(nb){let b=nb.querySelector(".aeron-count");if(!b){b=document.createElement("small");b.className="aeron-count";b.style.cssText="margin-left:5px;background:#b91c1c;color:white;border-radius:12px;padding:2px 6px;font-size:10px";nb.appendChild(b);}b.textContent=nd.total||"";b.style.display=nd.total?"inline-block":"none";}
                } catch(e) { console.debug("Contadores AERON indisponíveis",e); }
            }
            setInterval(atualizarContadoresAeron,15000);
            document.addEventListener("DOMContentLoaded",atualizarContadoresAeron);

            // =============================================
            // MENSAGENS — ACEITES, PEDIDOS E BLOQUEADOS
            // =============================================

            let conversaAtual = null;
            let chatRefreshHandle = null;

            async function garantirUtilizadorAtual() {
                if (utilizador && utilizador.id) return true;
                try {
                    const r = await fetch("/mobile/me", {credentials:"same-origin", cache:"no-store", headers:{"Accept":"application/json"}});
                    const d = await r.json();
                    if (!r.ok || !d || d.status !== "ok" || !d.id) return false;
                    utilizador = d;
                    return true;
                } catch (e) {
                    console.error("AERON: não foi possível confirmar a sessão", e);
                    return false;
                }
            }

            async function abrirMensagens() {
                if (!(await garantirUtilizadorAtual())) {
                    alert("A sessão não está disponível. Atualiza a página e inicia sessão novamente.");
                    return;
                }
                esconderPaineis();
                document.getElementById("messages-section").style.display = "block";
                atualizarNavegacao("messages");
                await carregarMensagens("accepted");
                atualizarContadoresAeron();
                window.scrollTo({top:0, behavior:"smooth"});
            }

            async function carregarMensagens(tipo) {
                const lista = document.getElementById("messages-list");
                if (!(await garantirUtilizadorAtual())) {
                    lista.textContent = "Não foi possível identificar a tua conta. Atualiza a página.";
                    return;
                }
                document.getElementById("message-chat").style.display = "none";
                lista.innerHTML = '<div class="empty">A carregar...</div>';
                try {
                    const r = await fetch("/messages/inbox/" + encodeURIComponent(utilizador.id), {credentials:"same-origin", cache:"no-store"});
                    const d = await r.json();
                    if (!r.ok) throw new Error(d.error || "Não foi possível carregar mensagens.");
                    const conversas = Array.isArray(d) ? d : [];
                    const filtradas = conversas.filter(c => tipo === "accepted" ? (c.status === "accepted" || (c.status === "pending" && Number(c.requested_by_id) === Number(utilizador.id))) : c.status === "pending" && Number(c.requested_by_id) !== Number(utilizador.id));
                    lista.innerHTML = "";
                    filtradas.forEach(c => {
                        const pessoa = c.user || c;
                        const card = document.createElement("div");
                        card.className = "post";
                        if (pessoa.banner) {
                            const coverLink = document.createElement("a");
                            coverLink.href = "/desktop/profile/" + encodeURIComponent(pessoa.id);
                            coverLink.onclick = ev => ev.stopPropagation();
                            const cover = document.createElement("img");
                            cover.src = pessoa.banner;
                            cover.alt = "Banner de " + (pessoa.username || "utilizador");
                            cover.loading = "lazy";
                            cover.style.cssText = "display:block;width:100%;height:86px;object-fit:cover;border-radius:10px;margin-bottom:10px";
                            cover.onerror = function(){ this.style.display='none'; };
                            coverLink.appendChild(cover);
                            card.appendChild(coverLink);
                        }
                        const identity = document.createElement("div");
                        identity.style.cssText = "display:flex;align-items:center;gap:10px";
                        const avatarLink = document.createElement("a");
                        avatarLink.href = "/desktop/profile/" + encodeURIComponent(pessoa.id);
                        avatarLink.onclick = ev => ev.stopPropagation();
                        const avatar = document.createElement("img");
                        avatar.className = "post-avatar";
                        aplicarAvatar(avatar, pessoa.avatar);
                        avatarLink.appendChild(avatar);
                        const profileLink = document.createElement("a");
                        profileLink.href = "/desktop/profile/" + encodeURIComponent(pessoa.id);
                        profileLink.onclick = ev => ev.stopPropagation();
                        profileLink.style.cssText = "color:#e7c96d;text-decoration:none";
                        const title = document.createElement("strong");
                        title.textContent = (pessoa.nome || pessoa.username || "Utilizador") + " (@" + (pessoa.username || "") + ") · Ver perfil";
                        profileLink.appendChild(title);
                        identity.append(avatarLink, profileLink);
                        const preview = document.createElement("p");
                        preview.style.cssText = "color:#94a3b8;font-size:12px;margin-top:8px;overflow-wrap:anywhere";
                        preview.textContent = c.ultima_mensagem_texto || c.ultima_mensagem?.texto || "Sem mensagem";
                        const meta = document.createElement("div"); meta.style.cssText="display:flex;justify-content:space-between;align-items:center;gap:8px;margin-top:5px";
                        const when = document.createElement("small"); when.style.color="#64748b"; when.textContent=(c.ultima_mensagem_data||"").split(" ").slice(-1)[0]||"";
                        meta.appendChild(when);
                        if (Number(c.unread_count)>0) { const unread=document.createElement("span"); unread.textContent=String(c.unread_count); unread.style.cssText="background:#b91c1c;color:white;border-radius:20px;min-width:22px;text-align:center;padding:3px 7px;font-size:11px"; meta.appendChild(unread); }
                        card.appendChild(identity); card.appendChild(preview); card.appendChild(meta);
                        if (tipo === "requests") {
                            const aceitar = document.createElement("button");
                            aceitar.className = "publish-button"; aceitar.style.marginTop = "10px"; aceitar.textContent = "Aceitar pedido";
                            aceitar.onclick = async () => {
                                const ar = await fetch("/messages/accept/" + Math.min(utilizador.id,pessoa.id) + "/" + Math.max(utilizador.id,pessoa.id), {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({user_id:utilizador.id})});
                                const ad = await ar.json();
                                if (!ar.ok) { alert(ad.error || "Não foi possível aceitar."); return; }
                                carregarMensagens("accepted");
                            };
                            card.appendChild(aceitar);
                        } else {
                            card.onclick = () => abrirConversa(pessoa);
                            card.style.cursor = "pointer";
                        }
                        lista.appendChild(card);
                    });
                    if (!lista.children.length) lista.innerHTML = tipo === "requests" ? '<div class="empty">Não tens pedidos de mensagem pendentes.</div>' : '<div class="empty">Ainda não tens conversas aceites.</div>';
                } catch (e) { lista.textContent = e.message || "Erro de ligação."; }
            }

            function criarCartaoPessoa(p, textoBotao, callback) {
                const card = document.createElement("div"); card.className = "post";
                const row = document.createElement("div"); row.style.cssText = "display:flex;align-items:center;gap:12px";
                const img = document.createElement("img"); img.className = "post-avatar"; aplicarAvatar(img,p.avatar);
                const nome = document.createElement("strong"); nome.textContent = (p.nome || p.username || "Utilizador") + " (@" + (p.username || "") + ")";
                const btn = document.createElement("button"); btn.className = "publish-button"; btn.style.marginLeft = "auto"; btn.textContent = textoBotao; btn.onclick = callback;
                row.append(img,nome,btn); card.appendChild(row); return card;
            }

            async function abrirConversa(pessoa) {
                if (!pessoa || !pessoa.id || !(await garantirUtilizadorAtual())) {
                    alert("Não foi possível identificar esta conversa. Atualiza a lista e tenta novamente.");
                    return;
                }
                conversaAtual = pessoa;
                document.getElementById("message-chat").style.display = "block";
                document.getElementById("chat-title").textContent = pessoa.nome || pessoa.username || "Conversa";
                document.getElementById("chat-username").textContent = "@" + (pessoa.username || "");
                document.getElementById("chat-avatar").src = pessoa.avatar || "/static/avatars/default.png";
                document.getElementById("chat-profile-link").href = "/desktop/profile/" + encodeURIComponent(pessoa.id);
                await carregarHistoricoConversa();
                if (chatRefreshHandle) clearInterval(chatRefreshHandle);
                chatRefreshHandle = setInterval(() => { if (conversaAtual) carregarHistoricoConversa(); }, 5000);
                document.getElementById("message-chat").scrollIntoView({behavior:"smooth"});
            }

            function fecharConversa() {
                conversaAtual = null;
                if (chatRefreshHandle) clearInterval(chatRefreshHandle);
                chatRefreshHandle = null;
                document.getElementById("message-chat").style.display = "none";
            }

            async function carregarHistoricoConversa() {
                if (!conversaAtual || !conversaAtual.id || !(await garantirUtilizadorAtual())) return;
                const box = document.getElementById("chat-history");
                try {
                    const r = await fetch("/messages/" + encodeURIComponent(utilizador.id) + "/" + encodeURIComponent(conversaAtual.id), {credentials:"same-origin",cache:"no-store"});
                    const d = await r.json();
                    if (!r.ok) throw new Error(d.error || "Não foi possível carregar a conversa.");
                    box.innerHTML = "";
                    (Array.isArray(d) ? d : []).forEach(m => {
                        const minha = Number(m.from) === Number(utilizador.id);
                        const bubble = document.createElement("div");
                        bubble.style.cssText = "padding:10px 12px;border-radius:14px;margin:7px 0;max-width:min(88%,620px);overflow-wrap:anywhere;background:" + (minha ? "#263449;margin-left:auto" : "#172033;margin-right:auto") + ";";
                        if (m.tipo === "image" && m.media_url) {
                            const img = document.createElement("img"); img.src = "/messages/media/" + encodeURIComponent(m.id); img.alt = "Fotografia recebida"; img.loading = "lazy"; img.style.cssText = "display:block;max-width:100%;max-height:360px;border-radius:10px"; bubble.appendChild(img);
                        } else if (m.tipo === "audio" && m.media_url) {
                            const audio = document.createElement("audio"); audio.controls = true; audio.src = "/messages/media/" + encodeURIComponent(m.id); audio.style.maxWidth = "100%"; bubble.appendChild(audio);
                        } else if (m.view_once) {
                            const once = document.createElement("button"); once.className = "publish-button"; once.textContent = m.opened_at ? "👁️ Conteúdo já aberto" : "👁️ Abrir uma vez"; once.disabled = !!m.opened_at; once.onclick = () => abrirMediaUnica(m.id); bubble.appendChild(once);
                        }
                        const text = document.createElement("div"); text.textContent = m.texto || (m.tipo === "image" ? "Fotografia" : m.tipo === "audio" ? "Mensagem de áudio" : ""); bubble.appendChild(text);
                        const small = document.createElement("small"); small.style.cssText = "display:block;color:#94a3b8;margin-top:6px;font-size:10px"; small.textContent = (m.data || "") + (minha ? (m.lida ? " · Visto" + (m.read_at ? " às " + new Date(m.read_at).toLocaleTimeString([], {hour:'2-digit',minute:'2-digit'}) : "") : m.delivered_at ? " · Entregue" : " · Enviada") : ""); bubble.appendChild(small);
                        if (m.reactions && m.reactions.length) { const rr=document.createElement("div"); rr.style.cssText="display:flex;gap:5px;margin-top:5px"; m.reactions.forEach(x=>{const b=document.createElement("span");b.textContent=x.emoji+" "+x.count;b.style.cssText="background:#0b1220;border-radius:12px;padding:3px 7px;font-size:12px";rr.appendChild(b)});bubble.appendChild(rr); }
                        const actions=document.createElement("div"); actions.style.cssText="display:flex;gap:5px;flex-wrap:wrap;margin-top:7px";
                        const copy=document.createElement("button");copy.type="button";copy.textContent="Copiar";copy.onclick=()=>navigator.clipboard?.writeText(m.texto||"").catch(()=>{});actions.appendChild(copy);
                        const react=document.createElement("button");react.type="button";react.textContent="😊 Reagir";react.onclick=()=>reagirMensagemAeron(m.id);actions.appendChild(react);
                        const hide=document.createElement("button");hide.type="button";hide.textContent="Apagar para mim";hide.onclick=()=>apagarMensagemAeron(m.id,false);actions.appendChild(hide);
                        if(minha){const del=document.createElement("button");del.type="button";del.textContent="Apagar para todos";del.onclick=()=>apagarMensagemAeron(m.id,true);actions.appendChild(del);}
                        bubble.appendChild(actions); box.appendChild(bubble);
                    });
                    // O GET do histórico só é feito ao abrir a conversa; confirmar leitura também
                    // pelo endpoint legado para clientes que ainda não usam os novos campos.
                    await fetch("/messages/read/"+encodeURIComponent(utilizador.id)+"/"+encodeURIComponent(conversaAtual.id),{method:"POST",credentials:"same-origin"});
                    box.scrollTop = box.scrollHeight;
                } catch (e) { box.textContent = e.message || "Erro de ligação."; }
            }

            document.getElementById("chat-form").addEventListener("submit", async function(e) {
                e.preventDefault();
                if (!conversaAtual || !conversaAtual.id || !(await garantirUtilizadorAtual())) {
                    alert("Não foi possível identificar a conversa ou a tua sessão.");
                    return;
                }
                const input = document.getElementById("chat-input");
                const texto = input.value.trim(); if (!texto) return;
                try {
                    const r = await fetch("/messages/send", {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({from_user_id:utilizador.id,to_user_id:conversaAtual.id,texto})});
                    const d = await r.json();
                    if (!r.ok) { alert(d.error || "Não foi possível enviar a mensagem."); return; }
                    input.value = ""; await carregarHistoricoConversa();
                } catch (e) { alert("Erro de ligação ao servidor."); }
            });


            async function menuConversaAeron() {
                if (!conversaAtual) return;
                const escolha = prompt("Opções da conversa:\\n1 — Denunciar utilizador\\n2 — Bloquear utilizador\\n3 — Apagar conversa\\nEscreve 1, 2 ou 3:");
                if (escolha === "1") {
                    const motivo = prompt("Indica o motivo da denúncia (obrigatório):");
                    if (!motivo || motivo.trim().length < 5) { alert("O motivo é obrigatório (mínimo 5 caracteres)."); return; }
                    const r=await fetch("/messages/report/"+Math.min(utilizador.id,conversaAtual.id)+"/"+Math.max(utilizador.id,conversaAtual.id),{method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({user_id:utilizador.id,reason:motivo,context:"Denúncia iniciada a partir da conversa privada."})});
                    const d=await r.json(); alert(r.ok ? "Denúncia enviada para revisão administrativa." : (d.error||"Não foi possível denunciar."));
                } else if (escolha === "2") await bloquearConversaAtual();
                else if (escolha === "3") { if(confirm("Apagar esta conversa apenas para ti?")) { const r=await fetch("/messages/conversation/"+conversaAtual.id+"/delete-for-me",{method:"POST",credentials:"same-origin"}); const d=await r.json(); if(!r.ok) alert(d.error||"Não foi possível apagar."); else {fecharConversa();carregarMensagens("accepted");} } }
            }

            async function reagirMensagemAeron(id) {
                const emoji=prompt("Escolhe uma reação: 👍 ❤️ 😂 😮 😢 🙏 🔥 👏"); if(!emoji) return;
                const r=await fetch("/messages/"+encodeURIComponent(id)+"/reaction",{method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({user_id:utilizador.id,emoji:emoji.trim()})}); const d=await r.json(); if(!r.ok) alert(d.error||"Não foi possível reagir."); else carregarHistoricoConversa();
            }
            async function apagarMensagemAeron(id,todos) {
                if(!confirm(todos?"Apagar esta mensagem para todos?":"Apagar esta mensagem apenas para ti?")) return;
                const url="/messages/"+encodeURIComponent(id)+(todos?"/delete-for-everyone":"/delete-for-me");
                const r=await fetch(url,{method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({user_id:utilizador.id})}); const d=await r.json(); if(!r.ok) alert(d.error||"Não foi possível apagar."); else carregarHistoricoConversa();
            }
            async function enviarAnexoMensagem(input,tipo,viewOnce) {
                if(!input.files||!input.files[0]||!conversaAtual) return;
                const fd=new FormData(); fd.append("file",input.files[0]); fd.append("to_user_id",conversaAtual.id); fd.append("tipo",tipo); fd.append("view_once",viewOnce?"1":"0");
                try { const r=await fetch("/messages/upload",{method:"POST",credentials:"same-origin",body:fd}); const d=await r.json(); if(!r.ok) throw new Error(d.error||"Falha no envio."); input.value=""; await carregarHistoricoConversa(); } catch(e){alert(e.message||"Erro no envio do ficheiro.");}
            }
            async function gravarAudioAeron() {
                const botao=document.getElementById("chat-voice-record");
                if (window.aeronVoiceRecorder && window.aeronVoiceRecorder.state === "recording") {
                    window.aeronVoiceRecorder.stop();
                    if(botao)botao.textContent="🎙️ Gravar voz";
                    return;
                }
                if (!conversaAtual || !navigator.mediaDevices || !window.MediaRecorder) { alert("A gravação de áudio não é suportada neste navegador."); return; }
                try {
                    const stream = await navigator.mediaDevices.getUserMedia({audio:true});
                    const rec = new MediaRecorder(stream); const chunks=[];
                    window.aeronVoiceRecorder=rec;
                    rec.ondataavailable=e=>{if(e.data&&e.data.size)chunks.push(e.data)};
                    rec.onstop=async()=>{
                        stream.getTracks().forEach(t=>t.stop());
                        if(botao)botao.textContent="🎙️ Gravar voz";
                        const blob=new Blob(chunks,{type:rec.mimeType||"audio/webm"});
                        const file=new File([blob],"aeron-voice.webm",{type:blob.type});
                        const fd=new FormData();fd.append("file",file);fd.append("to_user_id",conversaAtual.id);fd.append("tipo","audio");fd.append("view_once","0");
                        try{const r=await fetch("/messages/upload",{method:"POST",credentials:"same-origin",body:fd});const d=await r.json();if(!r.ok)throw new Error(d.error||"Falha no envio.");await carregarHistoricoConversa()}catch(e){alert(e.message||"Erro no envio do áudio.")}
                        window.aeronVoiceRecorder=null;
                    };
                    rec.start();
                    if(botao)botao.textContent="⏹️ Parar e enviar";
                    setTimeout(()=>{if(rec.state==="recording")rec.stop()},60000);
                } catch(e) { alert("Não foi possível aceder ao microfone. Verifica as permissões do navegador e usa HTTPS."); }
            }

            async function abrirMediaUnica(id) {
                const janela=window.open("about:blank","_blank");
                try { const r=await fetch("/messages/"+encodeURIComponent(id)+"/open-once",{method:"POST",credentials:"same-origin"}); const d=await r.json(); if(!r.ok) throw new Error(d.error||"Conteúdo indisponível."); if(janela){janela.opener=null;janela.location.href=d.url;} else if(d.url){alert("O navegador bloqueou a nova janela. Permite pop-ups para abrir a fotografia de visualização única.");} await carregarHistoricoConversa(); } catch(e){if(janela)janela.close();alert(e.message||"Não foi possível abrir.");}
            }

            async function bloquearConversaAtual() {
                if (!conversaAtual || !confirm("Queres bloquear este utilizador?")) return;
                try {
                    const r = await fetch("/users/" + encodeURIComponent(conversaAtual.id) + "/block", {
                        method:"POST", credentials:"same-origin",
                        headers:{"Content-Type":"application/json"},
                        body:JSON.stringify({user_id:utilizador.id})
                    });
                    const d = await r.json();
                    if (!r.ok) { alert(d.error || "Não foi possível bloquear."); return; }
                    fecharConversa();
                    carregarMensagens("blocked");
                } catch (e) { alert("Erro de ligação."); }
            }


            // =============================================
            // ADICIONAR AMIGOS / PESQUISAR
            // =============================================

            function abrirAmigos() {
                esconderPaineis();
                document.getElementById("friends-section").style.display = "block";
                document.getElementById("menu").style.display = "none";
                atualizarNavegacao("");
                document.getElementById("friend-search-input").focus();
            }

            async function pesquisarAmigos() {
                const termo = document.getElementById("friend-search-input").value.trim();
                const box = document.getElementById("friends-results");
                if (!termo) { box.innerHTML = '<div class="empty">Escreve um ID ou username.</div>'; return; }
                box.innerHTML = '<div class="empty">A pesquisar...</div>';
                try {
                    // A pesquisa pode ser aberta antes de /mobile/me terminar.
                    // Confirma a sessão antes de tentar ler utilizador.id.
                    if (!(await garantirUtilizadorAtual()) || !utilizador || !utilizador.id) {
                        throw new Error("A tua sessão expirou. Atualiza a página e inicia sessão novamente.");
                    }
                    const r = await fetch("/users/search?q=" + encodeURIComponent(termo) + "&user_id=" + encodeURIComponent(utilizador.id), {credentials:"same-origin", cache:"no-store", headers:{"Accept":"application/json"}});
                    const d = await r.json();
                    if (!r.ok) throw new Error(d.error || "Pesquisa indisponível.");
                    box.innerHTML = "";
                    (d.users || []).forEach(p => {
                        const card = document.createElement("div"); card.className = "post";
                        const row = document.createElement("div"); row.style.cssText = "display:flex;align-items:center;gap:10px;flex-wrap:wrap";
                        const img = document.createElement("img"); img.className = "post-avatar"; aplicarAvatar(img,p.avatar);
                        const name = document.createElement("strong"); name.textContent = (p.nome || p.username || "Utilizador") + " (@" + p.username + ") · ID " + p.id;
                        const follow = document.createElement("button"); follow.className = "publish-button"; follow.style.marginLeft = "auto";
                        follow.textContent = p.pending_request || p.pedido_enviado ? "Pedido enviado" : (p.seguindo_este_user ? "A seguir" : (p.is_private ? "Pedir para seguir" : "Seguir"));
                        follow.disabled = !!(p.pending_request || p.pedido_enviado || p.seguindo_este_user);
                        follow.onclick = () => seguirPessoa(p);
                        const perfil = document.createElement("button"); perfil.className = "publish-button"; perfil.style.background = "#334155"; perfil.style.color = "white"; perfil.textContent = "Ver perfil"; perfil.onclick = () => abrirPerfilPublico(p.id);
                        row.append(img,name,follow,perfil); card.appendChild(row); box.appendChild(card);
                    });
                    if (!box.children.length) box.innerHTML = '<div class="empty">Não foram encontrados utilizadores.</div>';
                } catch (e) { box.textContent = e.message || "Erro de ligação."; }
            }

            async function seguirPessoa(p) {
                try {
                    if (!(await garantirUtilizadorAtual()) || !utilizador || !utilizador.id) {
                        throw new Error("A tua sessão expirou. Inicia sessão novamente.");
                    }
                    if (!p || !p.id) throw new Error("Não foi possível identificar este utilizador.");
                    let r, body;
                    if (p.is_private) {
                        r = await fetch("/follow/request", {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({from:utilizador.id,to:p.id})});
                    } else {
                        r = await fetch("/users/" + encodeURIComponent(p.id) + "/follow", {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({user_id:utilizador.id})});
                    }
                    body = await r.json();
                    if (!r.ok) { alert(body.error || "Não foi possível seguir."); return; }
                    alert(p.is_private ? "Pedido enviado." : (body.following ? "Agora estás a seguir este utilizador." : "Deixaste de seguir."));
                    pesquisarAmigos();
                } catch (e) { alert("Erro de ligação."); }
            }


            // =============================================
            // BLOQUEADOS
            // =============================================

            async function abrirBloqueados() {
                esconderPaineis();
                const blockedSection = document.getElementById("blocked-section");
                if (!blockedSection) { alert("A área de utilizadores bloqueados não está disponível nesta página."); return; }
                blockedSection.style.display = "block";
                const menu = document.getElementById("menu"); if (menu) menu.style.display = "none";
                atualizarNavegacao("");
                const box = document.getElementById("blocked-list");
                box.innerHTML = '<div class="empty">A carregar...</div>';
                try {
                    const r = await fetch("/mobile/messages/blocked", {credentials:"same-origin"});
                    const d = await r.json();
                    if (!r.ok) throw new Error(d.msg || "Não foi possível carregar bloqueados.");
                    box.innerHTML = "";
                    (d.users || []).forEach(p => box.appendChild(criarCartaoPessoa(p,"Desbloquear",() => desbloquearPessoa(p.id))));
                    if (!box.children.length) box.innerHTML = '<div class="empty">Não tens utilizadores bloqueados.</div>';
                } catch (e) { box.textContent = e.message || "Erro de ligação."; }
            }

            async function desbloquearPessoa(id) {
                if (!confirm("Queres desbloquear este utilizador?")) return;
                try {
                    const r = await fetch("/mobile/messages/unblock/" + encodeURIComponent(id), {method:"POST",credentials:"same-origin"});
                    const d = await r.json();
                    if (!r.ok) { alert(d.msg || "Não foi possível desbloquear."); return; }
                    abrirBloqueados();
                } catch (e) { alert("Erro de ligação."); }
            }


            // =============================================
            // PEDIDOS PARA SEGUIR NAS NOTIFICAÇÕES
            // =============================================

            async function carregarPedidosSeguir(container) {
                const titulo = document.createElement("h3");
                titulo.textContent = "Pedidos para seguir";
                titulo.style.marginTop = "22px";
                container.appendChild(titulo);
                try {
                    const r = await fetch("/mobile/follow-requests", {credentials:"same-origin"});
                    const d = await r.json();
                    (d.requests || []).forEach(p => {
                        const card = criarCartaoPessoa(p,"Aceitar",async () => {
                            const ar = await fetch("/follow/accept", {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({id:p.id,user_id:utilizador.id})});
                            const ad = await ar.json();
                            if (!ar.ok) { alert(ad.error || "Não foi possível aceitar."); return; }
                            mostrarNotificacoes();
                        });
                        const reject = document.createElement("button");
                        reject.className = "publish-button"; reject.style.cssText = "margin-top:8px;background:#7f1d1d;color:white"; reject.textContent = "Recusar";
                        reject.onclick = async () => {
                            const rr = await fetch("/follow/reject", {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({id:p.id,user_id:utilizador.id})});
                            if (!rr.ok) { alert("Não foi possível recusar o pedido."); return; }
                            mostrarNotificacoes();
                        };
                        card.appendChild(reject);
                        container.appendChild(card);
                    });
                    if (!(d.requests || []).length) {
                        const vazio = document.createElement("p");
                        vazio.textContent = "Não tens pedidos de seguimento pendentes.";
                        vazio.style.cssText = "color:#94a3b8;font-size:12px;margin-top:8px";
                        container.appendChild(vazio);
                    }
                } catch (e) { console.warn("Pedidos de seguimento indisponíveis", e); }
            }


            // =============================================
            // GARAGEM DO PERFIL
            // =============================================

            async function carregarGaragemPerfil() {
                const box = document.getElementById("profile-garage-list");
                if (!box) return;
                box.innerHTML = '<div class="empty">A carregar garagem...</div>';
                try {
                    const r = await fetch("/api/garage?collection=owned", {
                        credentials: "same-origin", cache: "no-store",
                        headers: {"Accept": "application/json"}
                    });
                    const d = await r.json();
                    if (!r.ok || d.status === "error") throw new Error(d.error || "Erro ao carregar garagem (HTTP " + r.status + ").");
                    const items = Array.isArray(d.items) ? d.items : [];
                    box.innerHTML = "";
                    if (!items.length) {
                        box.innerHTML = '<div class="empty">Ainda não adicionaste automóveis à tua garagem.</div>';
                        return;
                    }
                    items.forEach(v => {
                        const card = document.createElement("div");
                        card.className = "post";
                        card.style.minWidth = "0";
                        if (v.photo_url) {
                            const image = document.createElement("img");
                            image.src = v.photo_url;
                            image.alt = (v.make || "") + " " + (v.model || "");
                            image.style.cssText = "width:100%;height:130px;object-fit:cover;border-radius:10px";
                            image.onerror = function(){ this.style.display = "none"; };
                            card.appendChild(image);
                        }
                        const title = document.createElement("strong");
                        title.textContent = (v.make || "") + " " + (v.model || "");
                        const year = document.createElement("p");
                        year.style.color = "#94a3b8";
                        year.textContent = v.year || "Ano não indicado";
                        card.append(title, year);
                        box.appendChild(card);
                    });
                } catch (e) {
                    console.error("AERON: erro ao carregar garagem", e);
                    box.innerHTML = '<div class="empty">' + String(e.message || "Não foi possível carregar a garagem.").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c])) + '</div>';
                }
            }

            async function carregarListaDesejosPerfil() {
                const box = document.getElementById("profile-wishlist-list");
                if (!box) return;
                box.innerHTML = '<div class="empty">A carregar lista de desejos...</div>';
                try {
                    const r = await fetch("/api/garage?collection=wishlist", {
                        credentials: "same-origin", cache: "no-store",
                        headers: {"Accept": "application/json"}
                    });
                    const d = await r.json();
                    if (!r.ok || d.status === "error") throw new Error(d.error || "Erro ao carregar lista de desejos (HTTP " + r.status + ").");
                    const items = Array.isArray(d.items) ? d.items : [];
                    box.innerHTML = "";
                    if (!items.length) {
                        box.innerHTML = '<div class="empty">Ainda não adicionaste carros à tua lista de desejos.</div>';
                        return;
                    }
                    items.forEach(v => {
                        const card = document.createElement("div");
                        card.className = "post";
                        card.style.minWidth = "0";
                        if (v.photo_url) {
                            const image = document.createElement("img");
                            image.src = v.photo_url;
                            image.alt = (v.make || "") + " " + (v.model || "");
                            image.style.cssText = "width:100%;height:130px;object-fit:cover;border-radius:10px";
                            image.onerror = function(){ this.style.display = "none"; };
                            card.appendChild(image);
                        }
                        const title = document.createElement("strong");
                        title.textContent = (v.make || "") + " " + (v.model || "");
                        const year = document.createElement("p");
                        year.textContent = v.year || "Ano não indicado";
                        year.style.color = "#94a3b8";
                        card.append(title, year);
                        box.appendChild(card);
                    });
                } catch (e) {
                    console.error("AERON: erro ao carregar lista de desejos", e);
                    box.innerHTML = '<div class="empty">' + String(e.message || "Não foi possível carregar a lista de desejos.").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c])) + '</div>';
                }
            }

            async function carregarSobreMim() {
                try {
                    const r=await fetch("/api/aeron/profile/extra",{credentials:"same-origin"});
                    const d=await r.json(); if(!r.ok||d.status!=="ok") throw new Error(d.error||"Erro");
                    const p=d.profile||{};
                    const map=[["about-profession","profession"],["about-birthday","birthday"],["about-interests","interests"],["about-website","website"],["about-status","activity_status"],["about-custom-status","custom_status"],["about-vacation","vacation_until"]];
                    map.forEach(([id,key])=>{const el=document.getElementById(id);if(el)el.value=p[key]||""});
                    const parts=[];
                    if(p.profession)parts.push("Profissão: "+p.profession);
                    if(p.birthday)parts.push("Aniversário: "+p.birthday.split("-").reverse().join("/"));
                    if(p.interests)parts.push("Interesses: "+p.interests);
                    if(p.website)parts.push("Website: "+p.website);
                    if(p.activity_status)parts.push(({gaming:"🎮 A jogar",music:"🎵 A ouvir música",coding:"💻 A programar"}[p.activity_status]||p.activity_status));
                    if(p.custom_status)parts.push(p.custom_status);
                    if(p.vacation_until)parts.push("Ausente até "+p.vacation_until.split("-").reverse().join("/"));
                    const box=document.getElementById("profile-about-display");
                    if(box)box.textContent=parts.length?parts.join(" · "):"Ainda não adicionaste informações sobre ti.";
                }catch(e){const box=document.getElementById("profile-about-display");if(box)box.textContent="Não foi possível carregar o Sobre Mim."}
            }
            function editarSobreMim(){const e=document.getElementById("profile-about-editor");if(e)e.style.display="block"}
            async function guardarSobreMim(){
                const payload={profession:document.getElementById("about-profession").value,birthday:document.getElementById("about-birthday").value,interests:document.getElementById("about-interests").value,website:document.getElementById("about-website").value,activity_status:document.getElementById("about-status").value,custom_status:document.getElementById("about-custom-status").value,vacation_until:document.getElementById("about-vacation").value};
                try{const r=await fetch("/api/aeron/profile/extra",{method:"PUT",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify(payload)});const d=await r.json();if(!r.ok||d.status!=="ok")throw new Error(d.error||"Não foi possível guardar.");document.getElementById("profile-about-editor").style.display="none";await carregarSobreMim();alert("Sobre Mim atualizado.")}catch(e){alert(e.message||"Erro ao guardar.")}
            }

            // =============================================
            // PERFIS DE OUTROS UTILIZADORES E PUBLICAÇÕES
            // =============================================

            async function abrirPerfilPublico(id) {
                if (!(await garantirUtilizadorAtual()) || !utilizador || !utilizador.id) {
                    alert("A tua sessão expirou. Inicia sessão novamente.");
                    return;
                }
                if (!id || !Number.isFinite(Number(id))) return;
                esconderPaineis();
                document.getElementById("public-profile-section").style.display = "block";
                const card = document.getElementById("public-profile-card");
                const postsBox = document.getElementById("public-profile-posts");
                card.textContent = "A carregar perfil...";
                postsBox.innerHTML = "";
                try {
                    const r = await fetch("/users/" + encodeURIComponent(id) + "/profile?viewer_id=" + encodeURIComponent(utilizador.id), {credentials:"same-origin"});
                    const p = await r.json();
                    if (!r.ok) throw new Error(p.error || "Perfil indisponível.");
                    card.innerHTML = "";
                    const img = document.createElement("img"); img.className = "profile-avatar"; aplicarAvatar(img,p.avatar);
                    const nome = document.createElement("h2"); nome.textContent = p.nome || p.username;
                    const username = document.createElement("p"); username.style.color = "#d4af37"; username.textContent = "@" + p.username + " · ID " + p.id;
                    const bio = document.createElement("p"); bio.style.cssText = "margin-top:12px;line-height:1.6;color:#cbd5e1"; bio.textContent = "";
                    const stats = document.createElement("p"); stats.style.cssText = "margin-top:12px;color:#94a3b8"; stats.textContent = (p.seguidores || 0) + " seguidores · " + (p.seguindo || 0) + " a seguir";
                    const aboutDetails = document.createElement("details"); aboutDetails.style.cssText = "margin-top:12px;padding:12px;background:#0b1728;border:1px solid #334155;border-radius:12px";
                    const aboutSummary = document.createElement("summary"); aboutSummary.textContent = "Mais informações · Sobre mim"; aboutSummary.style.cssText = "cursor:pointer;color:#d4af37;font-weight:800";
                    const about = document.createElement("div"); about.style.cssText = "margin-top:10px;line-height:1.7;color:#cbd5e1;white-space:pre-wrap";
                    about.textContent = [p.bio || "", p.profession ? "Profissão: "+p.profession : "", p.interests ? "Interesses: "+p.interests : "", p.website ? "Website: "+p.website : "", "Grupos: "+(p.groups_count || 0), "Conta criada em: "+(p.created_at ? new Date(p.created_at).toLocaleDateString("pt-PT") : "Data indisponível")].filter(Boolean).join("\\n");
                    aboutDetails.append(aboutSummary,about);
                    card.append(img,nome,username,stats,aboutDetails);
                    if (Array.isArray(p.garage) && p.garage.length) {
                        const garageTitle = document.createElement("h3"); garageTitle.textContent = "Garagem"; garageTitle.style.marginTop = "18px"; card.appendChild(garageTitle);
                        const garageGrid = document.createElement("div"); garageGrid.style.cssText = "display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:10px;margin-top:10px";
                        p.garage.forEach(v => { const item = document.createElement("div"); item.style.cssText = "background:#101d30;border:1px solid #334155;border-radius:12px;padding:10px"; if(v.photo_url){const image=document.createElement("img");image.src=v.photo_url;image.alt=(v.make||"")+" "+(v.model||"");image.style.cssText="width:100%;height:100px;object-fit:cover;border-radius:8px";item.appendChild(image)} const title=document.createElement("strong");title.textContent=(v.make||"")+" "+(v.model||"");const year=document.createElement("p");year.textContent=v.year||"Ano não indicado";year.style.color="#94a3b8";item.append(title,year);garageGrid.appendChild(item); });
                        card.appendChild(garageGrid);
                    }
                    const actions = document.createElement("div"); actions.style.cssText = "display:flex;gap:8px;flex-wrap:wrap;margin-top:14px";
                    const follow = document.createElement("button"); follow.className = "publish-button"; follow.textContent = p.seguindo_este_user ? "Deixar de seguir" : (p.pending_request ? "Pedido enviado" : (p.is_private ? "Pedir para seguir" : "Seguir"));
                    follow.disabled = !!p.pending_request;
                    follow.onclick = async () => {
                        if (p.is_private && !p.seguindo_este_user) {
                            const fr = await fetch("/follow/request", {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({from:utilizador.id,to:p.id})});
                            const fd = await fr.json(); if (!fr.ok) { alert(fd.error || "Erro."); return; }
                        } else {
                            const fr = await fetch("/users/" + p.id + "/follow", {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({user_id:utilizador.id})});
                            const fd = await fr.json(); if (!fr.ok) { alert(fd.error || "Erro."); return; }
                        }
                        abrirPerfilPublico(p.id);
                    };
                    const msg = document.createElement("button"); msg.className = "publish-button"; msg.style.background = "#334155"; msg.style.color = "white"; msg.textContent = "Enviar mensagem"; msg.onclick = () => { abrirMensagens().then(() => abrirConversa({id:p.id,nome:p.nome,username:p.username,avatar:p.avatar})); };
                    const options=document.createElement("button");options.className="publish-button";options.style.background="#334155";options.style.color="white";options.textContent="⋮ Opções";
                    options.onclick=async()=>{const choice=prompt("Escreve: SOBRE, BLOQUEAR ou DENUNCIAR");if(!choice)return;const c=choice.trim().toUpperCase();if(c==="SOBRE"){aboutDetails.open=true;aboutDetails.scrollIntoView({behavior:"smooth",block:"center"});return}if(c==="BLOQUEAR"){if(!confirm("Queres bloquear @"+p.username+"?"))return;const br=await fetch("/users/"+p.id+"/block",{method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({user_id:utilizador.id})});const bd=await br.json();if(!br.ok)alert(bd.error||"Não foi possível bloquear.");else{alert("Utilizador bloqueado.");mostrarFeed()}return}if(c==="DENUNCIAR"){const motivo=prompt("Indica o motivo da denúncia:");if(!motivo)return;const rr=await fetch("/users/"+p.id+"/report",{method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({user_id:utilizador.id,motivo})});const rd=await rr.json();alert(rd.error||"Denúncia enviada.");return}alert("Opção inválida.")};
                    actions.append(follow,msg,options); card.appendChild(actions);
                    if (!p.pode_ver_publicacoes) {
                        postsBox.innerHTML = '<div class="empty">Esta conta é privada. Tens de aguardar que o teu pedido seja aceite.</div>';
                    } else {
                        const pr = await fetch("/users/" + encodeURIComponent(id) + "/posts?viewer_id=" + encodeURIComponent(utilizador.id), {credentials:"same-origin"});
                        const pd = await pr.json();
                        if (!pr.ok) throw new Error(pd.error || "Não foi possível carregar publicações.");
                        if (!pd.length) postsBox.innerHTML = '<div class="empty">Este utilizador ainda não tem publicações.</div>';
                        else pd.forEach(post => postsBox.appendChild(criarCartaoPost(post,false)));
                    }
                    window.scrollTo({top:0,behavior:"smooth"});
                } catch (e) { card.textContent = e.message || "Erro de ligação."; }
            }


            // =============================================
            // AERON AI
            // =============================================

            let aiHistory = [];
            function abrirAeronAI() {
                esconderPaineis();
                document.getElementById("aeron-ai-section").style.display = "block";
                document.getElementById("menu").style.display = "none";
                atualizarNavegacao("");
                document.getElementById("ai-question").focus();
            }

            if (!document.getElementById("aeron-ai-markdown-style")) {
                const markdownStyle = document.createElement("style");
                markdownStyle.id = "aeron-ai-markdown-style";
                markdownStyle.textContent = `
                    .aeron-ai-formatted p { margin: 0 0 9px; }
                    .aeron-ai-formatted p:last-child { margin-bottom: 0; }
                    .aeron-ai-formatted strong { font-weight: 800; color: #ffffff; }
                    .aeron-ai-formatted em { font-style: italic; }
                    .aeron-ai-formatted h1,.aeron-ai-formatted h2,.aeron-ai-formatted h3 { margin: 12px 0 7px; color: #f5c542; line-height: 1.3; }
                    .aeron-ai-formatted ul { margin: 7px 0 10px 20px; padding: 0; }
                    .aeron-ai-formatted li { margin: 4px 0; }
                    .aeron-ai-formatted code { background: #0b1220; padding: 2px 5px; border-radius: 4px; }
                `;
                document.head.appendChild(markdownStyle);
            }

            function renderAeronMarkdown(conteudo) {
                const escapar = valor => String(valor)
                    .replace(/&/g, "&amp;")
                    .replace(/</g, "&lt;")
                    .replace(/>/g, "&gt;")
                    .replace(/"/g, "&quot;")
                    .replace(/'/g, "&#39;");

                const linhas = escapar(conteudo || "").replace(/\\r/g, "").split("\\n");
                const saida = [];
                let listaAberta = false;

                const fecharLista = () => {
                    if (listaAberta) {
                        saida.push("</ul>");
                        listaAberta = false;
                    }
                };

                const inline = texto => texto
                    .replace(/`([^`]+)`/g, "<code>$1</code>")
                    .replace(/\\*\\*(.+?)\\*\\*/g, "<strong>$1</strong>")
                    .replace(/__(.+?)__/g, "<strong>$1</strong>")
                    .replace(/\\*(?!\\s)(.+?)(?<!\\s)\\*/g, "<em>$1</em>")
                    .replace(/_(?!\\s)(.+?)(?<!\\s)_/g, "<em>$1</em>");

                for (const linhaOriginal of linhas) {
                    const linha = linhaOriginal.trim();
                    if (!linha) {
                        fecharLista();
                        continue;
                    }

                    const titulo = linha.match(/^(#{1,3})\\s+(.+)$/);
                    if (titulo) {
                        fecharLista();
                        const nivel = titulo[1].length;
                        saida.push("<h" + nivel + ">" + inline(titulo[2]) + "</h" + nivel + ">");
                        continue;
                    }

                    const item = linha.match(/^(?:[-*•])\\s+(.+)$/);
                    if (item) {
                        if (!listaAberta) {
                            saida.push("<ul>");
                            listaAberta = true;
                        }
                        saida.push("<li>" + inline(item[1]) + "</li>");
                        continue;
                    }

                    fecharLista();
                    saida.push("<p>" + inline(linha) + "</p>");
                }

                fecharLista();
                return saida.join("");
            }

            // Enter envia; Shift+Enter mantém a possibilidade de escrever uma nova linha.
            document.getElementById("ai-question").addEventListener("keydown", function(e) {
                if (e.key === "Enter" && !e.shiftKey && !e.isComposing) {
                    e.preventDefault();
                    document.getElementById("ai-chat-form").requestSubmit();
                }
            });

            document.getElementById("ai-chat-form").addEventListener("submit", async function(e) {
                e.preventDefault();
                const input = document.getElementById("ai-question");
                const question = input.value.trim();
                if (!question) return;
                const box = document.getElementById("ai-chat-history");
                const status = document.getElementById("ai-status");
                const userLine = document.createElement("div"); userLine.className = "post"; userLine.style.marginBottom = "8px"; userLine.textContent = "Tu: " + question; box.appendChild(userLine);
                input.value = ""; status.textContent = "A AERON AI está a pensar...";
                try {
                    const r = await fetch("/mobile/ai/chat", {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({question,history:aiHistory})});
                    const d = await r.json();
                    if (!r.ok || d.status !== "ok") { status.textContent = d.msg || "Não foi possível obter resposta."; return; }
                    const answer = d.answer || "Não consegui gerar uma resposta.";
                    aiHistory.push({role:"user",content:question},{role:"assistant",content:answer});
                    const answerBox = document.createElement("div"); answerBox.className = "post"; answerBox.style.borderColor = "#426b94";
                    const label = document.createElement("strong"); label.textContent = "AERON AI";
                    const text = document.createElement("div");
                    text.className = "aeron-ai-formatted";
                    text.style.cssText = "line-height:1.7;margin-top:8px;overflow-wrap:anywhere";
                    text.innerHTML = renderAeronMarkdown(answer);
                    answerBox.append(label,text); box.appendChild(answerBox); box.scrollTop = box.scrollHeight; status.textContent = "";
                } catch (err) { status.textContent = "Erro de ligação à AERON AI."; }
            });


            // =============================================
            // LEITOR QR COM CÂMARA
            // =============================================

            let qrStream = null;
            let qrFrame = null;
            let qrLastValue = "";
            function abrirLeitorQR() {
                esconderPaineis();
                document.getElementById("qr-reader-section").style.display = "block";
                document.getElementById("menu").style.display = "none";
                atualizarNavegacao("");
            }

            async function iniciarLeitorQR() {
                const video = document.getElementById("qr-video");
                const resultado = document.getElementById("qr-reader-result");
                if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) {
                    resultado.textContent = "Este navegador não permite aceder à câmara. Usa a opção de carregar imagem.";
                    return;
                }
                if (!("BarcodeDetector" in window) && typeof window.jsQR !== "function") {
                    resultado.textContent = "O descodificador QR não está disponível. Verifica a ligação à internet ou usa um navegador atualizado.";
                    return;
                }
                try {
                    const detector = ("BarcodeDetector" in window) ? new BarcodeDetector({formats:["qr_code"]}) : null;
                    const canvas = document.getElementById("qr-canvas");
                    const ctx = canvas.getContext("2d", {willReadFrequently:true});
                    qrStream = await navigator.mediaDevices.getUserMedia({video:{facingMode:{ideal:"environment"}},audio:false});
                    video.srcObject = qrStream; video.style.display = "block"; await video.play();
                    resultado.textContent = "Câmara ativa. Aponta para um código QR.";
                    const scan = async () => {
                        if (!qrStream) return;
                        try {
                            let valor = "";
                            if (detector) {
                                const codes = await detector.detect(video);
                                if (codes.length) valor = codes[0].rawValue || "";
                            } else if (video.videoWidth && video.videoHeight) {
                                canvas.width = video.videoWidth;
                                canvas.height = video.videoHeight;
                                ctx.drawImage(video, 0, 0, canvas.width, canvas.height);
                                const frame = ctx.getImageData(0, 0, canvas.width, canvas.height);
                                const code = window.jsQR(frame.data, frame.width, frame.height, {inversionAttempts:"attemptBoth"});
                                if (code) valor = code.data;
                            }
                            if (valor) {
                                pararLeitorQR(); mostrarResultadoQR(valor); return;
                            }
                        } catch (e) {}
                        qrFrame = requestAnimationFrame(scan);
                    };
                    scan();
                } catch (e) {
                    resultado.textContent = "Não foi possível abrir a câmara. Verifica as permissões do navegador.";
                    pararLeitorQR();
                }
            }

            function pararLeitorQR() {
                if (qrFrame) cancelAnimationFrame(qrFrame);
                qrFrame = null;
                if (qrStream) qrStream.getTracks().forEach(t => t.stop());
                qrStream = null;
                const video = document.getElementById("qr-video");
                if (video) { video.pause(); video.srcObject = null; video.style.display = "none"; }
            }

            let qrTokenAtual = null;

            async function mostrarResultadoQR(valor) {
                qrLastValue = String(valor || "").trim();
                qrTokenAtual = null;
                const result = document.getElementById("qr-reader-result");
                const card = document.getElementById("qr-request-card");
                card.style.display = "none";
                let parsed;
                try { parsed = new URL(qrLastValue, window.location.origin); }
                catch (_) { result.textContent = "Código QR inválido."; return; }
                const match = parsed.pathname.match(/^\\/qr-login\\/authorize\\/([A-Za-z0-9._~-]+)\\/?$/);
                if (!match || parsed.hostname !== window.location.hostname) {
                    result.textContent = "Este código QR não pertence a um pedido de acesso AERON.";
                    return;
                }
                qrTokenAtual = match[1];
                result.textContent = "A validar pedido de acesso AERON...";
                try {
                    const r = await fetch("/qr-login/preview/" + encodeURIComponent(qrTokenAtual), {credentials:"same-origin",cache:"no-store"});
                    const d = await r.json();
                    if (!r.ok || d.status !== "ok") throw new Error(d.msg || "Pedido QR indisponível.");
                    document.getElementById("qr-request-name").textContent = d.account.nome || d.account.username;
                    document.getElementById("qr-request-username").textContent = "@" + d.account.username + " · ID " + d.account.id;
                    aplicarAvatar(document.getElementById("qr-request-avatar"), d.account.avatar);
                    card.style.display = "block";
                    result.textContent = "Pedido válido. Confirma se reconheces a tua conta antes de autorizar.";
                } catch (e) {
                    qrTokenAtual = null;
                    result.textContent = e.message || "Não foi possível validar o pedido QR.";
                }
            }

            async function responderPedidoQR(acao) {
                if (!qrTokenAtual) return;
                const endpoint = acao === "approve" ? "/qr-login/approve-web" : "/qr-login/reject-web";
                const buttons = [document.getElementById("qr-approve-button"), document.getElementById("qr-reject-button")];
                buttons.forEach(b => b.disabled = true);
                try {
                    const r = await fetch(endpoint, {method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify({qr_token:qrTokenAtual})});
                    const d = await r.json();
                    if (!r.ok || d.status !== "ok") throw new Error(d.msg || "Não foi possível atualizar o pedido.");
                    document.getElementById("qr-request-card").style.display = "none";
                    document.getElementById("qr-reader-result").textContent = acao === "approve" ? "✓ Pedido autorizado. O dispositivo pode agora iniciar sessão." : "Pedido recusado. O dispositivo não terá acesso à tua conta.";
                    qrTokenAtual = null;
                } catch (e) {
                    document.getElementById("qr-reader-result").textContent = e.message || "Erro de ligação.";
                } finally { buttons.forEach(b => b.disabled = false); }
            }
            function autorizarPedidoQR() { return responderPedidoQR("approve"); }
            function recusarPedidoQR() { return responderPedidoQR("reject"); }

            // O site desktop remove a secção do leitor QR. Só registar o evento
            // quando o campo existe, para não interromper o restante JavaScript.
            const qrImageInput = document.getElementById("qr-image-input");
            if (qrImageInput) {
                qrImageInput.addEventListener("change", async function() {
                    const file = this.files && this.files[0]; if (!file) return;
                    try {
                        const bitmap = await createImageBitmap(file);
                        let valor = "";
                        if ("BarcodeDetector" in window) {
                            const detector = new BarcodeDetector({formats:["qr_code"]});
                            const codes = await detector.detect(bitmap);
                            if (codes.length) valor = codes[0].rawValue || "";
                        } else if (typeof window.jsQR === "function") {
                            const canvas = document.getElementById("qr-canvas");
                            const ctx = canvas.getContext("2d", {willReadFrequently:true});
                            canvas.width = bitmap.width; canvas.height = bitmap.height;
                            ctx.drawImage(bitmap,0,0);
                            const frame = ctx.getImageData(0,0,canvas.width,canvas.height);
                            const code = window.jsQR(frame.data,frame.width,frame.height,{inversionAttempts:"attemptBoth"});
                            if (code) valor = code.data;
                        }
                        if (valor) mostrarResultadoQR(valor);
                        else document.getElementById("qr-reader-result").textContent = "Não foi encontrado nenhum código QR nessa imagem.";
                    } catch (e) { document.getElementById("qr-reader-result").textContent = "Não foi possível ler esta imagem."; }
                    this.value = "";
                });
            }


            // =============================================
            // PRIVACIDADE
            // =============================================

            async function abrirPrivacidade() {

                esconderPaineis();

                document.getElementById("privacy-section").style.display = "block";

                document.getElementById("menu").style.display = "none";

                atualizarNavegacao("");

                // Atualizar os dados antes de os apresentar.
                const response = await fetch("/mobile/me", {
                    credentials: "same-origin",
                    cache: "no-store"
                });

                if (response.ok) {
                    utilizador = await response.json();
                }

                await carregarDadosPerfilExtra();
                document.getElementById("privacy-email").textContent =
                    utilizador.email || "Não definido";

                document.getElementById("privacy-recovery").textContent =
                    utilizador.email_recuperacao || "Não definido";

                document.getElementById("privacy-status").textContent =
                    utilizador.privacidade === "privada"
                    ? "🔒 Conta privada"
                    : "🌐 Conta pública";
                document.getElementById("privacy-toggle-button").textContent =
                    utilizador.privacidade === "privada"
                    ? "Tornar conta pública"
                    : "Tornar conta privada";

                window.scrollTo({top: 0, behavior: "smooth"});
            }


            function avisarAlteracaoEmail(tipo) {
                const campo = tipo === "principal" ? "email principal" : "email de recuperação";
                alert("Por segurança, cada utilizador deve alterar o " + campo + " diretamente na aplicação AERON. Esta alteração não pode ser feita pela versão web/mobile.");
            }

            async function alternarPrivacidadeConta() {
                if (!utilizador) return;
                const atualPrivada = utilizador.privacidade === "privada";
                const novaPrivada = !atualPrivada;
                const pergunta = novaPrivada
                    ? "Queres tornar a tua conta privada? Os novos seguidores terão de ser aprovados."
                    : "Queres tornar a tua conta pública? O teu perfil poderá ser visto publicamente.";
                if (!confirm(pergunta)) return;
                const btn = document.getElementById("privacy-toggle-button");
                btn.disabled = true;
                try {
                    const r = await fetch("/mobile/privacy/toggle", {
                        method: "POST", credentials: "same-origin",
                        headers: {"Content-Type":"application/json"},
                        body: JSON.stringify({private: novaPrivada})
                    });
                    const d = await r.json();
                    if (!r.ok || d.status !== "ok") throw new Error(d.msg || "Não foi possível alterar a privacidade.");
                    utilizador.privacidade = d.privacidade;
                    document.getElementById("privacy-status").textContent = novaPrivada ? "🔒 Conta privada" : "🌐 Conta pública";
                    btn.textContent = novaPrivada ? "Tornar conta pública" : "Tornar conta privada";
                    alert(d.msg || "Privacidade atualizada.");
                } catch (e) { alert(e.message || "Erro de ligação."); }
                finally { btn.disabled = false; }
            }


            async function carregarDadosPerfilExtra(){
                try{const r=await fetch('/api/aeron/profile/extra',{credentials:'same-origin'});const d=await r.json();const p=d.profile||{};
                    const cat=document.getElementById('professional-category');if(cat&&p.professional_category)cat.value=p.professional_category;
                    const prof=document.getElementById('professional-profession');if(prof)prof.value=p.profession||'';
                    const box=document.getElementById('professional-settings');if(box)box.style.display=p.professional_account?'block':'none';
                    const editor=document.getElementById('profile-links-editor');if(editor){const links=p.external_links||[];editor.innerHTML='';for(let i=0;i<3;i++){const x=links[i]||{};editor.insertAdjacentHTML('beforeend',`<label style="display:block;margin:8px 0">Nome do link<input class="publish-input profile-link-label" maxlength="60" value="${String(x.label||'').replace(/&/g,'&amp;').replace(/"/g,'&quot;')}" placeholder="Instagram"></label><label style="display:block;margin:8px 0">URL<input class="publish-input profile-link-url" type="url" value="${String(x.url||'').replace(/&/g,'&amp;').replace(/"/g,'&quot;')}" placeholder="https://..."></label>`);}}
                }catch(e){console.warn('AERON: não foi possível carregar perfil profissional',e)}
            }
            async function alternarContaProfissional(){
                const box=document.getElementById('professional-settings');if(!box)return;
                if(box.style.display==='block'){box.style.display='none';return;}
                const ok=confirm('A conta profissional permite apresentar categoria e profissão no teu perfil. Queres ativar esta modalidade?');if(!ok)return;
                await carregarDadosPerfilExtra();box.style.display='block';
                try{const r=await fetch('/api/aeron/profile/extra',{method:'PUT',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify({professional_account:true,professional_confirmed:true})});const d=await r.json();if(!r.ok)throw new Error(d.error||'Não foi possível ativar.');}catch(e){alert(e.message)}
            }
            async function guardarContaProfissional(){
                try{const r=await fetch('/api/aeron/profile/extra',{method:'PUT',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify({professional_account:true,professional_confirmed:true,professional_category:document.getElementById('professional-category').value,profession:document.getElementById('professional-profession').value})});const d=await r.json();if(!r.ok)throw new Error(d.error||'Não foi possível guardar.');alert('Dados profissionais guardados.');}catch(e){alert(e.message)}
            }
            async function guardarLinksPerfil(){
                const labels=[...document.querySelectorAll('.profile-link-label')],urls=[...document.querySelectorAll('.profile-link-url')],links=[];
                for(let i=0;i<3;i++){const label=labels[i]?.value.trim(),url=urls[i]?.value.trim();if(label&&url)links.push({label,url});else if(label||url){alert('Preenche o nome e o endereço de cada link.');return}}
                try{const r=await fetch('/api/aeron/profile/extra',{method:'PUT',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify({external_links:links})});const d=await r.json();if(!r.ok)throw new Error(d.error||'Não foi possível guardar.');alert('Links atualizados.');}catch(e){alert(e.message)}
            }

            // =============================================
            // ALTERAR PALAVRA-PASSE
            // =============================================

            async function alterarPassword() {

                const atual = prompt("Introduz a palavra-passe atual:");

                if (atual === null) return;

                const nova = prompt("Introduz a nova palavra-passe:");

                if (nova === null) return;

                const confirmar = prompt("Confirma a nova palavra-passe:");

                if (confirmar === null) return;

                if (nova !== confirmar) {

                    alert("As palavras-passe não coincidem.");

                    return;
                }

                if (nova.length < 8) {

                    alert("A nova palavra-passe deve ter pelo menos 8 caracteres.");

                    return;
                }

                try {

                    const response = await fetch(
                        "/mobile/change-password",
                        {
                            method: "POST",
                            credentials: "same-origin",
                            headers: {
                                "Content-Type": "application/json"
                            },
                            body: JSON.stringify({
                                old_password: atual,
                                new_password: nova
                            })
                        }
                    );

                    const result = await response.json();

                    if (!response.ok || result.status !== "ok") {

                        alert(
                            result.msg ||
                            "Não foi possível alterar a palavra-passe."
                        );

                        return;
                    }

                    alert("Palavra-passe alterada com sucesso.");

                } catch (error) {

                    alert("Erro de ligação ao servidor.");
                }
            }


            // =============================================
            // ELIMINAR CONTA
            // =============================================

            async function eliminarConta() {

                const password = prompt(
                    "Para confirmar, introduz a tua palavra-passe:"
                );

                if (password === null) return;

                if (!confirm(
                    "Tens a certeza que pretendes eliminar a tua conta?"
                )) {
                    return;
                }

                try {

                    const response = await fetch(
                        "/mobile/delete-account",
                        {
                            method: "POST",
                            credentials: "same-origin",
                            headers: {
                                "Content-Type": "application/json"
                            },
                            body: JSON.stringify({
                                password: password
                            })
                        }
                    );

                    const result = await response.json();

                    if (!response.ok || result.status !== "ok") {

                        alert(
                            result.msg ||
                            "Não foi possível eliminar a conta."
                        );

                        return;
                    }

                    alert("A tua conta foi eliminada.");

                    window.location.replace("/mobile");

                } catch (error) {

                    alert("Erro de ligação ao servidor.");
                }
            }


            // =============================================
            // SESSÕES
            // =============================================

            async function abrirSessoes() {

                esconderPaineis();

                document.getElementById("sessions-section").style.display = "block";

                document.getElementById("menu").style.display = "none";

                atualizarNavegacao("");

                const container = document.getElementById("sessions-list");

                container.innerHTML =
                    '<div class="empty">A carregar sessões...</div>';

                try {

                    const response = await fetch(
                        "/mobile/sessions/data",
                        {
                            credentials: "same-origin"
                        }
                    );

                    const result = await response.json();

                    if (!response.ok) {

                        container.textContent =
                            result.msg || "Não foi possível carregar sessões.";

                        return;
                    }

                    container.innerHTML = "";

                    if (!result.sessoes || !result.sessoes.length) {

                        container.innerHTML =
                            '<div class="empty">Não existem sessões ativas.</div>';

                        return;
                    }

                    result.sessoes.forEach(s => {

                        const card = document.createElement("div");

                        card.className = "post";

                        const title = document.createElement("h3");

                        title.textContent = "💻 " + s.platform;

                        const info = document.createElement("p");

                        info.style.color = "#94a3b8";
                        info.style.fontSize = "12px";
                        info.style.lineHeight = "1.8";
                        info.style.marginTop = "10px";

                        info.textContent =
                            "Localização: " + s.location +
                            " | IP: " + s.ip +
                            " | Entrada: " + s.created_at;

                        const button = document.createElement("button");

                        button.className = "delete-post";
                        button.style.marginTop = "13px";

                        button.textContent = s.atual
                            ? "Terminar esta sessão"
                            : "Terminar sessão";

                        button.onclick = async function() {

                            if (!confirm("Queres terminar esta sessão?")) {
                                return;
                            }

                            const r = await fetch(
                                "/mobile/sessions/" + s.id + "/revoke",
                                {
                                    method: "POST",
                                    credentials: "same-origin"
                                }
                            );

                            const d = await r.json();

                            if (!r.ok) {
                                alert(d.msg || "Erro.");
                                return;
                            }

                            if (s.atual) {
                                window.location.replace("/mobile");
                                return;
                            }

                            abrirSessoes();
                        };

                        card.appendChild(title);
                        card.appendChild(info);
                        card.appendChild(button);

                        container.appendChild(card);
                    });

                } catch (error) {

                    container.textContent = "Erro de ligação.";
                }
            }


            // =============================================
            // CRÉDITOS
            // =============================================

            function abrirCreditos() {

                esconderPaineis();

                document.getElementById("credits-section").style.display = "block";

                document.getElementById("menu").style.display = "none";

                atualizarNavegacao("");

                window.scrollTo({top: 0, behavior: "smooth"});
            }


            // =============================================
            // LOGOUT
            // =============================================

            async function terminarSessao() {

                if (!confirm(
                    "Queres terminar a sessão da AERON neste telemóvel?"
                )) {
                    return;
                }

                try {

                    await fetch("/mobile/logout", {
                        method: "POST",
                        credentials: "same-origin"
                    });

                } finally {

                    window.location.replace("/mobile");
                }
            }


            // =============================================
            // INICIAR
            // =============================================

            async function iniciar() {

                const valido = await carregarPerfil();

                if (!valido) return;

                await carregarFeed();
            }

            // Se vier de "Enviar mensagem", abre diretamente a área de mensagens.
            // Evita executar em paralelo a inicialização normal do feed/perfil.
            (async function iniciarPaginaDesktop(){
                const params = new URLSearchParams(window.location.search);
                const destinoId = Number(params.get("open_message") || 0);
                if (!destinoId) {
                    await iniciar();
                    return;
                }
                try {
                    if (!(await garantirUtilizadorAtual())) {
                        window.location.replace("/desktop");
                        return;
                    }
                    await abrirMensagens();
                    await abrirConversa({id:destinoId,username:"Utilizador",nome:"Conversa",avatar:"default"});
                    params.delete("open_message");
                    const qs=params.toString();
                    history.replaceState({},"",window.location.pathname+(qs?"?"+qs:""));
                } catch (e) {
                    console.error("AERON: não foi possível abrir a conversa pedida pelo perfil", e);
                    const box=document.getElementById("chat-history");
                    if(box) box.textContent=e.message || "Não foi possível abrir a conversa.";
                    // Mantém a pessoa na área de mensagens, em vez de a deixar no feed.
                    const section=document.getElementById("messages-section");
                    if(section) section.style.display="block";
                }
            })();

        </script>

    </body>
    </html>
    """

    html_home = html_home.replace("</body>", '\n    <script>\n    // Fallback independente: mantém o perfil preenchido mesmo se outro módulo da página falhar.\n    (function(){\n      async function aeronPerfilFallback(){\n        try{\n          const r=await fetch(\'/mobile/me\',{credentials:\'same-origin\',cache:\'no-store\'});\n          if(!r.ok) return;\n          const d=await r.json(); if(!d || d.status!==\'ok\') return;\n          const nome=d.nome || d.username || \'Utilizador\';\n          const set=(id,v)=>{const e=document.getElementById(id);if(e)e.textContent=v;};\n          set(\'profile-name\',nome);set(\'profile-username\',\'@\'+(d.username||\'\'));\n          set(\'profile-id\',d.id);set(\'profile-first-name\',nome);set(\'profile-identifier\',d.username||\'\');\n          set(\'profile-coins\',\'🪙 \'+(Number(d.moedas)||0));set(\'welcome-name\',nome);\n          set(\'welcome-user\',\'@\'+(d.username||\'\'));set(\'welcome-coins\',\'🪙 \'+(Number(d.moedas)||0)+\' moedas\');\n          function avatar(el,value){\n            if(!el)return;let u=String(value||\'\').trim();\n            if(!u)u=\'/static/avatars/default.png\';\n            else if(!/^https?:\\/\\//i.test(u)&&!u.startsWith(\'/\'))u=\'/avatar/\'+encodeURIComponent(u.replace(/^static\\/avatars\\//,\'\').replace(/^avatars\\//,\'\'));\n            el.onerror=function(){this.onerror=null;this.src=\'/static/avatars/default.png\';};\n            el.src=u+(u.includes(\'?\')?\'&\':\'?\')+\'v=\'+Date.now();\n          }\n          avatar(document.getElementById(\'profile-avatar\'),d.avatar);\n          avatar(document.getElementById(\'welcome-avatar\'),d.avatar);\n          const cover=document.getElementById(\'profile-cover\');\n          if(cover&&d.banner){\n            let b=String(d.banner).trim();\n            if(!/^https?:\\/\\//i.test(b)&&!b.startsWith(\'/\'))b=\'/banner/\'+encodeURIComponent(b.replace(/^static\\/banners\\//,\'\').replace(/^banners\\//,\'\'));\n            cover.style.backgroundImage=\'url("\'+b.replace(/"/g,\'\')+\'?v=\'+Date.now()+\'")\';\n          }\n          set(\'profile-bio\',d.bio||\'Ainda não existe uma biografia.\');\n        }catch(e){console.error(\'AERON: falha no carregamento de perfil (fallback)\',e);}\n      }\n      if(document.readyState===\'loading\')document.addEventListener(\'DOMContentLoaded\',aeronPerfilFallback);else aeronPerfilFallback();\n    })();\n    </script>\n' + "</body>", 1)
    pagina_home = render_template_string(html_home)

    if _aeron_admin_flag := (getattr(user, "role", None) == "admin" or user.id == 1):
        admin_shortcut = """
        <a href="/admin/dashboard" id="aeron-admin-shortcut"
           style="position:fixed;right:18px;bottom:112px;z-index:9999;
           display:block;padding:12px 16px;border-radius:12px;
           background:#d6b65b;color:#080d18;font-weight:800;
           text-decoration:none;box-shadow:0 8px 28px #0008">
           🛡️ Painel de Administração
        </a>
        """
        pagina_home = pagina_home.replace("</body>", admin_shortcut + "\n</body>", 1)

    response = app.make_response(pagina_home)
    response.headers["Cache-Control"] = "no-store"
    return response


@app.route("/desktop/home", methods=["GET"])
def aeron_desktop_home():
    '''Versão web independente: mantém o design AERON, sem leitor/ações QR.'''
    user = mobile_user_atual()
    if not user:
        return redirect("/desktop")

    original_response = aeron_mobile_home()
    if not hasattr(original_response, "get_data"):
        return original_response
    html = original_response.get_data(as_text=True)

    # Retirar o botão do menu que abre o leitor QR.
    html = re.sub(
        r"\s*<button\b(?=[^>]*onclick=[\"']abrirLeitorQR\(\)[\"'])[^>]*>.*?</button>",
        "", html, count=1, flags=re.IGNORECASE | re.DOTALL
    )
    # Retirar toda a secção do leitor QR do HTML entregue ao computador.
    html = re.sub(
        r"\s*<!--\s*LEITOR QR\s*-->\s*<section\b[^>]*id=[\"']qr-reader-section[\"'][^>]*>.*?</section>",
        "", html, count=1, flags=re.IGNORECASE | re.DOTALL
    )
    # Mantém "Entradas autorizadas por QR" como área de gestão separada.
    # Apenas o leitor/câmara QR é removido da versão de computador.
    html = html.replace("abrirLink('/mobile/authorized')", "abrirLink('/mobile/authorized?layout=desktop')")
    # A navegação comum não pode tentar alterar .style de painéis removidos.
    html = html.replace(
        'const painel = document.getElementById(id); if (painel) painel.style.display = "none";',
        'const painel = document.getElementById(id); if (painel) painel.style.display = "none";'
    )
    # Substituir links com ID de utilizador por endpoints que usam a sessão.
    html = html.replace("'/suporte/new?user_id=' + encodeURIComponent(utilizador.id)", "'/suporte/new'")
    html = html.replace('<title>AERON | Mobile</title>', '<title>AERON</title>')
    html = html.replace('window.location.replace("/mobile");', 'window.location.replace("/desktop");')
    html = html.replace('Queres guardar a tua conta neste telemóvel?', 'Pretende guardar a sua conta neste PC?')
    html = html.replace('Podes abrir a AERON Web neste telemóvel.', 'Podes abrir a AERON no seu PC.')
    desktop_menu_links = """
    <div class="aeron-desktop-more-info">
      <button type="button" onclick="window.location.href='/desktop/download'">Download AERON</button>
    </div>
    <style>
      .aeron-desktop-more-info{border-top:1px solid #334155;margin-top:8px;padding-top:8px}
      .aeron-desktop-more-info button{width:100%;background:#263449;color:#f2d77e;text-align:left;padding:12px 14px;border:0;border-radius:9px;cursor:pointer;font-size:13px;font-weight:800}
      .aeron-desktop-more-info button:hover{background:#344967}
    </style>
    """
    # A opção única fica no fim do menu, depois das ações normais já existentes.
    html = html.replace('</div>\n', '</div>\n', 1)
    menu_close = html.find('</div>', html.find('<div class="menu" id="menu">'))
    if menu_close != -1:
        html = html[:menu_close] + desktop_menu_links + html[menu_close:]
    # No desktop, a secção "Mais informação" da versão móvel não é apresentada.
    html = re.sub(r'<details class="aeron-more-info-mobile">.*?</details>', '', html, count=1, flags=re.DOTALL)

    html = html.replace('</body>', '''<style>
      /* O computador conserva o sistema visual AERON, com área de trabalho larga. */
      @media (min-width: 900px) {
        body.aeron-desktop { min-width: 760px; }
        body.aeron-desktop .container, body.aeron-desktop main { max-width: 1500px; }
      }
    </style><script>document.body.classList.add("aeron-desktop");</script></body>''', 1)

    response = app.make_response(html)
    response.headers["Cache-Control"] = "no-store, private"
    response.headers["X-AERON-Experience"] = "desktop"
    return response


# =====================================================
# TERMINAR SESSÃO MOBILE
# =====================================================

@app.route("/mobile/logout", methods=["POST"])
def mobile_logout():

    user_id = session.get("user_id")
    token = session.get("session_token")

    if token and user_id:

        try:

            sessao_db = UserSession.query.filter_by(
                session_token=token,
                user_id=user_id,
                active=True
            ).first()

            if sessao_db:

                sessao_db.active = False

                if hasattr(sessao_db, "terminated_at"):
                    sessao_db.terminated_at = datetime.utcnow()

                db.session.commit()

        except Exception:

            db.session.rollback()

            app.logger.exception(
                "Erro ao terminar sessão mobile."
            )

    session.clear()

    return jsonify(
        status="ok",
        msg="Sessão terminada."
    ), 200


# =====================================================
# ALTERAR PALAVRA-PASSE MOBILE
# =====================================================

@app.route("/mobile/change-password", methods=["POST"])
def mobile_change_password():

    user = mobile_user_atual()

    if not user:
        session.clear()

        return jsonify(
            status="error",
            msg="Sessão inválida."
        ), 401

    data = request.get_json(silent=True) or {}

    atual = data.get("old_password") or ""
    nova = data.get("new_password") or ""

    if not atual or not nova:
        return jsonify(
            status="error",
            msg="Preenche todos os campos."
        ), 400

    if len(nova) < 8:
        return jsonify(
            status="error",
            msg="A nova palavra-passe deve ter pelo menos 8 caracteres."
        ), 400

    if not verificar_hash_password(atual, user.password):
        return jsonify(
            status="error",
            msg="A palavra-passe atual está incorreta."
        ), 400

    try:

        historicos = PasswordHistory.query.filter_by(
            user_id=user.id
        ).all()

        if verificar_hash_password(nova, user.password):
            return jsonify(
                status="error",
                msg="Não podes reutilizar a palavra-passe atual."
            ), 400

        for historico in historicos:

            if verificar_hash_password(
                nova,
                historico.password_hash
            ):
                return jsonify(
                    status="error",
                    msg="Já utilizaste esta palavra-passe anteriormente."
                ), 400

        db.session.add(
            PasswordHistory(
                user_id=user.id,
                password_hash=user.password,
                changed_at=datetime.utcnow()
            )
        )

        user.password = hash_password(nova)

        # password_changed é um indicador booleano no modelo.
        if hasattr(user, "password_changed"):
            user.password_changed = True

        db.session.commit()

        return jsonify(
            status="ok",
            msg="Palavra-passe alterada com sucesso."
        ), 200

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro ao alterar palavra-passe mobile."
        )

        return jsonify(
            status="error",
            msg="Não foi possível alterar a palavra-passe."
        ), 500


# =====================================================
# ELIMINAR CONTA MOBILE
# =====================================================

@app.route("/mobile/delete-account", methods=["POST"])
def mobile_delete_account():

    user = mobile_user_atual()

    if not user:
        session.clear()

        return jsonify(
            status="error",
            msg="Sessão inválida."
        ), 401

    data = request.get_json(silent=True) or {}

    password = data.get("password") or ""

    if not verificar_hash_password(password, user.password):
        return jsonify(
            status="error",
            msg="A palavra-passe está incorreta."
        ), 400

    try:

        user.apagado = True
        user.ativo = False

        if hasattr(user, "desativado_em"):
            user.desativado_em = datetime.utcnow()

        UserSession.query.filter_by(
            user_id=user.id,
            active=True
        ).update({
            "active": False
        })

        db.session.commit()

        session.clear()

        return jsonify(
            status="ok",
            msg="Conta eliminada."
        ), 200

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro ao eliminar conta mobile."
        )

        return jsonify(
            status="error",
            msg="Não foi possível eliminar a conta."
        ), 500


# =====================================================
# SESSÕES MOBILE - LISTAR
# =====================================================

@app.route("/mobile/sessions/data", methods=["GET"])
def mobile_sessions_data():

    user = mobile_user_atual()

    if not user:
        session.clear()

        return jsonify(
            status="error",
            msg="Sessão inválida."
        ), 401

    # Esta lista é exclusivamente para sessões normais (login direto, Google, etc.).
    # As sessões criadas através de QR são apresentadas separadamente em /mobile/authorized.
    sessoes = UserSession.query.filter_by(
        user_id=user.id,
        active=True
    ).filter(
        ~UserSession.platform.ilike("%QR%")
    ).order_by(
        UserSession.id.desc()
    ).all()

    resultado = []

    token_atual = session.get("session_token")

    for s in sessoes:

        resultado.append({
            "id": s.id,
            "platform": s.platform or "Dispositivo desconhecido",
            "location": s.location or "Desconhecida",
            "ip": s.ip_address or "Desconhecido",
            "created_at": str(
                getattr(s, "created_at", "Desconhecida")
            ),
            "atual": s.session_token == token_atual
        })

    return jsonify(
        status="ok",
        sessoes=resultado
    ), 200


# =====================================================
# SESSÕES MOBILE - REVOGAR
# =====================================================

@app.route(
    "/mobile/sessions/<int:sessao_id>/revoke",
    methods=["POST"]
)
def mobile_sessions_revoke(sessao_id):

    user = mobile_user_atual()

    if not user:
        session.clear()

        return jsonify(
            status="error",
            msg="Sessão inválida."
        ), 401

    sessao_db = UserSession.query.filter_by(
        id=sessao_id,
        user_id=user.id,
        active=True
    ).first()

    if not sessao_db:
        return jsonify(
            status="error",
            msg="Sessão não encontrada."
        ), 404

    try:

        sessao_db.active = False

        if hasattr(sessao_db, "terminated_at"):
            sessao_db.terminated_at = datetime.utcnow()

        era_atual = (
            sessao_db.session_token ==
            session.get("session_token")
        )

        db.session.commit()

        if era_atual:
            session.clear()

        return jsonify(
            status="ok",
            msg="Sessão terminada."
        ), 200

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro ao terminar sessão."
        )

        return jsonify(
            status="error",
            msg="Não foi possível terminar a sessão."
        ), 500


# =====================================================
# APAGAR PUBLICAÇÃO MOBILE
# =====================================================

@app.route(
    "/mobile/posts/<post_id>/delete",
    methods=["POST"]
)
def mobile_delete_post(post_id):
    user = mobile_user_atual()

    if not user:
        session.clear()
        return jsonify(status="error", msg="Sessão inválida."), 401

    post = db.session.get(Post, post_id)
    if not post:
        return jsonify(status="error", msg="Publicação não encontrada."), 404

    if str(post.autor_id) != str(user.id):
        return jsonify(
            status="error",
            msg="Não tens permissão para apagar esta publicação."
        ), 403

    try:
        # Usa a rotina partilhada com o site web. Elimina primeiro todos
        # os registos dependentes, incluindo post_images, antes do post.
        _apagar_publicacao_completa(post, user.id)
        return jsonify(status="ok", msg="Publicação apagada."), 200

    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao apagar publicação mobile.")
        return jsonify(
            status="error",
            msg="Não foi possível apagar a publicação."
        ), 500


# =====================================================
# ENTRADAS AUTORIZADAS POR QR
# =====================================================

@app.route("/mobile/authorized", methods=["GET"])
def mobile_authorized():

    user = mobile_user_atual()

    if not user:
        session.clear()
        return redirect("/mobile")

    html_qr = """
    <!DOCTYPE html>
    <html lang="pt">

    <head>

        <meta charset="UTF-8">

        <meta name="viewport"
              content="width=device-width, initial-scale=1">

        <meta name="theme-color" content="#080d18">

        <title>AERON | Entradas QR</title>

        <style>

            * {
                box-sizing: border-box;
                font-family: Arial, sans-serif;
            }

            body {
                margin: 0;
                background: #080d18;
                color: white;
            }

            header {
                padding: 18px;
                background: #101827;
                border-bottom: 1px solid #263247;
                color: #d4af37;
                font-size: 22px;
                font-weight: bold;
                letter-spacing: 3px;
            }

            main {
                max-width: 650px;
                margin: auto;
                padding: 22px 15px;
            }

            .back {
                color: #d4af37;
                text-decoration: none;
                font-size: 13px;
            }

            h1 {
                font-size: 21px;
                margin-top: 25px;
            }

            .description {
                color: #94a3b8;
                font-size: 13px;
                line-height: 1.7;
                margin-bottom: 22px;
            }

            .card {
                background: #111827;
                border: 1px solid #263247;
                border-radius: 14px;
                padding: 17px;
                margin-bottom: 13px;
            }

            .info {
                color: #94a3b8;
                font-size: 12px;
                line-height: 1.8;
                margin-top: 10px;
                overflow-wrap: anywhere;
            }

            button {
                margin-top: 14px;
                padding: 11px 14px;
                background: #3b1720;
                color: #fca5a5;
                border: 1px solid #7f1d1d;
                border-radius: 9px;
                cursor: pointer;
            }

            .empty {
                background: #111827;
                border-radius: 13px;
                padding: 25px;
                text-align: center;
                color: #94a3b8;
            }

        </style>

    </head>

    <body>

        <header>AERON</header>

        <main>

            <a class="back" id="back-aeron" href="/mobile/home">
                ← Voltar à AERON
            </a>

            <h1>Entradas autorizadas por QR</h1>

            <p class="description">
                Consulta os computadores que entraram na tua conta
                através de um código QR. Podes terminar as sessões
                que já não reconheces.
            </p>

            <div id="sessions">
                <div class="empty">A carregar sessões...</div>
            </div>

        </main>

        <script>

            async function carregarSessoes() {

                const container = document.getElementById("sessions");

                try {

                    const response = await fetch(
                        "/mobile/authorized/data",
                        {credentials: "same-origin"}
                    );

                    const data = await response.json();

                    if (!response.ok) {
                        container.textContent =
                            data.msg || "Erro ao carregar sessões.";
                        return;
                    }

                    container.innerHTML = "";

                    if (!data.sessoes || !data.sessoes.length) {

                        container.innerHTML =
                            '<div class="empty">Não existem entradas QR ativas.</div>';

                        return;
                    }

                    data.sessoes.forEach(s => {

                        const card = document.createElement("div");

                        card.className = "card";

                        const title = document.createElement("strong");

                        title.textContent = "💻 " + s.platform;

                        const info = document.createElement("div");

                        info.className = "info";

                        info.textContent =
                            "Localização: " + s.location +
                            " | IP: " + s.ip +
                            " | Entrada: " + s.created_at;

                        const button = document.createElement("button");

                        button.textContent = "Terminar esta sessão";

                        button.onclick = async function() {

                            if (!confirm("Terminar esta sessão?")) return;

                            const result = await fetch(
                                "/mobile/authorized/" + s.id + "/revoke",
                                {
                                    method: "POST",
                                    credentials: "same-origin"
                                }
                            );

                            const resposta = await result.json();

                            if (!result.ok) {
                                alert(resposta.msg || "Erro.");
                                return;
                            }

                            carregarSessoes();
                        };

                        card.appendChild(title);
                        card.appendChild(info);
                        card.appendChild(button);

                        container.appendChild(card);
                    });

                } catch (error) {

                    container.textContent = "Erro de ligação.";
                }
            }

            // Se a página foi aberta a partir do site de PC, regressa ao PC.
            if (new URLSearchParams(window.location.search).get("layout") === "desktop") {
                document.getElementById("back-aeron").href = "/desktop/home";
            }

            carregarSessoes();

        </script>

    </body>
    </html>
    """

    response = app.make_response(
        render_template_string(html_qr)
    )

    response.headers["Cache-Control"] = "no-store"

    return response


# =====================================================
# LISTAR SESSÕES QR
# =====================================================

@app.route("/mobile/authorized/data", methods=["GET"])
def mobile_authorized_data():

    user = mobile_user_atual()

    if not user:
        session.clear()

        return jsonify(
            status="error",
            msg="Sessão inválida."
        ), 401

    sessoes = UserSession.query.filter_by(
        user_id=user.id,
        active=True
    ).filter(
        UserSession.platform.ilike("%Desktop%")
    ).filter(
        UserSession.platform.ilike("%QR%")
    ).order_by(
        UserSession.id.desc()
    ).all()

    resultado = []

    for s in sessoes:

        resultado.append({
            "id": s.id,
            "platform": s.platform or "AERON Desktop - QR",
            "location": s.location or "Desconhecida",
            "ip": s.ip_address or "Desconhecido",
            "created_at": str(
                getattr(s, "created_at", "Desconhecida")
            )
        })

    return jsonify(
        status="ok",
        sessoes=resultado
    ), 200


# =====================================================
# REVOGAR SESSÃO QR
# =====================================================

@app.route(
    "/mobile/authorized/<int:sessao_id>/revoke",
    methods=["POST"]
)
def mobile_authorized_revoke(sessao_id):

    user = mobile_user_atual()

    if not user:
        session.clear()

        return jsonify(
            status="error",
            msg="Sessão inválida."
        ), 401

    sessao_db = UserSession.query.filter_by(
        id=sessao_id,
        user_id=user.id,
        active=True
    ).first()

    if not sessao_db:
        return jsonify(
            status="error",
            msg="Sessão não encontrada ou já terminada."
        ), 404

    plataforma = sessao_db.platform or ""

    if "Desktop" not in plataforma or "QR" not in plataforma:
        return jsonify(
            status="error",
            msg="Esta não é uma sessão de computador autorizada por QR."
        ), 403

    try:

        sessao_db.active = False

        if hasattr(sessao_db, "terminated_at"):
            sessao_db.terminated_at = datetime.utcnow()

        db.session.commit()

        return jsonify(
            status="ok",
            msg="Sessão QR terminada com sucesso."
        ), 200

    except Exception:

        db.session.rollback()

        app.logger.exception(
            "Erro ao revogar sessão QR."
        )

        return jsonify(
            status="error",
            msg="Não foi possível terminar a sessão."
        ), 500


# =====================================================
#                 SUPORTE DO UTILIZADOR
# =====================================================


@app.route("/suporte")
def user_tickets():

    session_user_id = session.get("user_id")
    if not session_user_id:
        return redirect("/mobile")
    user_id = int(session_user_id)
    requested_user_id = request.args.get("user_id")
    if requested_user_id and str(requested_user_id) != str(user_id):
        return "Não tens autorização para consultar estes tickets.", 403
    if requested_user_id:
        return redirect("/suporte")

    user = db.session.get(User, user_id)
    if not user:
        return f"""
        <!DOCTYPE html>
        <html lang="pt">
        <head>
        <meta charset="UTF-8">
        <meta name="viewport" content="width=device-width, initial-scale=1.0">
        <title>AERON - Erro</title>
        <style>
        * {{ margin:0; padding:0; box-sizing:border-box; }}
        body {{
            height:100vh;
            display:flex;
            justify-content:center;
            align-items:center;
            font-family:"Segoe UI",sans-serif;
            background:linear-gradient(135deg, #020617 0%, #0f172a 35%, #1e3a8a 70%, #3b82f6 100%);
        }}
        .card {{
            width:700px; max-width:90%;
            background:rgba(15,23,42,.92);
            border:1px solid rgba(239,68,68,.25); /* Vermelho suave para erro */
            border-radius:24px; padding:60px; text-align:center;
            backdrop-filter:blur(12px);
            box-shadow:0 0 60px rgba(239,68,68,.15);
        }}
        .logo {{ width:180px; max-width:80%; margin-bottom:25px; }}
        .icon {{ font-size:72px; margin-bottom:15px; }}
        h1 {{ color:white; margin-bottom:20px; font-size:36px; }}
        p {{ color:#cbd5e1; font-size:18px; line-height:1.8; }}
        .msg {{ margin-top:15px; color:#f87171; font-weight:bold; }}
        </style>
        </head>
        <body>
        <div class="card">
            <img src="https://recuperar-conta-app-uza0.onrender.com/static/LOGO/AERON.png" class="logo" alt="AERON">
            <div class="icon">❌</div>
            <h1>Utilizador não encontrado</h1>
            <p>Não foi possível associar este pedido de suporte a uma conta ativa.</p>
            <p class="msg">Por favor, verifica os teus dados de acesso e tenta novamente.</p>
        </div>
        </body>
        </html>
        """, 404

    tickets = Ticket.query.filter_by(user_id=user_id).order_by(Ticket.id.desc()).all()

    def card(t):
        status_color = "#22c55e" if t.status == "open" else "#ef4444"

        return f"""
        <div style="background:#111827;padding:12px;margin-bottom:10px;border-radius:10px;">
            <p><b>Ticket #{t.id}</b></p>
            <p>Status: <span style="color:{status_color}">{t.status.upper()}</span></p>

            <a href="/ticket/{t.id}"
               style="display:inline-block;margin-top:8px;padding:8px 12px;background:#2563eb;color:white;border-radius:8px;text-decoration:none;">
               Abrir
            </a>
        </div>
        """

    html = "".join(card(t) for t in tickets)

    return f"""
    <html>
    <body style="background:#0f172a;color:white;font-family:Arial;">

    <div style="max-width:700px;margin:auto;margin-top:40px;">

        <h2>🎫 Os teus tickets</h2>

        <a href="/suporte/new"
           style="display:inline-block;margin-bottom:15px;padding:10px 12px;background:#22c55e;color:black;border-radius:8px;text-decoration:none;">
           + Criar novo ticket
        </a>

        {html if html else "<p>Sem tickets ainda</p>"}

    </div>

    </body>
    </html>
    """
    
@app.route("/suporte/new", methods=["GET", "POST"])
def create_user_ticket():

    session_user_id = session.get("user_id")
    if not session_user_id:
        return redirect("/mobile")
    user_id = int(session_user_id)
    requested_user_id = request.args.get("user_id")
    if requested_user_id and str(requested_user_id) != str(user_id):
        return "Não tens autorização para criar tickets nesta conta.", 403
    if requested_user_id and request.method == "GET":
        return redirect("/suporte/new")

    user = db.session.get(User, user_id)

    # Reutiliza o estilo se o user_id for inválido aqui também
    if not user:
        return f"""
        <!DOCTYPE html>
        <html lang="pt">
        <head>
        <meta charset="UTF-8">
        <meta name="viewport" content="width=device-width, initial-scale=1.0">
        <title>AERON - Erro</title>
        <style>
        * {{ margin:0; padding:0; box-sizing:border-box; }}
        body {{
            height:100vh; display:flex; justify-content:center; align-items:center;
            font-family:"Segoe UI",sans-serif;
            background:linear-gradient(135deg, #020617 0%, #0f172a 35%, #1e3a8a 70%, #3b82f6 100%);
        }}
        .card {{
            width:700px; max-width:90%; background:rgba(15,23,42,.92);
            border:1px solid rgba(239,68,68,.25); border-radius:24px; padding:60px; text-align:center;
            backdrop-filter:blur(12px); box-shadow:0 0 60px rgba(239,68,68,.15);
        }}
        .logo {{ width:180px; max-width:80%; margin-bottom:25px; }}
        .icon {{ font-size:72px; margin-bottom:15px; }}
        h1 {{ color:white; margin-bottom:20px; font-size:36px; }}
        p {{ color:#cbd5e1; font-size:18px; line-height:1.8; }}
        .msg {{ margin-top:15px; color:#f87171; font-weight:bold; }}
        </style>
        </head>
        <body>
        <div class="card">
            <img src="https://recuperar-conta-app-uza0.onrender.com/static/LOGO/AERON.png" class="logo" alt="AERON">
            <div class="icon">❌</div>
            <h1>Utilizador não encontrado</h1>
            <p>O ID de utilizador fornecido é inválido.</p>
            <p class="msg">Acede ao suporte através da tua aplicação oficial.</p>
        </div>
        </body>
        </html>
        """, 404

    # 🔥 ERRO ESTILIZADO SE FOR ADMINISTRADOR A TENTAR CRIAR TICKET
    if user.role == "admin":
        return f"""
        <!DOCTYPE html>
        <html lang="pt">
        <head>
        <meta charset="UTF-8">
        <meta name="viewport" content="width=device-width, initial-scale=1.0">
        <title>AERON - Permissão Negada</title>
        <style>
        * {{ margin:0; padding:0; box-sizing:border-box; }}
        body {{
            height:100vh; display:flex; justify-content:center; align-items:center;
            font-family:"Segoe UI",sans-serif;
            background:linear-gradient(135deg, #020617 0%, #0f172a 35%, #1e3a8a 70%, #3b82f6 100%);
        }}
        .card {{
            width:700px; max-width:90%; background:rgba(15,23,42,.92);
            border:1px solid rgba(245,158,11,.25); /* Laranja de aviso */
            border-radius:24px; padding:60px; text-align:center;
            backdrop-filter:blur(12px); box-shadow:0 0 60px rgba(245,158,11,.15);
        }}
        .logo {{ width:180px; max-width:80%; margin-bottom:25px; }}
        .icon {{ font-size:72px; margin-bottom:15px; }}
        h1 {{ color:white; margin-bottom:20px; font-size:36px; }}
        p {{ color:#cbd5e1; font-size:18px; line-height:1.8; }}
        .msg {{ margin-top:15px; color:#fbbf24; font-weight:bold; }}
        </style>
        </head>
        <body>
        <div class="card">
            <img src="https://recuperar-conta-app-uza0.onrender.com/static/LOGO/AERON.png" class="logo" alt="AERON">
            <div class="icon">⚠️</div>
            <h1>Acesso Restrito</h1>
            <p>Os administradores não possuem permissão para abrir novos tickets de suporte.</p>
            <p class="msg">Utiliza o Painel de Controlo para gerir os pedidos existentes.</p>
        </div>
        </body>
        </html>
        """, 403

    if request.method == "POST":

        title = request.form.get("title")
        priority = request.form.get("priority")
        message = request.form.get("message")

        ticket = Ticket(
            user_id=user_id,
            title=title,
            priority=priority,
            status="open"
        )

        db.session.add(ticket)
        db.session.commit()

        msg = TicketMessage(
            ticket_id=ticket.id,
            sender="user",
            message=message
        )

        db.session.add(msg)
        db.session.commit()

        return redirect(f"/suporte/sucesso/{ticket.id}")

    return f"""
    <html>
    <body style="background:#0f172a;color:white;font-family:Arial;">
    <div style="max-width:600px;margin:auto;margin-top:60px;">
        <h2>🆘 Criar Ticket</h2>
        <form method="POST">
            <input name="title" placeholder="Assunto do Ticket" required style="width:100%;padding:10px;margin-bottom:10px;border-radius:8px;">
            <select name="priority" style="width:100%;padding:10px;margin-bottom:10px;border-radius:8px;">
                <option value="urgent">🔴 Urgente</option>
                <option value="high">🟠 Alta</option>
                <option value="normal" selected>🟡 Normal</option>
                <option value="low">🟢 Baixa</option>
            </select>
            <textarea name="message" required placeholder="Descreve o problema..." style="width:100%;height:120px;padding:10px;border-radius:8px;"></textarea>
            <button style="width:100%;margin-top:10px;padding:12px; background:#22c55e;color:black;border:none;border-radius:8px;font-weight:bold;">
                🎫 Enviar Ticket
            </button>
        </form>
        <a href="/suporte" style="display:block;margin-top:15px;text-align:center;color:white;">Voltar</a>
    </div>
    </body>
    </html>
    """

@app.route("/suporte/sucesso/<int:ticket_id>")
def ticket_success(ticket_id):

    current_user_id = session.get("user_id")
    if not current_user_id:
        return redirect("/mobile")
    ticket = db.session.get(Ticket, ticket_id)
    if not ticket:
        return "Ticket não encontrado.", 404
    current_user = db.session.get(User, int(current_user_id))
    if not current_user or (ticket.user_id != current_user.id and not _aeron_is_admin(current_user)):
        return "Não tens autorização para consultar este ticket.", 403

    return f"""
    <html>
    <body style="background:#0f172a;color:white;font-family:Arial;display:flex;justify-content:center;align-items:center;height:100vh;">

        <div style="text-align:center;background:#111827;padding:30px;border-radius:12px;width:420px;">

            <h2>✔ Ticket enviado com sucesso!</h2>

            <p>Deseja ver as atualizações do seu ticket?</p>

            <a href="/ticket/{ticket_id}"
               style="display:block;margin-top:15px;padding:10px;background:#22c55e;color:black;border-radius:8px;text-decoration:none;">
               🔎 Abrir Ticket
            </a>

            <a href="/suporte"
               style="display:block;margin-top:10px;color:white;">
               ← Voltar
            </a>

        </div>

    </body>
    </html>
    """


# =========================================================
#       AERON ADMIN - ABRIR E GERIR TICKET
#       URL: /admin/ticket/<ticket_id>
# =========================================================

@app.route("/admin/ticket/<int:ticket_id>", methods=["GET"])
def open_ticket(ticket_id):

    from markupsafe import escape

    # -----------------------------------------------------
    # 1. VERIFICAR ADMINISTRADOR
    # -----------------------------------------------------

    admin_id = session.get("admin_ticket_id")

    if not admin_id or not is_admin(admin_id):
        return redirect("/admin/tickets/login")

    # -----------------------------------------------------
    # 2. PROCURAR TICKET
    # -----------------------------------------------------

    ticket = Ticket.query.get(ticket_id)

    if not ticket:
        return "Ticket não encontrado.", 404

    # -----------------------------------------------------
    # 3. PROCURAR UTILIZADOR
    # -----------------------------------------------------

    user = db.session.get(User, ticket.user_id)

    if not user:
        username = "Utilizador eliminado"
        email = "Não disponível"
    else:
        username = getattr(user, "username", "Não disponível")
        email = getattr(user, "email", "Não disponível")

    # -----------------------------------------------------
    # 4. ATRIBUIR TICKET AO ADMIN
    # -----------------------------------------------------

    if hasattr(ticket, "admin_id") and not ticket.admin_id:

        ticket.admin_id = admin_id
        db.session.commit()

    ticket_admin_id = getattr(ticket, "admin_id", None)

    admin = (
        db.session.get(User, ticket_admin_id)
        if ticket_admin_id else None
    )

    admin_username = (
        getattr(admin, "username", "Administrador")
        if admin else "Ainda não atribuído"
    )

    # -----------------------------------------------------
    # 5. OBTER MENSAGENS
    # -----------------------------------------------------

    messages = (
        TicketMessage.query
        .filter_by(ticket_id=ticket.id)
        .order_by(TicketMessage.id.asc())
        .all()
    )

    html_msgs = ""

    for m in messages:

        is_admin_message = str(m.sender).lower() == "admin"

        sender_name = (
            admin_username if is_admin_message else username
        )

        bubble = "#172554" if is_admin_message else "#1e293b"
        border = "#60a5fa" if is_admin_message else "#22c55e"

        html_msgs += f"""
        <div style="
            display:flex;
            justify-content:{'flex-end' if is_admin_message else 'flex-start'};
            margin-bottom:15px;
        ">

            <div style="
                max-width:80%;
                padding:13px 16px;
                background:{bubble};
                border-left:4px solid {border};
                border-radius:12px;
                overflow-wrap:anywhere;
            ">

                <div style="
                    color:{border};
                    font-size:12px;
                    font-weight:bold;
                    margin-bottom:7px;
                ">
                    {escape(str(sender_name))}
                </div>

                <div style="
                    color:white;
                    white-space:pre-wrap;
                    line-height:1.6;
                    font-size:14px;
                ">{escape(str(m.message or ""))}</div>

            </div>
        </div>
        """

    # -----------------------------------------------------
    # 6. ESTADO DO TICKET
    # -----------------------------------------------------

    is_closed = str(ticket.status).lower() in (
        "closed", "fechado", "fechada", "resolvido", "resolvida"
    )

    close_pending = getattr(ticket, "close_pending", False)

    status_text = "FECHADO" if is_closed else "ABERTO"
    status_color = "#ef4444" if is_closed else "#22c55e"

    # -----------------------------------------------------
    # 7. DADOS OPCIONAIS DO UTILIZADOR
    # -----------------------------------------------------

    def user_value(field, fallback="-"):

        if not user:
            return fallback

        value = getattr(user, field, fallback)

        if value is None or value == "":
            return fallback

        return escape(str(value))

    # -----------------------------------------------------
    # 8. CONSTRUIR PÁGINA
    # -----------------------------------------------------

    html = f"""
    <!DOCTYPE html>
    <html lang="pt">

    <head>

        <meta charset="UTF-8">

        <meta name="viewport"
              content="width=device-width, initial-scale=1">

        <title>AERON | Ticket #{ticket.id}</title>

        <style>

            * {{
                box-sizing:border-box;
            }}

            body {{
                margin:0;
                background:#080d18;
                color:white;
                font-family:Arial,sans-serif;
            }}

            .layout {{
                display:flex;
                min-height:100vh;
            }}

            .sidebar {{
                width:320px;
                flex-shrink:0;
                background:#111827;
                padding:23px;
                border-right:1px solid #26354d;
                overflow-y:auto;
            }}

            .brand {{
                color:#facc15;
                font-size:13px;
                font-weight:bold;
                letter-spacing:3px;
                margin-bottom:25px;
            }}

            .sidebar h2 {{
                font-size:21px;
                margin-bottom:20px;
            }}

            .info {{
                padding:12px;
                margin:10px 0;
                background:#0b1424;
                border:1px solid #26354d;
                border-radius:9px;
                overflow-wrap:anywhere;
            }}

            .info span {{
                display:block;
                color:#94a3b8;
                font-size:11px;
                margin-bottom:5px;
            }}

            .info strong {{
                font-size:13px;
            }}

            .status {{
                color:{status_color};
            }}

            .button {{
                display:block;
                width:100%;
                padding:12px;
                margin-top:12px;
                border:0;
                border-radius:9px;
                text-align:center;
                text-decoration:none;
                font-weight:bold;
                cursor:pointer;
                font-size:13px;
            }}

            .blue {{
                background:#2563eb;
                color:white;
            }}

            .green {{
                background:#22c55e;
                color:#020617;
            }}

            .red {{
                background:#dc2626;
                color:white;
            }}

            .gray {{
                background:#334155;
                color:white;
            }}

            .chat-area {{
                flex:1;
                min-width:0;
                display:flex;
                flex-direction:column;
                min-height:100vh;
            }}

            .chat-header {{
                padding:20px;
                background:#111827;
                border-bottom:1px solid #26354d;
            }}

            .chat-header h2 {{
                margin:0;
                font-size:19px;
            }}

            .chat-header p {{
                margin:5px 0 0;
                color:#94a3b8;
                font-size:12px;
            }}

            #chat {{
                flex:1;
                min-height:300px;
                overflow-y:auto;
                padding:22px;
            }}

            .reply {{
                padding:18px;
                background:#111827;
                border-top:1px solid #26354d;
            }}

            textarea {{
                width:100%;
                height:100px;
                resize:vertical;
                padding:13px;
                border-radius:9px;
                background:#0b1424;
                color:white;
                border:1px solid #334155;
                outline:none;
                font-family:Arial;
                font-size:14px;
            }}

            textarea:focus {{
                border-color:#3b82f6;
            }}

            .closed {{
                padding:20px;
                text-align:center;
                background:#451a1a;
                color:#fecaca;
                font-weight:bold;
            }}

            @media(max-width:750px) {{

                .layout {{
                    flex-direction:column;
                }}

                .sidebar {{
                    width:100%;
                    border-right:0;
                    border-bottom:1px solid #26354d;
                }}

                .chat-area {{
                    min-height:600px;
                }}

            }}

        </style>

    </head>

    <body>

        <div class="layout">

            <aside class="sidebar">

                <div class="brand">AERON SUPPORT</div>

                <h2>🎫 Ticket #{ticket.id}</h2>

                <div class="info">
                    <span>ASSUNTO</span>
                    <strong>{escape(str(ticket.title or "Sem assunto"))}</strong>
                </div>

                <div class="info">
                    <span>PRIORIDADE</span>
                    <strong>{escape(str(ticket.priority or "Normal")).upper()}</strong>
                </div>

                <div class="info">
                    <span>ESTADO</span>
                    <strong class="status">{status_text}</strong>
                </div>

                <div class="info">
                    <span>PEDIDO DE FECHO</span>
                    <strong>{"SIM" if close_pending else "NÃO"}</strong>
                </div>

                <hr style="border-color:#26354d;margin:22px 0;">

                <h3>👤 Utilizador</h3>

                <div class="info">
                    <span>ID</span>
                    <strong>{ticket.user_id}</strong>
                </div>

                <div class="info">
                    <span>USERNAME</span>
                    <strong>{escape(str(username))}</strong>
                </div>

                <div class="info">
                    <span>EMAIL</span>
                    <strong>{escape(str(email))}</strong>
                </div>

                <div class="info">
                    <span>EMAIL DE RECUPERAÇÃO</span>
                    <strong>{user_value("email_recuperacao")}</strong>
                </div>

                <div class="info">
                    <span>MOEDAS</span>
                    <strong>{user_value("moedas", "0")}</strong>
                </div>

                <div class="info">
                    <span>ROLE</span>
                    <strong>{user_value("role")}</strong>
                </div>

                <div class="info">
                    <span>BANIDO</span>
                    <strong>{user_value("banido", "Não disponível")}</strong>
                </div>

                <div class="info">
                    <span>BLOQUEADO</span>
                    <strong>{user_value("bloqueado", "Não disponível")}</strong>
                </div>

                <div class="info">
                    <span>CONTA ATIVA</span>
                    <strong>{user_value("ativo", "Não disponível")}</strong>
                </div>

                <a class="button blue"
                   href="/admin/user/{ticket.user_id}/edit">
                    ⚙ Editar utilizador
                </a>

                <hr style="border-color:#26354d;margin:22px 0;">

                <h3>🛡️ Administrador</h3>

                <div class="info">
                    <span>ID</span>
                    <strong>{escape(str(ticket_admin_id or "-"))}</strong>
                </div>

                <div class="info">
                    <span>USERNAME</span>
                    <strong>{escape(str(admin_username))}</strong>
                </div>

                <a class="button gray"
                   href="/admin/tickets">
                    ← Voltar aos tickets
                </a>

                {"".join([])}

                <p style="color:#94a3b8;font-size:12px">O fecho e a confirmação são efetuados pelo utilizador na sua área de suporte.</p>

                {"<form method='POST' action='/ticket/" + str(ticket.id) + "/reopen'><button class='button green' type='submit'>🔓 Reabrir ticket</button></form>" if is_closed else ""}

            </aside>

            <main class="chat-area">

                <header class="chat-header">

                    <h2>💬 Conversa do ticket</h2>

                    <p>
                        Ticket #{ticket.id} ·
                        @{escape(str(username))}
                    </p>

                </header>

                <div id="chat">

                    {html_msgs if html_msgs else
                    '<p style="color:#94a3b8;text-align:center;">Ainda não existem mensagens.</p>'}

                </div>

                {"<div class='reply'><form id='form-resposta'><textarea id='message-text' maxlength='5000' required placeholder='Escreve uma resposta ao utilizador...'></textarea><button class='button blue' type='submit'>📨 Responder como administrador</button></form></div>" if not is_closed else
                '<div class="closed">🔒 Este ticket encontra-se fechado.</div>'}

            </main>

        </div>

        <script>

            const ticketId = {ticket.id};

            function atualizarChat() {{

                fetch("/ticket/" + ticketId + "/messages")
                    .then(response => {{
                        if (!response.ok) throw new Error("Erro ao carregar mensagens");
                        return response.text();
                    }})
                    .then(html => {{

                        const chat = document.getElementById("chat");

                        const estavaNoFundo =
                            chat.scrollTop + chat.clientHeight >= chat.scrollHeight - 60;

                        chat.innerHTML = html;

                        if (estavaNoFundo) {{
                            chat.scrollTop = chat.scrollHeight;
                        }}

                    }})
                    .catch(error => console.error(error));

            }}

            const form = document.getElementById("form-resposta");

            if (form) {{

                form.addEventListener("submit", function(event) {{

                    event.preventDefault();

                    const input = document.getElementById("message-text");
                    const message = input.value.trim();

                    if (!message) return;

                    const button = form.querySelector("button");
                    button.disabled = true;

                    fetch("/ticket/" + ticketId + "/reply", {{

                        method: "POST",

                        headers: {{
                            "Content-Type": "application/json"
                        }},

                        body: JSON.stringify({{
                            message: message,
                            sender: "admin"
                        }})

                    }})

                    .then(response => response.json())

                    .then(data => {{

                        if (data.status === "ok") {{

                            input.value = "";
                            atualizarChat();

                        }} else {{

                            alert(data.error || "Não foi possível enviar a mensagem.");

                        }}

                    }})

                    .catch(error => {{

                        console.error(error);
                        alert("Erro ao comunicar com o servidor.");

                    }})

                    .finally(() => {{
                        button.disabled = false;
                    }});

                }});

            }}

            window.addEventListener("load", function() {{

                const chat = document.getElementById("chat");
                chat.scrollTop = chat.scrollHeight;

            }});

            setInterval(atualizarChat, 3000);

        </script>

    </body>
    </html>
    """

    return html


# =====================================================
#          AVALIAR ATENDIMENTO DO TICKET
# =====================================================

# Implementação antiga mantida como referência interna; não é registada como rota.
def _rate_ticket_legacy(ticket_id):

    # Obter utilizador autenticado
    user_id = session.get("user_id")

    if not user_id:
        return "Sessão não encontrada. Inicia sessão novamente.", 401

    # Procurar ticket
    ticket = Ticket.query.get(ticket_id)

    if not ticket:
        return "Ticket não encontrado.", 404

    # Confirmar que o ticket pertence ao utilizador
    if ticket.user_id != user_id:
        return "Não tens autorização para avaliar este ticket.", 403

    # Obter classificação
    try:
        rating = int(request.form.get("rating", 0))
    except (ValueError, TypeError):
        return "Avaliação inválida.", 400

    # Validar classificação
    if rating < 1 or rating > 5:
        return "A avaliação deve estar entre 1 e 5 estrelas.", 400

    # Impedir avaliações repetidas
    if ticket.rating is not None:
        return """
        <h2>Este ticket já foi avaliado.</h2>
        <a href="/suporte">Voltar aos meus tickets</a>
        """.format(ticket.user_id)

    # Guardar avaliação
    try:
        ticket.rating = rating
        ticket.updated_at = datetime.utcnow()

        db.session.commit()

        return """
        <!DOCTYPE html>
        <html lang="pt">
        <head>
            <meta charset="UTF-8">
            <meta name="viewport" content="width=device-width, initial-scale=1">
            <title>Avaliação submetida - AERON</title>
        </head>
        <body style="
            margin:0;
            background:#020617;
            color:white;
            font-family:Arial,sans-serif;
            display:flex;
            justify-content:center;
            align-items:center;
            min-height:100vh;
            text-align:center;
        ">
            <div style="
                background:#111827;
                padding:40px;
                border-radius:16px;
                border:1px solid #334155;
                max-width:400px;
                width:85%;
            ">
                <div style="font-size:50px;">⭐</div>
                <h2 style="color:#22c55e;">Avaliação submetida!</h2>
                <p style="color:#94a3b8;">
                    Obrigado por avaliares o atendimento da AERON.
                </p>
                <p style="font-size:25px;">{}</p>
                <a href="/suporte" style="
                    display:inline-block;
                    margin-top:15px;
                    padding:12px 22px;
                    background:#22c55e;
                    color:#020617;
                    text-decoration:none;
                    border-radius:8px;
                    font-weight:bold;
                ">Voltar aos meus tickets</a>
            </div>
        </body>
        </html>
        """.format("⭐" * rating, ticket.user_id)

    except Exception as e:
        db.session.rollback()
        print("ERRO AO SUBMETER AVALIAÇÃO:", str(e))
        return "Ocorreu um erro ao guardar a avaliação.", 500

# =====================================================================
# AERON SECURITY PATCH — server-side authorization and official routing
# =====================================================================
from functools import wraps as _aeron_wraps
from flask import abort as _aeron_abort

def _aeron_current_user():
    # A sessão de administração de tickets usa admin_ticket_id no fluxo legado.
    uid = session.get("user_id") or session.get("admin_ticket_id")
    if not uid:
        return None
    try:
        user = db.session.get(User, int(uid))
    except (TypeError, ValueError):
        return None
    if not user:
        return None
    if (getattr(user, "apagado", False) or getattr(user, "banido", False)
            or getattr(user, "bloqueado", False)
            or not getattr(user, "ativo", True)
            or getattr(user, "desativado_em", None) is not None):
        return None
    return user

def _aeron_is_admin(user):
    # Compatibilidade com o primeiro administrador legado e com a role admin.
    return bool(user and (getattr(user, "role", None) == "admin" or user.id == 1))

def _aeron_ticket_access(ticket_id, user):
    ticket = db.session.get(Ticket, ticket_id)
    if not ticket:
        return False, None
    return bool(_aeron_is_admin(user) or ticket.user_id == user.id), ticket

@app.before_request
def _aeron_enforce_authorization():
    path = request.path or ""
    user = _aeron_current_user()

    # Páginas e APIs administrativas: não basta esconder os botões no frontend.
    if path.startswith("/admin/") or path == "/admin":
        if path == "/admin/tickets/login":
            return None
        if not _aeron_is_admin(user):
            if request.is_json or path.startswith("/admin/"):
                return jsonify(status="error", error="Acesso reservado a administradores."), 403
            return redirect("/mobile" if not user else "/mobile/home")

    # Todas as operações de ticket são verificadas contra o proprietário.
    # Administradores podem consultar e responder a qualquer ticket.
    match = re.match(r"^/ticket/([0-9]+)(?:/|$)", path)
    if match:
        if not user:
            return jsonify(status="error", error="Inicia sessão para continuar."), 401
        allowed, ticket = _aeron_ticket_access(int(match.group(1)), user)
        if ticket is None:
            return jsonify(status="error", error="Ticket não encontrado."), 404
        if not allowed:
            return jsonify(status="error", error="Não tens acesso a este ticket."), 403

        # O cliente nunca pode escolher fazer-se passar por administrador.
        if request.method == "POST":
            data = request.get_json(silent=True) or {}
            sender = (data.get("sender") or request.form.get("sender") or "user").lower()
            if sender == "admin" and not _aeron_is_admin(user):
                return jsonify(status="error", error="Não podes enviar mensagens como administrador."), 403

    # As páginas /admin/ticket/<id> são exclusivamente administrativas.
    admin_ticket_match = re.match(r"^/admin/ticket/([0-9]+)(?:/|$)", path)
    if admin_ticket_match and not _aeron_is_admin(user):
        return jsonify(status="error", error="Acesso reservado a administradores."), 403

    # O suporte usa sempre a identidade da sessão; user_id na URL nunca concede acesso.
    if path in ("/suporte", "/suporte/new"):
        if not user:
            return redirect("/mobile")
        requested_id = request.args.get("user_id")
        if requested_id:
            try:
                requested_id = int(requested_id)
            except (TypeError, ValueError):
                return "ID inválido.", 400
            if requested_id != user.id and not _aeron_is_admin(user):
                return "Não tens autorização para consultar estes tickets.", 403

    success_match = re.match(r"^/suporte/sucesso/([0-9]+)$", path)
    if success_match:
        if not user:
            return redirect("/mobile")
        ticket = db.session.get(Ticket, int(success_match.group(1)))
        if not ticket:
            return "Ticket não encontrado.", 404
        if ticket.user_id != user.id and not _aeron_is_admin(user):
            return "Não tens autorização para consultar este ticket.", 403

# No-cache for authenticated pages; security headers for all responses.
@app.after_request
def _aeron_security_headers(response):
    response.headers.setdefault("X-Content-Type-Options", "nosniff")
    response.headers.setdefault("Referrer-Policy", "strict-origin-when-cross-origin")
    response.headers.setdefault("X-Frame-Options", "SAMEORIGIN")
    if session.get("user_id"):
        response.headers["Cache-Control"] = "no-store, private"
    return response

def _aeron_auto_user():
    """Utilizador ativo autenticado pela sessão Flask normal."""
    user = _aeron_current_user()
    return user


def _aeron_auto_json_error(message, status=400):
    return jsonify(status="error", error=message), status


def _aeron_auto_valid_url(value):
    value = str(value or "").strip()
    if not value:
        return None
    if len(value) > 1000 or not value.lower().startswith(("https://", "http://")):
        return None
    return value


def _aeron_auto_seed_clubs():
    defaults = [
        ("bmw", "Clube BMW", "Comunidade dedicada à BMW, aos seus modelos, motores e projetos."),
        ("honda", "Clube Honda", "Partilha de projetos, manutenção e cultura Honda."),
        ("jdm", "Clube JDM", "Cultura japonesa, tuning responsável e automóveis JDM."),
        ("muscle-cars", "Muscle Cars", "Clássicos e modernos muscle cars americanos."),
        ("off-road", "Off-road", "Todo-o-terreno, aventura, preparação e segurança."),
    ]
    for slug, name, description in defaults:
        if not AutoClub.query.filter_by(slug=slug).first():
            db.session.add(AutoClub(slug=slug, name=name, description=description, category="Automóvel", visibility="public"))
    try:
        db.session.commit()
    except Exception:
        db.session.rollback()
        app.logger.exception("Não foi possível inicializar os clubes AERON.")


def _aeron_club_member(club_id, user_id):
    return AutoClubMember.query.filter_by(club_id=club_id, user_id=user_id).first()


def _aeron_club_can_moderate(club_id, user):
    member = _aeron_club_member(club_id, user.id)
    club = db.session.get(AutoClub, club_id)
    return bool(club and (club.owner_id == user.id or (member and member.role in ("owner", "moderator")) or _aeron_is_admin(user)))


@app.route("/auto", methods=["GET"])
def aeron_auto_hub():
    user = _aeron_auto_user()
    if not user:
        return redirect("/desktop")
    _aeron_auto_seed_clubs()
    return render_template_string(r'''<!doctype html>
<html lang="pt"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="theme-color" content="#080d18"><link rel="icon" type="image/png" href="/static/LOGO/AERON.png"><title>AERON</title>
<style>
#aeron-splash{position:fixed;inset:0;z-index:3000;background:#050b14;display:flex;align-items:center;justify-content:center;animation:aeronSplashFade 3.1s ease forwards;pointer-events:none}#aeron-splash img{width:clamp(110px,18vw,220px);height:auto;opacity:0;transform:scale(.62);animation:aeronLogoIntro 2.8s ease forwards}@keyframes aeronLogoIntro{0%{opacity:0;transform:scale(.62)}18%{opacity:1;transform:scale(.82)}62%{opacity:1;transform:scale(1.38)}84%{opacity:.35;transform:scale(1.58)}100%{opacity:0;transform:scale(1.72)}}@keyframes aeronSplashFade{0%,78%{opacity:1}100%{opacity:0;visibility:hidden}}body.aeron-loading{overflow:hidden}
*{box-sizing:border-box}body{margin:0;background:radial-gradient(circle at 80% 0,#17365e,#080d18 55%);color:#edf4ff;font-family:Arial,sans-serif;min-height:100vh}.wrap{max-width:1250px;margin:auto;padding:22px}.top{display:flex;align-items:center;justify-content:space-between;gap:15px;flex-wrap:wrap}.brand{display:flex;align-items:center;gap:12px}.brand img{width:54px;height:54px;object-fit:contain}.brand h1{margin:0;font-size:25px;letter-spacing:2px}.muted{color:#9eafc7}.back,.btn{border:1px solid #36547a;background:#132844;color:#e8f2ff;padding:10px 14px;border-radius:10px;text-decoration:none;cursor:pointer;font-weight:700}.hero{margin:22px 0;padding:26px;border:1px solid #29476b;border-radius:20px;background:linear-gradient(120deg,#102b4c,#0d1729 75%);box-shadow:0 20px 55px #0005}.hero h2{margin:0 0 8px;font-size:clamp(24px,4vw,36px)}.tabs{display:flex;gap:8px;overflow-x:auto;padding:4px 0 14px}.tabs button{white-space:nowrap;background:#111f34;color:#b8c9df;border:1px solid #2c4260;padding:11px 15px;border-radius:11px;cursor:pointer}.tabs button.active{background:#d5b45e;color:#101827;border-color:#d5b45e}.panel{display:none}.panel.active{display:block}.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(240px,1fr));gap:14px}.card{background:#101d30;border:1px solid #263d5b;border-radius:16px;padding:16px;min-width:0}.card h3{margin:0 0 8px}.field{width:100%;padding:11px;border-radius:9px;border:1px solid #334b6b;background:#081322;color:white;margin:5px 0 10px}.formgrid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px}.market-search-row{display:flex;gap:9px;align-items:center}.market-search-row .field{margin:0;flex:1;min-width:120px}.market-search-row .btn{white-space:nowrap}.item-img{width:100%;height:160px;object-fit:cover;border-radius:10px;background:#0a1424}.price{color:#e5c76b;font-weight:800;font-size:20px}.tag{display:inline-block;padding:4px 8px;border-radius:20px;background:#203956;color:#c5dcf7;font-size:12px;margin:2px}.empty{padding:24px;text-align:center;color:#9eafc7;border:1px dashed #38516f;border-radius:12px}.news a{color:#d7e8ff;text-decoration:none}.news a:hover{text-decoration:underline}.actions{display:flex;gap:8px;flex-wrap:wrap}.danger{background:#4b1f2b;border-color:#743447}@media(max-width:700px){.market-search-row{flex-wrap:wrap}.market-search-row .field{flex:1 1 100%}.market-search-row .btn{flex:1}}@media(max-width:600px){.wrap{padding:13px}.hero{padding:18px}.formgrid{grid-template-columns:1fr}.brand h1{font-size:20px}}
</style></head><body><div id="aeron-splash" aria-hidden="true"><img src="/static/LOGO/AERON.png" alt="AERON"></div><script>document.body.classList.add("aeron-loading");setTimeout(()=>{const s=document.getElementById("aeron-splash");if(s)s.remove();document.body.classList.remove("aeron-loading")},3150);</script><div class="wrap">
<header class="top"><div class="brand"><img src="/static/LOGO/AERON.png" alt="AERON"><div><h1>AERON AUTO</h1><div class="muted">Garagem · Clubes · Grupos · Marketplace · Notícias</div></div></div><a class="back" href="/desktop/home">← Voltar à AERON</a></header>
<section class="hero"><h2>O teu mundo automóvel começa aqui.</h2><p class="muted">Mostra os carros que tens, guarda os que desejas, encontra peças e participa em clubes automóveis.</p></section>
<nav class="tabs"><button class="active" data-tab="garage">🚘 A minha garagem</button><button data-tab="wishlist">☆ Lista de desejos</button><button data-tab="clubs">♧ Clubes</button><button data-tab="groups">👥 Grupos</button><button data-tab="market">🛒 Marketplace</button><button data-tab="news">📰 Notícias</button></nav>
<section id="panel-garage" class="panel active"><div class="grid"><div class="card"><h3>Adicionar à garagem</h3><form id="garage-form"><div class="formgrid"><label>Marca<input class="field" name="make" required maxlength="80"></label><label>Modelo<input class="field" name="model" required maxlength="100"></label><label>Ano<input class="field" name="year" type="number" min="1886" max="2100"></label><label>Versão<input class="field" name="version" maxlength="120"></label></div><label>Imagem (link)<input class="field" name="photo_url" type="url" placeholder="https://..."></label><label>Ou escolher ficheiro<input class="field" name="photo_file" type="file" accept="image/png,image/jpeg,image/webp,image/gif"></label><label>Descrição<textarea class="field" name="description" rows="3"></textarea></label><button class="btn">Guardar carro</button></form></div><div class="card"><h3>A tua coleção</h3><p class="muted">Os carros que adicionares podem aparecer no teu perfil, conforme a tua opção de privacidade.</p><button class="btn" onclick="loadGarage()">Atualizar garagem</button></div></div><div id="garage-list" class="grid" style="margin-top:15px"></div></section>
<section id="panel-wishlist" class="panel"><div class="card"><h3>Adicionar um carro desejado</h3><form id="wish-form"><div class="formgrid"><label>Marca<input class="field" name="make" required></label><label>Modelo<input class="field" name="model" required></label><label>Ano<input class="field" name="year" type="number" min="1886" max="2100"></label><label>Imagem (link)<input class="field" name="photo_url" type="url"></label><label>Ou escolher ficheiro<input class="field" name="photo_file" type="file" accept="image/png,image/jpeg,image/webp,image/gif"></label></div><label>Notas<textarea class="field" name="description" rows="2"></textarea></label><button class="btn">Adicionar à lista</button></form></div><div id="wish-list" class="grid" style="margin-top:15px"></div></section>
<section id="panel-clubs" class="panel">
<div class="card"><div class="actions" style="justify-content:space-between;align-items:center"><div><h3>Clubes automóveis</h3><p class="muted">Comunidades por marca e estilo automóvel.</p></div><button class="btn" type="button" onclick="document.getElementById('create-club-form').style.display='block'">＋ Criar clube</button></div>
<form id="create-club-form" style="display:none;margin-top:14px"><div class="formgrid"><label>Nome<input class="field" name="name" required minlength="3" maxlength="120"></label><label>Categoria / tema<input class="field" name="category" maxlength="60" placeholder="BMW, Honda, JDM..."></label></div><label>Descrição e regras<textarea class="field" name="description" rows="3" required minlength="10" maxlength="3000"></textarea></label><label>Visibilidade<select class="field" name="visibility"><option value="public">Público</option><option value="private">Privado</option></select></label><label>Imagem (link)<input class="field" name="image_url" type="url"></label><label>Ou escolher ficheiro<input class="field" name="image_file" type="file" accept="image/png,image/jpeg,image/webp,image/gif"></label><div class="actions"><button class="btn">Criar clube</button><button class="btn danger" type="button" onclick="document.getElementById('create-club-form').style.display='none'">Cancelar</button></div></form></div>
<div id="club-list" class="grid" style="margin-top:15px"></div></section>
<section id="panel-groups" class="panel"><div class="card"><div class="actions" style="justify-content:space-between;align-items:center"><div><h3>Grupos AERON</h3><p class="muted">Comunidades públicas ou privadas para conversar e partilhar fotografias.</p></div><button class="btn" type="button" onclick="document.getElementById('create-group-form').style.display='block'">＋ Criar grupo</button></div><form id="create-group-form" style="display:none;margin-top:14px"><div class="formgrid"><label>Nome<input class="field" name="name" required minlength="3" maxlength="120"></label><label>Visibilidade<select class="field" name="visibility"><option value="public">Público</option><option value="private">Privado</option></select></label></div><label>Descrição e regras<textarea class="field" name="description" rows="3" required minlength="10" maxlength="3000"></textarea></label><div class="actions"><button class="btn">Criar grupo</button><button class="btn danger" type="button" onclick="this.closest('form').style.display='none'">Cancelar</button></div></form></div><div id="group-list" class="grid" style="margin-top:15px"></div></section>
<section id="panel-market" class="panel"><div class="card market-toolbar"><div class="market-search-row"><input class="field" id="market-search" placeholder="Pesquisar automóveis, peças, marcas... (ex.: BMW)" onkeydown="if(event.key==='Enter'){event.preventDefault();loadMarket()}"><button class="btn" type="button" onclick="loadMarket()">Pesquisar</button><button class="btn" type="button" onclick="toggleMarketFilters()">⚙ Filtros</button><button class="btn" type="button" onclick="toggleMarketPublish()">＋ Publicar</button></div><div id="market-filters" style="display:none;margin-top:12px"><div class="formgrid"><input class="field" id="market-brand" placeholder="Marca"><input class="field" id="market-model" placeholder="Modelo"><input class="field" id="market-year" type="number" placeholder="Ano"><input class="field" id="market-min-price" type="number" min="0" step="0.01" placeholder="Preço mínimo (€)"><input class="field" id="market-max-price" type="number" min="0" step="0.01" placeholder="Preço máximo (€)"></div><select class="field" id="market-category"><option value="">Todas as categorias</option><option value="car">Automóveis</option><option value="parts">Peças</option><option value="wheels">Jantes e rodas</option><option value="accessories">Acessórios</option><option value="miniatures">Miniaturas</option><option value="equipment">Equipamentos</option></select><button class="btn" type="button" onclick="loadMarket()">Aplicar filtros</button></div></div><div id="market-publish" class="card" style="display:none;margin-top:14px"><h3>Publicar anúncio</h3><form id="market-form"><label>Categoria<select class="field" name="category"><option value="car">Automóvel</option><option value="parts">Peças</option><option value="wheels">Jantes e rodas</option><option value="accessories">Acessórios</option><option value="miniatures">Miniaturas</option><option value="equipment">Equipamentos</option></select></label><label>Título<input class="field" name="title" required maxlength="180"></label><div class="formgrid"><label>Marca<input class="field" name="brand"></label><label>Modelo<input class="field" name="model"></label><label>Ano<input class="field" name="year" type="number" min="1886" max="2100"></label><label>Preço (€)<input class="field" name="price" type="number" min="0" step="0.01" required></label></div><label>Estado<select class="field" name="condition"><option>Novo</option><option>Usado</option><option>Recondicionado</option></select></label><label>Localização<input class="field" name="location"></label><label>Imagem (link)<input class="field" name="image_url" type="url"></label><label>Ou escolher ficheiro<input class="field" name="image_file" type="file" accept="image/png,image/jpeg,image/webp,image/gif"></label><label>Descrição<textarea class="field" name="description" rows="3" required></textarea></label><button class="btn">Publicar anúncio</button></form><button class="btn danger" type="button" style="margin-top:8px" onclick="toggleMarketPublish(false)">Cancelar</button></div><div id="market-list" class="grid" style="margin-top:15px"></div></section>
<section id="panel-news" class="panel"><div class="card"><h3>Notícias do mundo automóvel</h3><p class="muted">Feed de notícias públicas, com ligações para as fontes originais. A atualização depende da disponibilidade do feed externo.</p><div class="actions"><button class="btn" onclick="loadNews('all')">Todas</button><button class="btn" onclick="loadNews('combustion')">Motores a combustão</button><button class="btn" onclick="loadNews('sports')">Desportivos</button><button class="btn" onclick="loadNews('launches')">Novos lançamentos</button></div></div><div id="news-list" class="grid news" style="margin-top:15px"></div></section>
</div>
<div id="community-chat" style="display:none;position:fixed;inset:0;background:#050b14ee;z-index:1000;padding:18px;overflow:auto"><div class="card" style="max-width:900px;margin:2vh auto;min-height:90vh;display:flex;flex-direction:column"><div class="actions" style="justify-content:space-between;align-items:center"><div><h2 id="community-title">Comunidade</h2><p class="muted" id="community-description"></p></div><button class="btn danger" onclick="closeCommunityChat()">Fechar ✕</button></div><div id="community-messages" style="flex:1;min-height:45vh;max-height:60vh;overflow:auto;margin:15px 0;display:flex;flex-direction:column;gap:10px"></div><form id="community-message-form"><textarea class="field" name="body" rows="3" maxlength="5000" placeholder="Escreve uma mensagem ou envia apenas uma fotografia..."></textarea><label class="muted">Fotografia (link)<input class="field" name="image_url" type="url" placeholder="https://..."></label><label class="muted">Ou escolher ficheiro<input class="field" name="image_file" type="file" accept="image/png,image/jpeg,image/webp,image/gif"></label><button class="btn">Enviar mensagem</button></form></div></div>
<script>
const currentUserId={{ current_user_id }};
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
async function api(url,opts={}){const r=await fetch(url,{credentials:'same-origin',headers:{'Content-Type':'application/json',...(opts.headers||{})},...opts});let d={};try{d=await r.json()}catch(e){}if(!r.ok)throw new Error(d.error||d.msg||'Não foi possível concluir o pedido.');return d}
async function uploadAutoImage(file){if(!file)return '';const fd=new FormData();fd.append('image',file);const r=await fetch('/api/auto/upload-image',{method:'POST',credentials:'same-origin',body:fd});const d=await r.json();if(!r.ok)throw new Error(d.error||'Falha ao carregar imagem.');return d.image_url}
async function formDataWithUploadedImage(form,fileField,urlField){const fd=new FormData(form);const data=Object.fromEntries(fd.entries());const file=fd.get(fileField);delete data[fileField];if(file&&file.size)data[urlField]=await uploadAutoImage(file);return data}
document.querySelectorAll('[data-tab]').forEach(b=>b.addEventListener('click',()=>{document.querySelectorAll('[data-tab]').forEach(x=>x.classList.toggle('active',x===b));document.querySelectorAll('.panel').forEach(x=>x.classList.toggle('active',x.id==='panel-'+b.dataset.tab));if(b.dataset.tab==='garage')loadGarage();if(b.dataset.tab==='wishlist')loadWishlist();if(b.dataset.tab==='clubs')loadClubs();if(b.dataset.tab==='groups')loadGroups();if(b.dataset.tab==='market')loadMarket();if(b.dataset.tab==='news')loadNews('all')}));
function cardVehicle(v,collection){const img=v.photo_url||'';return `<article class="card">${img?`<img class="item-img" src="${esc(img)}" alt="${esc(v.make)} ${esc(v.model)}" loading="lazy">`:`<div class="item-img" style="display:grid;place-items:center;color:#7890ad">Imagem não disponível</div>`}<h3>${esc(v.make)} ${esc(v.model)}</h3><span class="tag">${esc(v.year||'Ano não indicado')}</span> ${v.version?`<span class="tag">${esc(v.version)}</span>`:''}<p class="muted">${esc(v.description||'')}</p>${v.photo_source_url?`<small><a href="${esc(v.photo_source_url)}" target="_blank" rel="noopener noreferrer">Fonte da imagem</a></small>`:''}<button class="btn danger" onclick="deleteVehicle(${v.id},'${collection}')">Remover</button></article>`}
async function loadGarage(){const box=document.getElementById('garage-list');box.innerHTML='<div class="empty">A carregar a garagem...</div>';try{const d=await api('/api/garage?collection=owned');box.innerHTML=d.items.length?d.items.map(v=>cardVehicle(v,'owned')).join(''):'<div class="empty">Ainda não adicionaste carros à tua garagem.</div>'}catch(e){box.innerHTML='<div class="empty">'+esc(e.message)+'</div>'}}
async function loadWishlist(){const box=document.getElementById('wish-list');box.innerHTML='<div class="empty">A carregar a lista de desejos...</div>';try{const d=await api('/api/garage?collection=wishlist');box.innerHTML=d.items.length?d.items.map(v=>cardVehicle(v,'wishlist')).join(''):'<div class="empty">A tua lista de desejos está vazia.</div>'}catch(e){box.innerHTML='<div class="empty">'+esc(e.message)+'</div>'}}
async function deleteVehicle(id,collection){if(!confirm('Queres remover este veículo?'))return;await api('/api/garage/'+id,{method:'DELETE'});collection==='owned'?loadGarage():loadWishlist()}
async function submitVehicle(form,collection){const data=await formDataWithUploadedImage(form,'photo_file','photo_url');data.collection=collection;/* Sem imagem automática ambígua: usar apenas ficheiro carregado ou URL indicado pelo utilizador. */const d=await api('/api/garage',{method:'POST',body:JSON.stringify(data)});form.reset();collection==='owned'?loadGarage():loadWishlist()}
document.getElementById('garage-form').addEventListener('submit',e=>{e.preventDefault();submitVehicle(e.target,'owned').catch(x=>alert(x.message))});document.getElementById('wish-form').addEventListener('submit',e=>{e.preventDefault();submitVehicle(e.target,'wishlist').catch(x=>alert(x.message))});
let activeCommunity=null;
async function loadClubs(){const d=await api('/api/auto/clubs');document.getElementById('club-list').innerHTML=d.items.map(c=>`<article class="card">${c.image_url?`<img class="item-img" src="${esc(c.image_url)}">`:''}<h3>${esc(c.name)}</h3><p class="muted">${esc(c.description)}</p><span class="tag">${c.member_count} membros</span><span class="tag">${c.visibility==='private'?'Privado':'Público'}</span><div class="actions" style="margin-top:12px">${c.joined?`<button class="btn" onclick="openCommunity('club','${esc(c.slug)}')">Ver clube / Conversar</button><button class="btn" onclick="leaveClub('${esc(c.slug)}')">Sair</button>`:`<button class="btn" onclick="joinClub('${esc(c.slug)}')">Entrar no clube</button>`}${c.role==='owner'?`<button class="btn danger" onclick="deleteClub('${esc(c.slug)}')">Apagar clube</button>`:''}</div></article>`).join('')||'<div class="empty">Ainda não existem clubes.</div>'}
document.getElementById('create-club-form').addEventListener('submit',async e=>{e.preventDefault();try{const data=await formDataWithUploadedImage(e.target,'image_file','image_url');await api('/api/auto/clubs',{method:'POST',body:JSON.stringify(data)});e.target.reset();e.target.style.display='none';loadClubs()}catch(x){alert(x.message)}})
async function joinClub(slug){try{await api('/api/auto/clubs/'+encodeURIComponent(slug)+'/join',{method:'POST',body:'{}'});loadClubs()}catch(e){alert(e.message)}}
async function leaveClub(slug){if(!confirm('Queres sair deste clube?'))return;try{await api('/api/auto/clubs/'+encodeURIComponent(slug)+'/leave',{method:'POST',body:'{}'});loadClubs()}catch(e){alert(e.message)}}
async function deleteClub(slug){if(!confirm('Apagar definitivamente este clube e as suas conversas?'))return;try{await api('/api/auto/clubs/'+encodeURIComponent(slug),{method:'DELETE'});loadClubs()}catch(e){alert(e.message)}}
async function loadGroups(){const d=await api('/api/aeron/groups');document.getElementById('group-list').innerHTML=d.items.map(g=>`<article class="card"><h3>${esc(g.name)}</h3><p class="muted">${esc(g.description)}</p><span class="tag">${g.member_count} membros</span><span class="tag">${g.visibility==='private'?'Privado':'Público'}</span><div class="actions" style="margin-top:12px">${g.joined?`<button class="btn" onclick="openCommunity('group','${g.id}')">Abrir grupo</button><button class="btn" onclick="leaveGroup(${g.id})">Sair</button>`:g.visibility==='public'?`<button class="btn" onclick="joinGroup(${g.id})">Entrar</button>`:`<button class="btn" onclick="requestGroup(${g.id})">Pedir acesso</button>`}${g.owner?`<button class="btn" onclick="manageGroupRequests(${g.id})">Pedidos</button><button class="btn danger" onclick="deleteGroup(${g.id})">Apagar grupo</button>`:''}</div></article>`).join('')||'<div class="empty">Ainda não existem grupos.</div>'}
document.getElementById('create-group-form').addEventListener('submit',async e=>{e.preventDefault();try{await api('/api/aeron/groups',{method:'POST',body:JSON.stringify(Object.fromEntries(new FormData(e.target)))});e.target.reset();e.target.style.display='none';loadGroups()}catch(x){alert(x.message)}})
async function joinGroup(id){try{await api('/api/aeron/groups/'+id+'/join',{method:'POST',body:'{}'});loadGroups()}catch(e){alert(e.message)}}
async function requestGroup(id){try{await api('/api/aeron/groups/'+id+'/request',{method:'POST',body:'{}'});alert('Pedido de entrada enviado.');}catch(e){alert(e.message)}}
async function leaveGroup(id){if(!confirm('Queres sair deste grupo?'))return;try{await api('/api/aeron/groups/'+id+'/leave',{method:'POST',body:'{}'});loadGroups()}catch(e){alert(e.message)}}
async function deleteGroup(id){if(!confirm('Apagar este grupo e todas as mensagens?'))return;try{await api('/api/aeron/groups/'+id,{method:'DELETE'});loadGroups()}catch(e){alert(e.message)}}
async function manageGroupRequests(id){try{const d=await api('/api/aeron/groups/'+id+'/requests');if(!d.items.length){alert('Não existem pedidos pendentes.');return}for(const r of d.items){const accept=confirm('Pedido de @'+r.username+'. Aceitar?\nOK = aceitar; Cancelar = rejeitar.');await api('/api/aeron/groups/'+id+'/requests',{method:'POST',body:JSON.stringify({user_id:r.user_id,action:accept?'accept':'reject'})})}loadGroups()}catch(e){alert(e.message)}}
async function openCommunity(kind,key){activeCommunity={kind,key};try{const d=kind==='club'?await api('/api/auto/clubs/'+encodeURIComponent(key)):await api('/api/aeron/groups/'+key);document.getElementById('community-title').textContent=kind==='club'?d.club.name:d.group.name;document.getElementById('community-description').textContent=kind==='club'?d.club.description:d.group.description;renderCommunityMessages(d.posts||d.messages||[]);document.getElementById('community-chat').style.display='block';}catch(e){alert(e.message)}}
function renderCommunityMessages(items){const box=document.getElementById('community-messages');box.innerHTML=items.map(m=>{const dt=m.created_at?new Date(m.created_at).toLocaleString('pt-PT'):'Data indisponível';const profile=m.user_id?`<a href="/desktop/profile/${Number(m.user_id)}" style="color:#e5c76b">@${esc(m.username||'utilizador')}</a>`:`<strong>@${esc(m.username||'utilizador')}</strong>`;const del=m.user_id===currentUserId||m.can_delete?`<button class="btn danger" onclick="deleteCommunityMessage(${Number(m.id)})">Apagar</button>`:'';return `<article class="card"><div class="actions" style="justify-content:space-between">${profile}${del}</div><p style="white-space:pre-wrap">${esc(m.body||m.message||'')}</p>${m.image_url?`<img class="item-img" src="${esc(m.image_url)}" loading="lazy">`:''}<small class="muted">${esc(dt)}</small></article>`}).join('')||'<div class="empty">Ainda não há mensagens. Começa a conversa!</div>';box.scrollTop=box.scrollHeight}
async function deleteCommunityMessage(id){if(!activeCommunity||!confirm('Apagar esta mensagem/fotografia?'))return;try{const url=activeCommunity.kind==='club'?`/api/auto/clubs/${encodeURIComponent(activeCommunity.key)}/posts/${id}`:`/api/aeron/groups/${activeCommunity.key}/messages/${id}`;await api(url,{method:'DELETE'});await openCommunity(activeCommunity.kind,activeCommunity.key)}catch(e){alert(e.message)}}
function closeCommunityChat(){document.getElementById('community-chat').style.display='none';activeCommunity=null}
document.getElementById('community-message-form').addEventListener('submit',async e=>{e.preventDefault();if(!activeCommunity)return;const data=await formDataWithUploadedImage(e.target,'image_file','image_url');try{const url=activeCommunity.kind==='club'?`/api/auto/clubs/${encodeURIComponent(activeCommunity.key)}/posts`:`/api/aeron/groups/${activeCommunity.key}/messages`;await api(url,{method:'POST',body:JSON.stringify(data)});e.target.reset();await openCommunity(activeCommunity.kind,activeCommunity.key)}catch(x){alert(x.message)}})
function toggleMarketPublish(force){const el=document.getElementById('market-publish');el.style.display=(force===undefined?el.style.display==='none':!force)?'block':'none'}
function toggleMarketFilters(){const el=document.getElementById('market-filters');el.style.display=el.style.display==='none'?'block':'none'}
document.getElementById('market-form').addEventListener('submit',async e=>{e.preventDefault();try{const data=await formDataWithUploadedImage(e.target,'image_file','image_url');/* Evitar imagens genéricas de outros modelos: só guardar ficheiro ou link fornecido pelo vendedor. */await api('/api/marketplace',{method:'POST',body:JSON.stringify(data)});e.target.reset();toggleMarketPublish(false);loadMarket()}catch(x){alert(x.message)}});
async function removeListing(id){if(!confirm('Queres remover este anúncio?'))return;await api('/api/marketplace/'+id,{method:'DELETE'});loadMarket()}
async function loadMarket(){const q=new URLSearchParams();const term=document.getElementById('market-search').value.trim();const cat=document.getElementById('market-category').value;const brand=document.getElementById('market-brand').value.trim();const model=document.getElementById('market-model').value.trim();const year=document.getElementById('market-year').value.trim();const minp=document.getElementById('market-min-price').value.trim();const maxp=document.getElementById('market-max-price').value.trim();if(term)q.set('q',term);if(cat)q.set('category',cat);if(brand)q.set('brand',brand);if(model)q.set('model',model);if(year)q.set('year',year);if(minp)q.set('min_price',minp);if(maxp)q.set('max_price',maxp);const d=await api('/api/marketplace?'+q);document.getElementById('market-list').innerHTML=d.items.length?d.items.map(v=>`<article class="card">${v.image_url?`<img class="item-img" src="${esc(v.image_url)}" loading="lazy">`:''}<h3>${esc(v.title)}</h3><div class="price">${Number(v.price).toLocaleString('pt-PT',{style:'currency',currency:'EUR'})}</div><p class="muted">${esc([v.brand,v.model,v.year,v.location].filter(Boolean).join(' · '))}</p><p>${esc(v.description)}</p><span class="tag">${esc(v.category)}</span><span class="tag">${esc(v.condition)}</span><p class="muted">Vendedor: @${esc(v.seller_username)}</p>${v.image_source_url?`<small><a href="${esc(v.image_source_url)}" target="_blank" rel="noopener noreferrer">Fonte da imagem</a></small>`:''}${v.seller_id===currentUserId?`<div class="actions"><button class="btn danger" onclick="removeListing(${v.id})">Remover anúncio</button></div>`:''}</article>`).join(''):'<div class="empty">Não foram encontrados anúncios.</div>'}
async function loadNews(category){const box=document.getElementById('news-list');box.innerHTML='<div class="empty">A procurar notícias recentes...</div>';try{const d=await api('/api/auto/news?category='+encodeURIComponent(category));box.innerHTML=d.items.length?d.items.map(n=>`<article class="card"><h3><a href="${esc(n.url)}" target="_blank" rel="noopener noreferrer">${esc(n.title)}</a></h3><p class="muted">${esc(n.source||'Fonte externa')} · ${esc(n.published||'')}</p><p>${esc(n.description||'')}</p><a class="btn" href="${esc(n.url)}" target="_blank" rel="noopener noreferrer">Ler notícia</a></article>`).join(''):'<div class="empty">Não foi possível obter notícias neste momento.</div>'}catch(e){box.innerHTML='<div class="empty">Feed temporariamente indisponível.</div>'}}
loadGarage();
</script></body></html>''', current_user_id=user.id, is_admin=_aeron_is_admin(user))



@app.route("/desktop/profile/<int:user_id>", methods=["GET"])
def aeron_desktop_public_profile(user_id):
    viewer = _aeron_auto_user()
    if not viewer:
        return redirect("/desktop")
    target = db.session.get(User, user_id)
    if not target:
        return "Perfil não encontrado.", 404
    target_private = bool(getattr(target, "perfil_privado", False)) or not bool(
        target.mostrar_jpublicamente if target.mostrar_jpublicamente is not None else True
    )
    if target_private and viewer.id != target.id and not _aeron_is_admin(viewer):
        return "Este perfil é privado.", 403

    from markupsafe import escape
    posts = Post.query.filter_by(autor_id=target.id).order_by(Post.data.desc()).limit(50).all()
    cards = []
    for post in posts:
        body = escape(post.texto or "")
        image_urls = []
        try:
            if getattr(post, "imagem", None):
                image_urls.append(post.imagem)
            if "PostImage" in globals():
                for pi in PostImage.query.filter_by(post_id=post.id).all():
                    value = getattr(pi, "image_url", None) or getattr(pi, "url", None) or getattr(pi, "caminho", None)
                    if value and value not in image_urls:
                        image_urls.append(value)
        except Exception:
            db.session.rollback()
            app.logger.exception("Erro ao carregar imagens do perfil %s", target.id)
        images_html = "".join(f'<img src="{escape(str(url))}" alt="Imagem da publicação" loading="lazy" style="max-width:100%;max-height:520px;object-fit:contain;border-radius:12px;margin-top:8px">' for url in image_urls)
        stamp = post.data.strftime("%d/%m/%Y %H:%M") if post.data else ""
        cards.append(f'<article style="background:#101d30;border:1px solid #263d5b;border-radius:14px;padding:15px;margin:12px 0"><div style="white-space:pre-wrap">{body}</div>{images_html}<small style="color:#9eafc7">{escape(stamp)}</small></article>')

    # No perfil próprio, o utilizador vê as suas duas coleções completas.
    # Nos perfis de terceiros, só são apresentados veículos marcados como públicos.
    own_profile = viewer.id == target.id
    garage_items = []
    wishlist_items = []
    try:
        GarageVehicle.__table__.create(bind=db.engine, checkfirst=True)
        base_query = GarageVehicle.query.filter_by(user_id=target.id)
        if not own_profile:
            base_query = base_query.filter_by(is_public=True)
        garage_items = base_query.filter_by(collection="owned").order_by(GarageVehicle.created_at.desc()).all()
        wishlist_items = base_query.filter_by(collection="wishlist").order_by(GarageVehicle.created_at.desc()).all()
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao carregar garagem/lista de desejos do perfil %s", target.id)

    def vehicle_cards(items, empty_text):
        if not items:
            return f'<p style="color:#9eafc7">{empty_text}</p>'
        output=[]
        for vehicle in items:
            photo = getattr(vehicle, "photo_url", None)
            photo_html = f'<img src="{escape(str(photo))}" alt="{escape(str(vehicle.make))} {escape(str(vehicle.model))}" loading="lazy" style="width:100%;height:150px;object-fit:cover;border-radius:10px;margin-bottom:9px">' if photo else ''
            title = " ".join(str(x) for x in [vehicle.make, vehicle.model] if x)
            subtitle = " · ".join(str(x) for x in [getattr(vehicle,"year",None), getattr(vehicle,"version",None)] if x)
            description = getattr(vehicle,"description",None) or ""
            output.append(f'<article style="background:#0b1728;border:1px solid #29415f;border-radius:12px;padding:12px;min-width:0">{photo_html}<strong>{escape(title)}</strong><div style="color:#9eafc7;font-size:13px;margin-top:4px">{escape(subtitle)}</div><p style="white-space:pre-wrap;color:#cbd5e1">{escape(str(description))}</p></article>')
        return ''.join(output)

    garage_html = vehicle_cards(garage_items, "Ainda não existem automóveis na garagem.")
    wishlist_html = vehicle_cards(wishlist_items, "Ainda não existem automóveis na lista de desejos.")

    avatar = escape(str(getattr(target, "avatar", "") or "default.png"))
    banner = escape(str(getattr(target, "banner", "") or ""))
    banner_html = f'<div style="height:170px;background:center/cover url(\'/banner/{banner}\');border-radius:14px"></div>' if banner else ""
    extra = UserProfileExtra.query.filter_by(user_id=target.id).first()
    verified = bool(AeronVerifiedBadge.query.filter_by(user_id=target.id).first()) or _aeron_atualizar_selo_verificado(target)
    role_label = (extra.public_role if extra else None) or ("Administrador" if target.role == "admin" else "Moderador" if target.role == "moderator" else "Utilizador")
    links=[]
    try: links=json.loads(extra.external_links_json or "[]")[:3] if extra else []
    except Exception: links=[]
    links_html="".join(f'<a href="{escape(x.get("url",""))}" target="_blank" rel="noopener noreferrer" style="display:inline-flex;gap:7px;margin:5px;padding:9px 12px;border:1px solid #36547a;border-radius:9px;color:#e7c96d;text-decoration:none">{("📸" if "instagram" in x.get("url","").lower() else "▶️" if "youtube" in x.get("url","").lower() else "🔗")} {escape(x.get("label","Link"))}</a>' for x in links if isinstance(x,dict) and x.get("url"))
    badge_html='<img src="https://img.icons8.com/?size=100&id=p9jKUHLk5ejE&format=png&color=000000" alt="Verificado" title="Conta verificada" style="width:19px;height:19px;vertical-align:middle;object-fit:contain" />' if verified else ''
    profession_html=f'<p style="color:#e7c96d;margin:5px 0">{escape(extra.professional_category or "Conta profissional")}</p><p style="margin:4px 0">{escape(extra.profession or "")}</p>' if extra and extra.professional_account else ''
    group_count = 0
    try:
        if "AeronCommunityGroupMember" in globals(): group_count = AeronCommunityGroupMember.query.filter_by(user_id=target.id, status="member").count()
    except Exception:
        db.session.rollback()
    created_label = target.created_at.strftime("%d/%m/%Y") if getattr(target, "created_at", None) else "Data não disponível"
    bio_text = (getattr(target,"bio",None) or "").strip()
    bio_html = f'<p style="margin:12px 0 0;color:#dbe5f3;white-space:pre-wrap">{escape(bio_text)}</p>' if bio_text else '<p style="margin:12px 0 0;color:#9eafc7">Ainda não existe uma biografia.</p>'
    about_html = ""
    if own_profile:
        about_parts = []
        if extra:
            if extra.profession: about_parts.append("Profissão: " + str(extra.profession))
            if extra.birthday: about_parts.append("Aniversário: " + extra.birthday.strftime("%d/%m/%Y"))
            if extra.interests: about_parts.append("Interesses: " + str(extra.interests))
            if extra.website: about_parts.append("Website: " + str(extra.website))
            if extra.activity_status: about_parts.append({"gaming":"🎮 A jogar", "music":"🎵 A ouvir música", "coding":"💻 A programar"}.get(extra.activity_status, str(extra.activity_status)))
            if extra.custom_status: about_parts.append(str(extra.custom_status))
            if extra.vacation_until: about_parts.append("Ausente até " + extra.vacation_until.strftime("%d/%m/%Y"))
        about_content = " · ".join(about_parts) if about_parts else "Ainda não adicionaste informações sobre ti."
        about_html = f'<div class="section" style="padding:14px;background:#0b1728;border:1px solid #29415f;border-radius:12px"><h2 style="margin:0 0 8px;font-size:17px;color:#e7c96d">Sobre mim</h2><p style="margin:0;color:#dbe5f3;white-space:pre-wrap">{escape(about_content)}</p></div>'

    # Estatísticas e listas sociais só são públicas quando a conta é pública.
    target_is_public = bool(
        not getattr(target, "perfil_privado", False)
        and (target.mostrar_jpublicamente if target.mostrar_jpublicamente is not None else True)
    )
    public_posts_count = Post.query.filter_by(autor_id=target.id).count()
    social_stats_html = ""
    if target_is_public:
        followers = (User.query.join(Follow, User.id == Follow.follower_id)
                     .filter(Follow.followed_id == target.id)
                     .order_by(User.username.asc()).limit(50).all())
        following = (User.query.join(Follow, User.id == Follow.followed_id)
                     .filter(Follow.follower_id == target.id)
                     .order_by(User.username.asc()).limit(50).all())
        followers_count = Follow.query.filter_by(followed_id=target.id).count()
        following_count = Follow.query.filter_by(follower_id=target.id).count()
        followers_links = "".join(
            f'<a href="/desktop/profile/{person.id}" style="color:#e7c96d;text-decoration:none;margin:4px 8px 4px 0;display:inline-block">@{escape(person.username)}</a>'
            for person in followers
        ) or '<span class="muted">Ainda não tem seguidores.</span>'
        following_links = "".join(
            f'<a href="/desktop/profile/{person.id}" style="color:#e7c96d;text-decoration:none;margin:4px 8px 4px 0;display:inline-block">@{escape(person.username)}</a>'
            for person in following
        ) or '<span class="muted">Ainda não segue ninguém.</span>'
        social_stats_html = (
            f'<div class="social-stats"><span><strong>{public_posts_count}</strong> Publicações</span>'
            f'<span><strong id="profile-followers-count">{followers_count}</strong> Seguidores</span>'
            f'<span><strong id="profile-following-count">{following_count}</strong> A seguir</span></div>'
            f'<div class="social-lists"><details><summary>Seguidores ({followers_count})</summary><div>{followers_links}</div></details>'
            f'<details><summary>A seguir ({following_count})</summary><div>{following_links}</div></details></div>'
        )
    else:
        social_stats_html = f'<div class="social-stats"><span><strong>{public_posts_count}</strong> Publicações</span></div>'

    own_follow = Follow.query.filter_by(follower_id=viewer.id, followed_id=target.id).first() if not own_profile else None
    pending_follow = FollowRequest.query.filter_by(sender_id=viewer.id, receiver_id=target.id, status="pending").first() if not own_profile else None
    profile_actions_html = ""
    if not own_profile:
        follow_label = "Deixar de seguir" if own_follow else ("Pedido enviado · Cancelar" if pending_follow else "Seguir")
        follow_class = "secondary" if own_follow or pending_follow else "primary"
        profile_actions_html = (
            f'<div class="profile-actions"><button class="action-btn {follow_class}" id="profile-follow-btn" onclick="aeronToggleFollow()">{follow_label}</button>'
            f'<a class="action-btn primary" href="/desktop/home?open_message={target.id}">✉ Enviar mensagem</a></div>'
        )

    if own_profile:
        menu_actions_html = ""
    else:
        menu_actions_html = (
            f'<button type="button" onclick="aeronReportProfile()">🚩 Denunciar</button>'
            f'<button type="button" onclick="aeronBlockProfile()">🚫 Bloquear</button>'
        )

    template = r"""<!doctype html><html lang="pt"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Perfil AERON</title><style>
    *{box-sizing:border-box}body{margin:0;background:#080d18;color:#edf4ff;font-family:Arial;padding:22px}.wrap{max-width:900px;margin:auto}.topbar{display:flex;justify-content:space-between;align-items:center;gap:12px;margin-bottom:14px}.back{display:inline-flex;padding:10px 14px;background:#d7b85f;color:#101827;border-radius:10px;text-decoration:none;font-weight:800}.profile{background:#101d30;padding:20px;border-radius:16px;margin-top:14px;border:1px solid #263d5b}.profile-head{display:flex;align-items:flex-start;gap:15px;position:relative;padding-right:52px}.identity{min-width:0}.avatar{width:82px;height:82px;border-radius:50%;object-fit:cover;flex-shrink:0}.menu{position:absolute;right:0;top:0}.menu summary{cursor:pointer;list-style:none;padding:9px 13px;border:1px solid #36547a;border-radius:10px;color:#e7c96d;font-size:22px;line-height:20px}.menu summary::-webkit-details-marker{display:none}.menu-pop{position:absolute;right:0;top:44px;z-index:30;width:220px;background:#0b1728;border:1px solid #36547a;border-radius:12px;padding:8px;box-shadow:0 12px 30px #0008}.menu-pop button,.menu-pop a{display:block;width:100%;text-align:left;background:none;border:0;color:#edf4ff;padding:10px;border-radius:8px;text-decoration:none;cursor:pointer;font-size:14px}.menu-pop button:hover,.menu-pop a:hover{background:#172a43}.more-info{padding:9px 10px;color:#e7c96d}.more-info summary{font-size:14px;border:0;padding:8px 0}.more-info p{color:#aabbd2;font-size:13px;margin:7px 0}.section{margin-top:22px}.section h2{font-size:20px}.vehicle-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(210px,1fr));gap:12px}.muted{color:#9eafc7}.social-stats{display:flex;gap:18px;flex-wrap:wrap;margin-top:16px;padding:12px 0;border-top:1px solid #263d5b;border-bottom:1px solid #263d5b}.social-stats span{color:#aabbd2}.social-stats strong{color:#f3d77e;font-size:19px;margin-right:5px}.social-lists{display:flex;gap:12px;flex-wrap:wrap;margin-top:12px}.social-lists details,.blocked-menu{flex:1;min-width:190px;background:#0b1728;border:1px solid #29415f;border-radius:10px;padding:10px}.social-lists summary,.blocked-menu summary{cursor:pointer;color:#e7c96d;font-weight:700}.social-lists details div{margin-top:8px}.profile-actions{display:flex;gap:10px;flex-wrap:wrap;margin-top:16px}.action-btn{display:inline-flex;align-items:center;justify-content:center;padding:11px 16px;border-radius:10px;text-decoration:none;font-weight:700;border:0;cursor:pointer}.action-btn.primary{background:#d7b85f;color:#101827}.action-btn.secondary{background:#263d5b;color:#edf4ff}.blocked-users-list{margin-top:10px}.blocked-person{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:8px 0;border-top:1px solid #263d5b}.blocked-person a{color:#e7c96d;text-decoration:none}.blocked-person button{background:#263d5b;color:white;border:0;border-radius:8px;padding:7px 10px;cursor:pointer}.menu-pop{max-height:70vh;overflow:auto}@media(max-width:600px){body{padding:12px}.profile{padding:14px}.avatar{width:64px;height:64px}.profile-head{gap:10px;padding-right:46px}}
    </style></head><body><main class="wrap"><div class="topbar"><a class="back" href="/desktop/home">← Voltar para AERON</a><span class="muted">AERON · Perfil</span></div>{{ banner_html|safe }}<section class="profile"><div class="profile-head"><img class="avatar" src="/avatar/{{ avatar }}" alt="Avatar"><div class="identity"><h1 style="margin:0 0 6px">{{ name }} {{ badge_html|safe }}</h1><p class="muted" style="margin:0 0 6px">@{{ username }} · ID: {{ target_id }}</p><small style="color:#e7c96d">{{ role_label }}</small>{{ profession_html|safe }}</div><details class="menu"><summary aria-label="Mais opções">⋯</summary><div class="menu-pop">{{ menu_actions_html|safe }}<details class="more-info"><summary>Mais informações</summary><p>Grupos: {{ group_count }}</p><p>Conta criada em: {{ created_label }}</p></details></div></details></div>{{ bio_html|safe }}{{ about_html|safe }}{{ social_stats_html|safe }}{{ profile_actions_html|safe }}<div style="margin-top:12px">{{ links_html|safe }}</div></section><section class="section"><h2>Publicações</h2>{{ cards|safe }}</section><section class="section"><h2>🚘 A minha garagem</h2><p class="muted">Os automóveis que {{ owner_word }} mostrar no perfil.</p><div class="vehicle-grid">{{ garage_html|safe }}</div></section><section class="section"><h2>☆ Lista de desejos</h2><p class="muted">Os automóveis que {{ owner_word }} gostaria de ter.</p><div class="vehicle-grid">{{ wishlist_html|safe }}</div></section></main><script>
const AERON_VIEWER_ID={{ viewer_id|tojson }};
const AERON_TARGET_ID={{ target_id|tojson }};
const AERON_OWN_PROFILE={{ own_profile|tojson }};
async function aeronToggleFollow(){const b=document.getElementById('profile-follow-btn');if(!b)return;const antes=b.textContent;b.disabled=true;try{const r=await fetch('/users/'+AERON_TARGET_ID+'/follow',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify({user_id:AERON_VIEWER_ID})});const d=await r.json();if(!r.ok)throw new Error(d.error||'Não foi possível atualizar o seguimento.');if(d.pending){b.textContent='Pedido enviado · Cancelar';b.classList.remove('primary');b.classList.add('secondary')}else if(d.cancelled){b.textContent='Seguir';b.classList.remove('secondary');b.classList.add('primary')}else{b.textContent=d.following?'Deixar de seguir':'Seguir';b.classList.toggle('secondary',!!d.following);b.classList.toggle('primary',!d.following);const count=document.getElementById('profile-followers-count');if(count){const n=Number(count.textContent)||0;count.textContent=String(Math.max(0,n+(d.following?1:-1)))}}}catch(e){b.textContent=antes;alert(e.message)}finally{b.disabled=false}}
async function aeronReportProfile(){const motivo=prompt('Motivo da denúncia:');if(!motivo)return;try{const r=await fetch('/users/'+AERON_TARGET_ID+'/report',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify({user_id:AERON_VIEWER_ID,motivo})});const d=await r.json();if(!r.ok)throw new Error(d.error||'Não foi possível enviar a denúncia.');alert(d.message||d.msg||'Denúncia enviada.')}catch(e){alert(e.message)}}
async function aeronBlockProfile(){if(!confirm('Queres bloquear este utilizador?'))return;try{const r=await fetch('/users/'+AERON_TARGET_ID+'/block',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify({user_id:AERON_VIEWER_ID})});const d=await r.json();if(!r.ok)throw new Error(d.error||'Não foi possível bloquear.');alert('Utilizador bloqueado.');window.location.href='/desktop/home'}catch(e){alert(e.message)}}

</script></body></html>"""
    owner_word = "escolheste" if own_profile else "escolheu"
    return render_template_string(template, banner_html=banner_html, avatar=avatar, name=target.nome or target.username, username=target.username, target_id=target.id, viewer_id=viewer.id, own_profile=own_profile, bio_html=bio_html, social_stats_html=social_stats_html, profile_actions_html=profile_actions_html, menu_actions_html=menu_actions_html, cards="".join(cards) or "<p class='muted'>Ainda não existem publicações.</p>", badge_html=badge_html, role_label=role_label, profession_html=profession_html, links_html=links_html, group_count=group_count, created_label=created_label, garage_html=garage_html, wishlist_html=wishlist_html, owner_word=owner_word, about_html=about_html)

@app.route("/api/auto/upload-image", methods=["POST"])
def aeron_auto_upload_image():
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    image = request.files.get("image")
    if not image or not image.filename:
        return _aeron_auto_json_error("Seleciona uma imagem.")
    ext = os.path.splitext(image.filename)[1].lower()
    if ext not in (".png", ".jpg", ".jpeg", ".webp", ".gif"):
        return _aeron_auto_json_error("Formato não permitido. Usa PNG, JPG, WEBP ou GIF.")
    image.stream.seek(0, os.SEEK_END)
    size = image.stream.tell()
    image.stream.seek(0)
    if size > 8 * 1024 * 1024:
        return _aeron_auto_json_error("A imagem não pode ultrapassar 8 MB.")
    filename = secrets.token_hex(18) + ext
    folder = os.path.join(app.config.get("UPLOAD_FOLDER", UPLOAD_FOLDER), "aeron_auto")
    os.makedirs(folder, exist_ok=True)
    image.save(os.path.join(folder, filename))
    return jsonify(status="ok", image_url=request.host_url.rstrip("/") + "/uploads/aeron_auto/" + filename), 201


@app.route("/uploads/aeron_auto/<path:filename>")
def aeron_auto_serve_image(filename):
    # Primeiro procurar no armazenamento configurado (Persistent Disk no Render).
    folder = os.path.join(app.config.get("UPLOAD_FOLDER", UPLOAD_FOLDER), "aeron_auto")
    caminho = os.path.join(folder, filename)
    if os.path.isfile(caminho):
        return send_from_directory(folder, filename)

    # Compatibilidade: procurar também no diretório antigo do projeto,
    # caso ainda existam imagens guardadas antes da configuração do disco.
    pasta_antiga = os.path.join(BASE_DIR, "uploads", "aeron_auto")
    caminho_antigo = os.path.join(pasta_antiga, filename)
    if os.path.isfile(caminho_antigo):
        return send_from_directory(pasta_antiga, filename)

    app.logger.warning(
        "Imagem AERON Auto não encontrada: %s (armazenamento: %s)",
        filename,
        folder
    )
    return jsonify({
        "error": "Imagem não encontrada no armazenamento do servidor.",
        "filename": filename
    }), 404

@app.route("/api/garage", methods=["GET", "POST"])
def aeron_api_garage():
    # Usa a mesma sessão que autentica /mobile/me e /desktop/home.
    user = mobile_user_atual()
    if not user:
        return _aeron_auto_json_error("A sessão expirou. Inicia sessão novamente.", 401)
    if request.method == "GET":
        collection = (request.args.get("collection") or "owned").lower()
        if collection not in ("owned", "wishlist"):
            return _aeron_auto_json_error("Coleção inválida.")
        try:
            GarageVehicle.__table__.create(bind=db.engine, checkfirst=True)
            query = GarageVehicle.query.filter_by(user_id=user.id, collection=collection)
            if collection == "owned" and request.args.get("profile") == "1":
                query = query.filter_by(is_public=True)
            items = query.order_by(GarageVehicle.created_at.desc()).all()
            return jsonify(status="ok", items=[{
                "id": x.id, "collection": x.collection, "make": x.make, "model": x.model,
                "year": x.year, "version": x.version, "description": x.description,
                "photo_url": x.photo_url, "photo_source_url": x.photo_source_url, "is_public": x.is_public,
                "created_at": x.created_at.isoformat() if x.created_at else None
            } for x in items])
        except Exception:
            db.session.rollback()
            app.logger.exception("Erro ao consultar %s do utilizador %s", collection, user.id)
            return _aeron_auto_json_error("Não foi possível consultar esta coleção. Verifica os registos da base de dados no Render.", 500)
    data = request.get_json(silent=True) or {}
    collection = str(data.get("collection") or "owned").lower()
    make = str(data.get("make") or "").strip()[:80]
    model = str(data.get("model") or "").strip()[:100]
    if collection not in ("owned", "wishlist") or not make or not model:
        return _aeron_auto_json_error("Indica uma marca, um modelo e uma coleção válida.")
    try:
        year = int(data.get("year")) if data.get("year") not in (None, "") else None
    except (TypeError, ValueError):
        return _aeron_auto_json_error("Ano inválido.")
    if year is not None and not 1886 <= year <= 2100:
        return _aeron_auto_json_error("O ano indicado não é válido.")
    photo = _aeron_auto_valid_url(data.get("photo_url"))
    if data.get("photo_url") and not photo:
        return _aeron_auto_json_error("O endereço da imagem deve começar por http:// ou https://.")
    item = GarageVehicle(user_id=user.id, collection=collection, make=make, model=model, year=year,
                         version=str(data.get("version") or "").strip()[:120] or None,
                         description=str(data.get("description") or "").strip()[:3000] or None,
                         photo_url=photo, photo_source_url=_aeron_auto_valid_url(data.get("photo_source_url")), is_public=bool(data.get("is_public", True)))
    db.session.add(item)
    try:
        db.session.commit()
    except Exception:
        db.session.rollback()
        app.logger.exception("Erro ao guardar veículo da garagem AERON.")
        return _aeron_auto_json_error("Não foi possível guardar o veículo.", 500)
    return jsonify(status="ok", id=item.id), 201


@app.route("/api/garage/<int:vehicle_id>", methods=["PATCH", "PUT", "DELETE"])
def aeron_api_garage_item(vehicle_id):
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    item = db.session.get(GarageVehicle, vehicle_id)
    if not item:
        return _aeron_auto_json_error("Veículo não encontrado.", 404)
    if item.user_id != user.id and not _aeron_is_admin(user):
        return _aeron_auto_json_error("Não tens autorização para alterar este veículo.", 403)
    if request.method == "DELETE":
        db.session.delete(item)
        db.session.commit()
        return jsonify(status="ok")
    data = request.get_json(silent=True) or {}
    for field, max_len in (("make", 80), ("model", 100), ("version", 120), ("description", 3000)):
        if field in data:
            setattr(item, field, str(data[field] or "").strip()[:max_len] or None)
    if "year" in data:
        try:
            item.year = int(data["year"]) if data["year"] not in (None, "") else None
        except (TypeError, ValueError):
            return _aeron_auto_json_error("Ano inválido.")
        if item.year is not None and not 1886 <= item.year <= 2100:
            return _aeron_auto_json_error("O ano indicado não é válido.")
    if "photo_url" in data:
        item.photo_url = _aeron_auto_valid_url(data["photo_url"])
        if data["photo_url"] and not item.photo_url:
            return _aeron_auto_json_error("URL de imagem inválido.")
    if "photo_source_url" in data:
        item.photo_source_url = _aeron_auto_valid_url(data["photo_source_url"])
    if "is_public" in data:
        item.is_public = bool(data["is_public"])
    item.updated_at = datetime.utcnow()
    db.session.commit()
    return jsonify(status="ok")


@app.route("/api/auto/clubs", methods=["GET", "POST"])
def aeron_api_auto_clubs():
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    _aeron_auto_seed_clubs()
    if request.method == "GET":
        clubs = AutoClub.query.order_by(AutoClub.name.asc()).all()
        result = []
        for club in clubs:
            member = _aeron_club_member(club.id, user.id)
            result.append({"id": club.id, "slug": club.slug, "name": club.name,
                           "description": club.description, "category": club.category,
                           "image_url": club.image_url, "visibility": club.visibility,
                           "member_count": AutoClubMember.query.filter_by(club_id=club.id).count(),
                           "joined": bool(member), "role": member.role if member else None})
        return jsonify(status="ok", items=result)
    data = request.get_json(silent=True) or {}
    name = str(data.get("name") or "").strip()[:120]
    description = str(data.get("description") or "").strip()[:3000]
    if len(name) < 3 or len(description) < 10:
        return _aeron_auto_json_error("O nome deve ter pelo menos 3 caracteres e a descrição 10.")
    slug = re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-")[:90] + "-" + secrets.token_hex(3)
    club = AutoClub(slug=slug, name=name, description=description,
                    category=str(data.get("category") or "Automóvel")[:60],
                    image_url=_aeron_auto_valid_url(data.get("image_url")),
                    visibility="private" if data.get("visibility") == "private" else "public", owner_id=user.id)
    db.session.add(club)
    db.session.flush()
    db.session.add(AutoClubMember(club_id=club.id, user_id=user.id, role="owner"))
    db.session.commit()
    return jsonify(status="ok", id=club.id, slug=club.slug), 201


@app.route("/api/auto/clubs/<slug>", methods=["GET", "DELETE"])
def aeron_api_auto_club_detail(slug):
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    club = AutoClub.query.filter_by(slug=slug).first()
    if not club:
        return _aeron_auto_json_error("Clube não encontrado.", 404)
    member = _aeron_club_member(club.id, user.id)
    if request.method == "DELETE":
        if club.owner_id != user.id and not _aeron_is_admin(user):
            return _aeron_auto_json_error("Só o proprietário ou um administrador pode apagar o clube.", 403)
        AutoClubPost.query.filter_by(club_id=club.id).delete(synchronize_session=False)
        AutoClubEvent.query.filter_by(club_id=club.id).delete(synchronize_session=False)
        AutoClubMember.query.filter_by(club_id=club.id).delete(synchronize_session=False)
        db.session.delete(club); db.session.commit()
        return jsonify(status="ok")
    if club.visibility == "private" and not member and not _aeron_is_admin(user):
        return _aeron_auto_json_error("Este clube é privado.", 403)
    if not member and not _aeron_is_admin(user):
        return _aeron_auto_json_error("Tens de pertencer ao clube para ver as conversas.", 403)
    posts = AutoClubPost.query.filter_by(club_id=club.id).order_by(AutoClubPost.created_at.desc()).limit(50).all()
    return jsonify(status="ok", club={"id": club.id, "slug": club.slug, "name": club.name,
        "description": club.description, "visibility": club.visibility, "member_count": AutoClubMember.query.filter_by(club_id=club.id).count(),
        "joined": bool(member), "role": member.role if member else None},
        posts=[{"id": p.id, "user_id": p.user_id, "username": (db.session.get(User, p.user_id).username if db.session.get(User, p.user_id) else "utilizador"),
                "body": p.body, "image_url": p.image_url, "created_at": p.created_at.isoformat(), "can_delete": bool(p.user_id==user.id or club.owner_id==user.id or _aeron_is_admin(user))} for p in posts])


@app.route("/api/auto/clubs/<slug>/join", methods=["POST"])
def aeron_api_auto_club_join(slug):
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    club = AutoClub.query.filter_by(slug=slug).first()
    if not club:
        return _aeron_auto_json_error("Clube não encontrado.", 404)
    if club.visibility == "private":
        return _aeron_auto_json_error("Este clube exige convite do proprietário ou de um moderador.", 403)
    if not _aeron_club_member(club.id, user.id):
        db.session.add(AutoClubMember(club_id=club.id, user_id=user.id, role="member"))
        db.session.commit()
    return jsonify(status="ok", joined=True)


@app.route("/api/auto/clubs/<slug>/leave", methods=["POST"])
def aeron_api_auto_club_leave(slug):
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    club = AutoClub.query.filter_by(slug=slug).first()
    if not club:
        return _aeron_auto_json_error("Clube não encontrado.", 404)
    member = _aeron_club_member(club.id, user.id)
    if member and member.role != "owner":
        db.session.delete(member)
        db.session.commit()
    elif member and member.role == "owner":
        return _aeron_auto_json_error("Transfere a propriedade antes de sair do clube.", 409)
    return jsonify(status="ok", joined=False)


@app.route("/api/auto/clubs/<slug>/posts", methods=["POST"])
def aeron_api_auto_club_post(slug):
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    club = AutoClub.query.filter_by(slug=slug).first()
    if not club:
        return _aeron_auto_json_error("Clube não encontrado.", 404)
    if not _aeron_club_member(club.id, user.id):
        return _aeron_auto_json_error("Tens de pertencer ao clube para publicar.", 403)
    data = request.get_json(silent=True) or {}
    body = str(data.get("body") or "").strip()
    image_url = _aeron_auto_valid_url(data.get("image_url"))
    if (not body and not image_url) or len(body) > 5000:
        return _aeron_auto_json_error("Escreve uma mensagem ou anexa uma fotografia. O texto pode ter até 5000 caracteres.")
    decisao = _aeron_moderar_conteudo(user, body, "mensagem de clube") if body else {"allowed": True}
    if not decisao.get("allowed", True):
        return _aeron_auto_json_error(decisao.get("message", "Conteúdo bloqueado pela moderação AERON."), 422)
    post = AutoClubPost(club_id=club.id, user_id=user.id, body=body,
                        image_url=image_url)
    db.session.add(post)
    db.session.commit()
    return jsonify(status="ok", id=post.id), 201


@app.route("/api/auto/clubs/<slug>/posts/<int:post_id>", methods=["DELETE"])
def aeron_api_auto_club_post_delete(slug, post_id):
    user=_aeron_auto_user()
    if not user:return _aeron_auto_json_error("Inicia sessão para continuar.",401)
    club=AutoClub.query.filter_by(slug=slug).first()
    post=db.session.get(AutoClubPost,post_id)
    if not club or not post or post.club_id!=club.id:return _aeron_auto_json_error("Publicação não encontrada.",404)
    if post.user_id!=user.id and club.owner_id!=user.id and not _aeron_is_admin(user):return _aeron_auto_json_error("Não tens permissão para apagar esta publicação.",403)
    db.session.delete(post);db.session.commit();return jsonify(status="ok")

@app.route("/api/auto/clubs/<slug>/events", methods=["POST"])
def aeron_api_auto_club_event(slug):
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    club = AutoClub.query.filter_by(slug=slug).first()
    if not club:
        return _aeron_auto_json_error("Clube não encontrado.", 404)
    if not _aeron_club_can_moderate(club.id, user):
        return _aeron_auto_json_error("Só o proprietário ou um moderador pode criar eventos.", 403)
    data = request.get_json(silent=True) or {}
    try:
        starts_at = datetime.fromisoformat(str(data.get("starts_at") or "").replace("Z", "+00:00"))
        if starts_at.tzinfo:
            starts_at = starts_at.replace(tzinfo=None)
    except (TypeError, ValueError):
        return _aeron_auto_json_error("Indica uma data e hora válidas para o evento.")
    title = str(data.get("title") or "").strip()[:160]
    if not title:
        return _aeron_auto_json_error("O evento precisa de um título.")
    event = AutoClubEvent(club_id=club.id, creator_id=user.id, title=title,
                          description=str(data.get("description") or "")[:3000],
                          location=str(data.get("location") or "")[:180], starts_at=starts_at)
    db.session.add(event)
    db.session.commit()
    return jsonify(status="ok", id=event.id), 201


@app.route("/api/marketplace", methods=["GET", "POST"])
def aeron_api_marketplace():
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    if request.method == "GET":
        query = MarketplaceListing.query.filter_by(status="active")
        category = request.args.get("category", "").strip().lower()
        term = request.args.get("q", "").strip()[:100]
        if category:
            query = query.filter_by(category=category)
        if term:
            like = "%" + term + "%"
            query = query.filter(or_(MarketplaceListing.title.ilike(like), MarketplaceListing.brand.ilike(like), MarketplaceListing.model.ilike(like), MarketplaceListing.description.ilike(like)))
        brand_filter = request.args.get("brand", "").strip()[:80]
        model_filter = request.args.get("model", "").strip()[:100]
        year_filter = request.args.get("year", "").strip()
        if brand_filter:
            query = query.filter(MarketplaceListing.brand.ilike("%" + brand_filter + "%"))
        if model_filter:
            query = query.filter(MarketplaceListing.model.ilike("%" + model_filter + "%"))
        if year_filter:
            try:
                query = query.filter_by(year=int(year_filter))
            except ValueError:
                return _aeron_auto_json_error("Ano de pesquisa inválido.")
        try:
            min_price = request.args.get("min_price")
            max_price = request.args.get("max_price")
            if min_price not in (None, ""):
                query = query.filter(MarketplaceListing.price >= float(min_price))
            if max_price not in (None, ""):
                query = query.filter(MarketplaceListing.price <= float(max_price))
        except (TypeError, ValueError):
            return _aeron_auto_json_error("Filtro de preço inválido.")
        listings = query.order_by(MarketplaceListing.created_at.desc()).limit(100).all()
        items = []
        for x in listings:
            seller = db.session.get(User, x.seller_id)
            items.append({"id": x.id, "seller_id": x.seller_id, "seller_username": seller.username if seller else "indisponível",
                "category": x.category, "title": x.title, "description": x.description, "brand": x.brand,
                "model": x.model, "year": x.year, "price": float(x.price), "condition": x.condition,
                "location": x.location, "image_url": x.image_url, "image_source_url": x.image_source_url, "created_at": x.created_at.isoformat()})
        return jsonify(status="ok", items=items)
    data = request.get_json(silent=True) or {}
    category = str(data.get("category") or "").lower()
    allowed_categories = {"car", "parts", "wheels", "accessories", "miniatures", "equipment"}
    title = str(data.get("title") or "").strip()[:180]
    description = str(data.get("description") or "").strip()[:5000]
    if category not in allowed_categories or not title or not description:
        return _aeron_auto_json_error("Preenche o título, a descrição e uma categoria válida.")
    try:
        price = float(data.get("price"))
        year = int(data.get("year")) if data.get("year") not in (None, "") else None
    except (TypeError, ValueError):
        return _aeron_auto_json_error("Preço ou ano inválido.")
    if price < 0 or price > 100000000 or (year is not None and not 1886 <= year <= 2100):
        return _aeron_auto_json_error("O preço ou ano está fora dos limites permitidos.")
    image_url = _aeron_auto_valid_url(data.get("image_url"))
    if data.get("image_url") and not image_url:
        return _aeron_auto_json_error("URL de imagem inválido.")
    item = MarketplaceListing(seller_id=user.id, category=category, title=title, description=description,
        brand=str(data.get("brand") or "").strip()[:80] or None,
        model=str(data.get("model") or "").strip()[:100] or None, year=year, price=price,
        condition=str(data.get("condition") or "Usado")[:30], location=str(data.get("location") or "")[:120] or None,
        image_url=image_url, image_source_url=_aeron_auto_valid_url(data.get("image_source_url")))
    db.session.add(item)
    db.session.commit()
    return jsonify(status="ok", id=item.id), 201


@app.route("/api/marketplace/<int:listing_id>", methods=["PATCH", "PUT", "DELETE"])
def aeron_api_marketplace_item(listing_id):
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    item = db.session.get(MarketplaceListing, listing_id)
    if not item:
        return _aeron_auto_json_error("Anúncio não encontrado.", 404)
    if item.seller_id != user.id and not _aeron_is_admin(user):
        return _aeron_auto_json_error("Só o vendedor pode alterar este anúncio.", 403)
    if request.method == "DELETE":
        item.status = "removed"
        db.session.commit()
        return jsonify(status="ok")
    data = request.get_json(silent=True) or {}
    for field, limit in (("title", 180), ("description", 5000), ("brand", 80), ("model", 100), ("condition", 30), ("location", 120)):
        if field in data:
            setattr(item, field, str(data[field] or "").strip()[:limit] or None)
    if "price" in data:
        try:
            item.price = float(data["price"])
        except (TypeError, ValueError):
            return _aeron_auto_json_error("Preço inválido.")
        if item.price < 0 or item.price > 100000000:
            return _aeron_auto_json_error("Preço fora dos limites permitidos.")
    if "image_url" in data:
        item.image_url = _aeron_auto_valid_url(data["image_url"])
        if data["image_url"] and not item.image_url:
            return _aeron_auto_json_error("URL de imagem inválido.")
    if "image_source_url" in data:
        item.image_source_url = _aeron_auto_valid_url(data["image_source_url"])
    item.updated_at = datetime.utcnow()
    db.session.commit()
    return jsonify(status="ok")


@app.route("/api/marketplace/<int:listing_id>/favorite", methods=["POST", "DELETE"])
def aeron_api_marketplace_favorite(listing_id):
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    item = db.session.get(MarketplaceListing, listing_id)
    if not item or item.status != "active":
        return _aeron_auto_json_error("Anúncio não encontrado.", 404)
    fav = MarketplaceFavorite.query.filter_by(listing_id=item.id, user_id=user.id).first()
    if request.method == "POST" and not fav:
        db.session.add(MarketplaceFavorite(listing_id=item.id, user_id=user.id))
    elif request.method == "DELETE" and fav:
        db.session.delete(fav)
    db.session.commit()
    return jsonify(status="ok", favorite=request.method == "POST")


@app.route("/api/auto/car-image", methods=["GET"])
def aeron_api_car_image():
    """Pesquisa imagens em Wikimedia Commons; devolve URL e página de origem para atribuição."""
    make = (request.args.get("make") or "").strip()[:60]
    model = (request.args.get("model") or "").strip()[:80]
    year = (request.args.get("year") or "").strip()[:4]
    if not make or not model:
        return _aeron_auto_json_error("Indica a marca e o modelo.")
    import urllib.parse
    import urllib.request
    import json as _json
    import re as _re
    query = " ".join(x for x in (make, model, year, "car") if x)
    params = urllib.parse.urlencode({"action":"query", "generator":"search", "gsrsearch":query,
        "gsrnamespace":6, "gsrlimit":5, "prop":"imageinfo", "iiprop":"url", "iiurlwidth":640,
        "format":"json"})
    req = urllib.request.Request("https://commons.wikimedia.org/w/api.php?"+params,
        headers={"User-Agent":"AERON-PAP/1.0 (automotive community app)"})
    try:
        with urllib.request.urlopen(req, timeout=6) as response:
            payload = _json.loads(response.read(1_500_000).decode("utf-8"))
        pages = (payload.get("query") or {}).get("pages") or {}
        results=[]
        for page in pages.values():
            info=(page.get("imageinfo") or [{}])[0]
            image_url=info.get("thumburl") or info.get("url")
            if image_url:
                results.append({"title":page.get("title"), "image_url":image_url,
                    "source_url":"https://commons.wikimedia.org/wiki/"+_re.sub(r"^File:","",str(page.get("title") or "")).replace(" ","_")})
        return jsonify(status="ok", items=results)
    except Exception:
        app.logger.exception("Pesquisa de imagens automóveis indisponível.")
        return jsonify(status="error", items=[], error="Pesquisa de imagens temporariamente indisponível."), 502


@app.route("/api/auto/news", methods=["GET"])
def aeron_api_auto_news():
    """Feed Google News RSS com links para as publicações originais; sem copiar artigos."""
    category = (request.args.get("category") or "all").lower()
    queries = {
        "all": '(automóveis OR carros OR indústria automóvel) (lançamento OR novidades OR desportivo) -elétrico -eletrico -híbrido -hibrido -EV',
        "combustion": '(motor a gasolina OR motor diesel OR combustão OR V8 OR V12) automóvel -elétrico -eletrico -híbrido -hibrido',
        "sports": '(carro desportivo OR supercarro OR hypercar OR sports car) -elétrico -eletrico -híbrido -hibrido',
        "launches": '(novo automóvel OR estreia automóvel OR lançamento carro OR novo modelo) -elétrico -eletrico -híbrido -hibrido',
    }
    if category not in queries:
        return _aeron_auto_json_error("Categoria de notícias inválida.")
    import urllib.parse
    import urllib.request
    import xml.etree.ElementTree as ET
    params = urllib.parse.urlencode({"q":queries[category], "hl":"pt-PT", "gl":"PT", "ceid":"PT:pt-150"})
    req = urllib.request.Request("https://news.google.com/rss/search?"+params,
        headers={"User-Agent":"Mozilla/5.0 (compatible; AERON-PAP/1.0)"})
    try:
        with urllib.request.urlopen(req, timeout=7) as response:
            raw=response.read(1_500_000)
        root=ET.fromstring(raw)
        items=[]
        for item in root.findall(".//item")[:25]:
            title=item.findtext("title") or "Notícia automóvel"
            link=item.findtext("link") or ""
            description=item.findtext("description") or ""
            source=item.find("source")
            published=item.findtext("pubDate") or ""
            # RSS pode incluir HTML na descrição; retirar tags antes de devolver texto.
            description=re.sub(r"<[^>]+>", " ", description)
            description=re.sub(r"\s+", " ", description).strip()[:450]
            items.append({"title":title[:300], "url":link, "description":description,
                          "source":(source.text if source is not None else "Google News"), "published":published[:80]})
        return jsonify(status="ok", items=items, source="Google News RSS")
    except Exception:
        app.logger.exception("Feed de notícias automóveis indisponível.")
        return jsonify(status="error", items=[], error="Não foi possível obter o feed de notícias neste momento."), 502


@app.route("/api/profile/extra", methods=["GET", "PUT", "POST"])
def aeron_api_profile_extra_legacy():
    user = _aeron_auto_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    extra = UserProfileExtra.query.filter_by(user_id=user.id).first()
    if request.method == "GET":
        if not extra:
            return jsonify(status="ok", profile={})
        return jsonify(status="ok", profile={"birthday": extra.birthday.isoformat() if extra.birthday else None,
            "profession": extra.profession, "website": extra.website, "interests": extra.interests,
            "external_links": json.loads(extra.external_links_json or "[]"),
            "activity_status": extra.activity_status, "custom_status": extra.custom_status,
            "vacation_until": extra.vacation_until.isoformat() if extra.vacation_until else None})
    data=request.get_json(silent=True) or {}
    if not extra:
        extra=UserProfileExtra(user_id=user.id)
        db.session.add(extra)
    extra.profession=str(data.get("profession") or "").strip()[:120] or None
    extra.website=_aeron_auto_valid_url(data.get("website"))
    extra.interests=str(data.get("interests") or "").strip()[:2000] or None
    extra.custom_status=str(data.get("custom_status") or "").strip()[:120] or None
    extra.activity_status=str(data.get("activity_status") or "").strip()[:30] or None
    try:
        extra.birthday=datetime.strptime(data["birthday"], "%Y-%m-%d").date() if data.get("birthday") else None
        extra.vacation_until=datetime.strptime(data["vacation_until"], "%Y-%m-%d").date() if data.get("vacation_until") else None
    except (TypeError, ValueError):
        return _aeron_auto_json_error("A data de aniversário ou de regresso é inválida.")
    links=data.get("external_links", [])
    if not isinstance(links,list) or len(links)>3:
        return _aeron_auto_json_error("Podes guardar até 3 links no perfil.")
    clean_links=[]
    for entry in links:
        if not isinstance(entry,dict):
            continue
        label=str(entry.get("label") or "Link")[:50]
        url=_aeron_auto_valid_url(entry.get("url"))
        if url:
            clean_links.append({"label":label,"url":url})
    extra.external_links_json=json.dumps(clean_links,ensure_ascii=False)
    extra.updated_at=datetime.utcnow()
    db.session.commit()
    return jsonify(status="ok")


@app.route("/api/privacy/consent", methods=["GET", "POST"])
def aeron_api_privacy_consent():
    user=_aeron_auto_user()
    privacy_token = request.cookies.get("aeron_privacy_key") or session.get("aeron_privacy_key")
    if not privacy_token:
        privacy_token = secrets.token_urlsafe(32)
    session["aeron_privacy_key"] = privacy_token
    anonymous_key=hashlib.sha256(privacy_token.encode()).hexdigest()
    query=PrivacyConsent.query
    consent=(query.filter_by(user_id=user.id).order_by(PrivacyConsent.updated_at.desc()).first() if user else None)
    if consent is None:
        consent=PrivacyConsent.query.filter_by(anonymous_key=anonymous_key).first()
    if request.method=="GET":
        response = jsonify(status="ok", has_consent=bool(consent and consent.terms_accepted and consent.rules_accepted),
            preferences=({"necessary":consent.necessary,"functional":consent.functional,"analytics":consent.analytics,"marketing":consent.marketing} if consent else None))
        response.set_cookie("aeron_privacy_key", privacy_token, max_age=31536000, httponly=True, secure=request.is_secure, samesite="Lax")
        return response
    data=request.get_json(silent=True) or {}
    if not bool(data.get("terms_accepted")) or not bool(data.get("rules_accepted")):
        return _aeron_auto_json_error("Para continuar, confirma que leste e aceitas os Termos e as Regras da Comunidade.")
    if consent is None:
        consent=PrivacyConsent(user_id=user.id if user else None, anonymous_key=None if user else anonymous_key)
        db.session.add(consent)
    elif user and consent.user_id is None:
        consent.user_id=user.id
        consent.anonymous_key=None
    consent.terms_accepted=True
    consent.rules_accepted=True
    consent.necessary=True
    consent.functional=bool(data.get("functional",False))
    consent.analytics=bool(data.get("analytics",False))
    consent.marketing=bool(data.get("marketing",False))
    consent.updated_at=datetime.utcnow()
    db.session.commit()
    response = jsonify(status="ok", saved=True)
    response.set_cookie("aeron_privacy_key", privacy_token, max_age=31536000, httponly=True, secure=request.is_secure, samesite="Lax")
    return response


@app.after_request
def aeron_privacy_and_branding_injection(response):
    """Acrescenta favicon e escolha de privacidade às páginas HTML sem tocar nas APIs/ficheiros."""
    try:
        if response.mimetype != "text/html" or response.direct_passthrough:
            return response
        html=response.get_data(as_text=True)
        if not html:
            return response
        # A marca do separador principal é sempre AERON; preserva títulos específicos das restantes páginas.
        html=html.replace("<title>AERON</title>", "<title>AERON</title>")
        if not re.search(r"<link[^>]+rel=[\"'](?:shortcut )?icon[\"']", html, re.I):
            favicon='<link rel="icon" type="image/png" href="/static/LOGO/AERON.png">'
            if re.search(r"</head>",html,re.I):
                html=re.sub(r"</head>",favicon+"</head>",html,count=1,flags=re.I)
        # Animação de entrada na experiência desktop e de carregamento da conta.
        if request.path in ("/desktop", "/desktop/home", "/mobile", "/mobile/", "/mobile/home") and 'id="aeron-desktop-intro"' not in html and re.search(r"</body>", html, re.I):
            uid = session.get("user_id") or 0
            is_home = request.path in ("/desktop/home", "/mobile/home")
            caption_html = '<div id="aeron-loading-caption" style="margin-top:52px;color:#facc15;font-weight:900;letter-spacing:2px;opacity:0;animation:aeronCaption 1.2s ease-in-out 1.35s both">A entrar na tua conta AERON...</div>' if is_home else ''
            intro = f"""<div id="aeron-desktop-intro" style="display:none;position:fixed;inset:0;z-index:2147484000;background:#050b14;align-items:center;justify-content:center;flex-direction:column;color:#e7c96d;font-family:Arial,sans-serif"><img src="/static/LOGO/AERON.png" alt="AERON" style="width:clamp(110px,18vw,220px);opacity:0;transform:scale(.62);animation:aeronDesktopLogo 2.7s ease forwards">{caption_html}<div style="width:180px;height:4px;background:#24364d;border-radius:8px;margin-top:18px;overflow:hidden"><div style="height:100%;width:35%;background:#d7b85f;animation:aeronProgress 1.7s ease-in-out infinite"></div></div></div><style>@keyframes aeronDesktopLogo{{0%{{opacity:0;transform:scale(.62)}}18%{{opacity:1;transform:scale(.85)}}62%{{opacity:1;transform:scale(1.38)}}84%{{opacity:.3;transform:scale(1.58)}}100%{{opacity:0;transform:scale(1.72)}}}}@keyframes aeronCaption{{0%,100%{{opacity:0}}35%,65%{{opacity:1}}}}@keyframes aeronProgress{{0%{{transform:translateX(-110%)}}100%{{transform:translateX(420%)}}}}</style><script>(function(){{const key='aeron_intro_seen_{uid}_{request.path.replace('/', '_')}';const el=document.getElementById('aeron-desktop-intro');if(!el)return;if(sessionStorage.getItem(key)==='1')return;sessionStorage.setItem(key,'1');el.style.display='flex';setTimeout(()=>{{el.style.opacity='0';el.style.transition='opacity .45s ease';setTimeout(()=>el.remove(),480)}},2850)}})();</script>"""
            html=re.sub(r"</body>", intro+"</body>", html, count=1, flags=re.I)
            response.set_data(html)
            response.headers["Content-Length"] = str(len(response.get_data()))
        # Opção de troca de conta dentro do menu dos três pontos no Desktop.
        if request.path == "/desktop/home" and 'aeron-switch-account-menu' not in html:
            menu_marker = '<div class="menu" id="menu">'
            menu_link = '<a id="aeron-switch-account-menu" href="/desktop/switch-account" style="display:block;padding:12px 14px;color:#e7c96d;text-decoration:none;font-weight:800">⇄ Trocar de conta</a>'
            logout_marker = '<button class="logout" onclick="terminarSessao()">'
            if menu_marker in html and logout_marker in html:
                html = html.replace(logout_marker, menu_link + logout_marker, 1)
                response.set_data(html)
                response.headers["Content-Length"] = str(len(response.get_data()))
        if "id=\"aeron-privacy-layer\"" not in html and re.search(r"</body>",html,re.I):
            overlay=r'''<div id="aeron-privacy-layer" style="display:none;position:fixed;inset:0;z-index:2147483000;background:#020617dd;backdrop-filter:blur(8px);padding:16px;align-items:center;justify-content:center"><section style="width:min(620px,100%);max-height:92vh;overflow:auto;background:#0d192b;border:1px solid #395579;border-radius:20px;padding:24px;color:#edf4ff;font-family:Arial,sans-serif;box-shadow:0 25px 90px #000b"><div style="display:flex;align-items:center;gap:12px"><img src="/static/LOGO/AERON.png" alt="AERON" style="width:58px;height:58px;object-fit:contain"><div><div style="font-weight:900;letter-spacing:3px;color:#e7c96d">AERON</div><small style="color:#aabbd2">Privacidade e utilização responsável</small></div></div><h2 style="margin:18px 0 8px">Antes de continuares</h2><p style="color:#c1cee0;line-height:1.55">Consulta os <a href="/desktop/terms" target="_blank" style="color:#e7c96d">Termos e Condições</a> e as <a href="/desktop/community-rules" target="_blank" style="color:#e7c96d">Regras da Comunidade</a>. Os cookies necessários mantêm a sessão e a segurança. Os restantes são opcionais.</p><label style="display:flex;gap:9px;align-items:flex-start;margin:14px 0;color:#eaf1fa"><input id="aeron-terms-ok" type="checkbox" style="margin-top:4px"><span>Li e aceito os Termos e Condições e as Regras da Comunidade.</span></label><div id="aeron-cookie-options" style="display:none;border-top:1px solid #30445f;padding-top:12px;margin-top:12px"><p style="font-weight:700">Personalizar cookies</p><label style="display:block;margin:9px 0"><input type="checkbox" checked disabled> Necessários (sempre ativos)</label><label style="display:block;margin:9px 0"><input id="aeron-functional" type="checkbox"> Funcionais</label><label style="display:block;margin:9px 0"><input id="aeron-analytics" type="checkbox"> Analíticos</label><label style="display:block;margin:9px 0"><input id="aeron-marketing" type="checkbox"> Marketing</label></div><div id="aeron-privacy-error" style="color:#ff9e9e;min-height:20px;margin-top:8px"></div><div style="display:flex;gap:8px;flex-wrap:wrap;margin-top:12px"><button id="aeron-accept-all" style="flex:1;background:#d7b85f;color:#101827;border:0;border-radius:10px;padding:12px;font-weight:800;cursor:pointer">Aceitar todos</button><button id="aeron-reject-optional" style="flex:1;background:#1a2c45;color:#edf4ff;border:1px solid #3b5577;border-radius:10px;padding:12px;font-weight:700;cursor:pointer">Recusar opcionais</button><button id="aeron-customize" style="flex:1;background:transparent;color:#d9e7f8;border:1px solid #3b5577;border-radius:10px;padding:12px;font-weight:700;cursor:pointer">Personalizar</button></div><button id="aeron-save-custom" style="display:none;width:100%;margin-top:9px;background:#244b75;color:white;border:0;border-radius:10px;padding:12px;font-weight:800;cursor:pointer">Guardar preferências</button><small style="display:block;color:#8fa4bf;margin-top:14px">Podes alterar as tuas preferências de privacidade posteriormente nas definições da conta.</small></section></div><script>(function(){const layer=document.getElementById('aeron-privacy-layer');if(!layer)return;const $=id=>document.getElementById(id);let prefs={functional:false,analytics:false,marketing:false};async function check(){try{const r=await fetch('/api/privacy/consent',{credentials:'same-origin'});const d=await r.json();if(!d.has_consent)layer.style.display='flex';else if(d.preferences){$('aeron-functional').checked=!!d.preferences.functional;$('aeron-analytics').checked=!!d.preferences.analytics;$('aeron-marketing').checked=!!d.preferences.marketing}}catch(e){layer.style.display='flex'}}async function save(all,optional){if(!$('aeron-terms-ok').checked){$('aeron-privacy-error').textContent='Tens de confirmar a aceitação dos Termos e das Regras para continuar.';return}const data={terms_accepted:true,rules_accepted:true,functional:all?true:optional?false:$('aeron-functional').checked,analytics:all?true:optional?false:$('aeron-analytics').checked,marketing:all?true:optional?false:$('aeron-marketing').checked};try{const r=await fetch('/api/privacy/consent',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify(data)});const d=await r.json();if(!r.ok)throw new Error(d.error||'Não foi possível guardar as preferências.');layer.style.display='none'}catch(e){$('aeron-privacy-error').textContent=e.message}}$('aeron-accept-all').onclick=()=>save(true,false);$('aeron-reject-optional').onclick=()=>save(false,true);$('aeron-customize').onclick=()=>{$('aeron-cookie-options').style.display='block';$('aeron-save-custom').style.display='block'};$('aeron-save-custom').onclick=()=>save(false,false);check()})();</script>'''
            html=re.sub(r"</body>",overlay+"</body>",html,count=1,flags=re.I)
            response.set_data(html)
            response.headers["Content-Length"]=str(len(response.get_data()))
    except Exception:
        app.logger.exception("Falha ao adicionar o aviso de privacidade AERON.")
    return response

# FIM DA EXTENSÃO AERON



# ================= AERON — EXTENSÕES ADITIVAS (API) =================
# Estas tabelas são novas. Não removem nem reescrevem os dados existentes.

class AeronFriendship(db.Model):
    __tablename__ = "aeron_friendships"
    id = db.Column(db.Integer, primary_key=True)
    user_low_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    user_high_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    requested_by_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    status = db.Column(db.String(20), nullable=False, default="pending", index=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    accepted_at = db.Column(db.DateTime)
    __table_args__ = (db.UniqueConstraint("user_low_id", "user_high_id", name="uq_aeron_friend_pair"),)

class AeronCoinTransaction(db.Model):
    __tablename__ = "aeron_coin_transactions"
    id = db.Column(db.Integer, primary_key=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    admin_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=True)
    amount = db.Column(db.Integer, nullable=False)
    balance_after = db.Column(db.Integer, nullable=False)
    reason = db.Column(db.String(255), nullable=False, default="Ajuste de moedas")
    source = db.Column(db.String(40), nullable=False, default="admin")
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronPromoCode(db.Model):
    __tablename__ = "aeron_promo_codes"
    id = db.Column(db.Integer, primary_key=True)
    code = db.Column(db.String(40), unique=True, nullable=False, index=True)
    creator_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    coins = db.Column(db.Integer, nullable=False)
    max_uses = db.Column(db.Integer, nullable=False, default=1)
    uses = db.Column(db.Integer, nullable=False, default=0)
    expires_at = db.Column(db.DateTime)
    active = db.Column(db.Boolean, nullable=False, default=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronPromoRedemption(db.Model):
    __tablename__ = "aeron_promo_redemptions"
    id = db.Column(db.Integer, primary_key=True)
    promo_id = db.Column(db.Integer, db.ForeignKey("aeron_promo_codes.id"), nullable=False)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    redeemed_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    __table_args__ = (db.UniqueConstraint("promo_id", "user_id", name="uq_aeron_promo_user"),)

class AeronVerificationApplication(db.Model):
    __tablename__ = "aeron_verification_applications"
    id = db.Column(db.Integer, primary_key=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    justification = db.Column(db.Text, nullable=False)
    public_links = db.Column(db.Text, nullable=True)
    status = db.Column(db.String(20), nullable=False, default="pending", index=True)
    reviewer_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=True)
    review_note = db.Column(db.String(500), nullable=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    reviewed_at = db.Column(db.DateTime, nullable=True)

class AeronVerifiedIdentity(db.Model):
    __tablename__ = "aeron_verified_identities"
    id = db.Column(db.Integer, primary_key=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, unique=True)
    public_number = db.Column(db.Integer, nullable=False, unique=True, index=True)
    verified_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronAnnouncement(db.Model):
    __tablename__ = "aeron_announcements"
    id = db.Column(db.Integer, primary_key=True)
    admin_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    title = db.Column(db.String(160), nullable=False)
    message = db.Column(db.Text, nullable=False)
    pinned = db.Column(db.Boolean, nullable=False, default=True)
    active = db.Column(db.Boolean, nullable=False, default=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    expires_at = db.Column(db.DateTime, nullable=True)

class AeronAppRelease(db.Model):
    __tablename__ = "aeron_app_releases"
    id = db.Column(db.Integer, primary_key=True)
    platform = db.Column(db.String(20), nullable=False, index=True)
    version = db.Column(db.String(40), nullable=False)
    download_url = db.Column(db.String(1000), nullable=True)
    changes = db.Column(db.Text, nullable=False, default="")
    mandatory = db.Column(db.Boolean, nullable=False, default=False)
    active = db.Column(db.Boolean, nullable=False, default=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronPostEditAudit(db.Model):
    __tablename__ = "aeron_post_edit_audit"
    id = db.Column(db.Integer, primary_key=True)
    post_id = db.Column(db.String, db.ForeignKey("posts.id"), nullable=False, index=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    previous_text = db.Column(db.Text, nullable=True)
    edited_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronPostPoll(db.Model):
    __tablename__ = "aeron_post_polls"
    id = db.Column(db.Integer, primary_key=True)
    post_id = db.Column(db.String, db.ForeignKey("posts.id"), nullable=False, unique=True)
    question = db.Column(db.String(300), nullable=False)
    multiple_choice = db.Column(db.Boolean, nullable=False, default=False)
    expires_at = db.Column(db.DateTime, nullable=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronPollOption(db.Model):
    __tablename__ = "aeron_poll_options"
    id = db.Column(db.Integer, primary_key=True)
    poll_id = db.Column(db.Integer, db.ForeignKey("aeron_post_polls.id"), nullable=False, index=True)
    label = db.Column(db.String(160), nullable=False)

class AeronPollVote(db.Model):
    __tablename__ = "aeron_poll_votes"
    id = db.Column(db.Integer, primary_key=True)
    poll_id = db.Column(db.Integer, db.ForeignKey("aeron_post_polls.id"), nullable=False, index=True)
    option_id = db.Column(db.Integer, db.ForeignKey("aeron_poll_options.id"), nullable=False)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    __table_args__ = (db.UniqueConstraint("poll_id", "user_id", "option_id", name="uq_aeron_poll_vote"),)

class AeronClubInvite(db.Model):
    __tablename__ = "aeron_club_invites"
    id = db.Column(db.Integer, primary_key=True)
    club_id = db.Column(db.Integer, db.ForeignKey("aeron_auto_clubs.id"), nullable=False, index=True)
    inviter_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    invitee_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    status = db.Column(db.String(20), nullable=False, default="pending")
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    answered_at = db.Column(db.DateTime, nullable=True)

class AeronClubActivity(db.Model):
    __tablename__ = "aeron_club_activities"
    id = db.Column(db.Integer, primary_key=True)
    club_id = db.Column(db.Integer, db.ForeignKey("aeron_auto_clubs.id"), nullable=False, index=True)
    actor_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=True)
    activity_type = db.Column(db.String(40), nullable=False)
    details = db.Column(db.String(500), nullable=False, default="")
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronPresence(db.Model):
    __tablename__ = "aeron_presence"
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), primary_key=True)
    is_online = db.Column(db.Boolean, nullable=False, default=False)
    last_seen = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    is_typing_to = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=True)
    typing_until = db.Column(db.DateTime, nullable=True)

class AeronVoiceRoom(db.Model):
    __tablename__ = "aeron_voice_rooms"
    id = db.Column(db.String(36), primary_key=True)
    owner_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    club_id = db.Column(db.Integer, db.ForeignKey("aeron_auto_clubs.id"), nullable=True)
    title = db.Column(db.String(120), nullable=False)
    visibility = db.Column(db.String(20), nullable=False, default="friends")
    active = db.Column(db.Boolean, nullable=False, default=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronVoiceRoomMember(db.Model):
    __tablename__ = "aeron_voice_room_members"
    id = db.Column(db.Integer, primary_key=True)
    room_id = db.Column(db.String(36), db.ForeignKey("aeron_voice_rooms.id"), nullable=False, index=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    joined_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    left_at = db.Column(db.DateTime, nullable=True)
    __table_args__ = (db.UniqueConstraint("room_id", "user_id", name="uq_aeron_voice_room_user"),)

def _aeron_pair_ids(a, b):
    return (min(int(a), int(b)), max(int(a), int(b)))

def _aeron_json_user(user):
    return {"id": user.id, "username": user.username, "avatar": user.avatar}

def _aeron_friendship_for(a, b):
    low, high = _aeron_pair_ids(a, b)
    return AeronFriendship.query.filter_by(user_low_id=low, user_high_id=high).first()

def _aeron_log_coin_change(user, amount, reason, source, admin_id=None):
    user.moedas = int(user.moedas or 0) + int(amount)
    db.session.add(AeronCoinTransaction(
        user_id=user.id, admin_id=admin_id, amount=int(amount),
        balance_after=user.moedas, reason=str(reason)[:255], source=source
    ))

@app.route("/api/aeron/profile/extra", methods=["GET", "PUT"])
def aeron_api_profile_extra():
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    extra = UserProfileExtra.query.filter_by(user_id=user.id).first()
    if not extra:
        extra = UserProfileExtra(user_id=user.id)
        db.session.add(extra)
        db.session.flush()
    if request.method == "PUT":
        data = request.get_json(silent=True) or {}
        if "birthday" in data:
            raw = str(data.get("birthday") or "").strip()
            try:
                extra.birthday = datetime.strptime(raw, "%Y-%m-%d").date() if raw else None
            except ValueError:
                return _aeron_auto_json_error("Data de aniversário inválida. Usa AAAA-MM-DD.")
        for key, limit in (("profession",120),("website",500),("activity_status",30),("custom_status",120)):
            if key in data:
                value = str(data.get(key) or "").strip()[:limit] or None
                if key == "website" and value and not value.lower().startswith(("https://","http://")):
                    return _aeron_auto_json_error("O website deve começar por https:// ou http://.")
                setattr(extra, key, value)
        if "interests" in data:
            extra.interests = str(data.get("interests") or "")[:2000]
        if "professional_category" in data:
            extra.professional_category = str(data.get("professional_category") or "").strip()[:80] or None
        if "professional_account" in data:
            if not bool(data.get("professional_confirmed")):
                return _aeron_auto_json_error("Confirma a alteração para conta profissional.", 400)
            extra.professional_account = bool(data.get("professional_account"))
        if "external_links" in data:
            links = data.get("external_links")
            if not isinstance(links, list) or len(links) > 3:
                return _aeron_auto_json_error("Podes guardar até 3 links no perfil.")
            clean = []
            for item in links:
                if not isinstance(item, dict):
                    continue
                label = str(item.get("label") or "").strip()[:60]
                url = _aeron_auto_valid_url(item.get("url"))
                if label and url:
                    clean.append({"label": label, "url": url})
            extra.external_links_json = json.dumps(clean, ensure_ascii=False)
        if "vacation_until" in data:
            raw = str(data.get("vacation_until") or "").strip()
            try:
                extra.vacation_until = datetime.strptime(raw, "%Y-%m-%d").date() if raw else None
            except ValueError:
                return _aeron_auto_json_error("Data de regresso inválida.")
        extra.updated_at = datetime.utcnow()
        db.session.commit()
    links = []
    try:
        links = json.loads(extra.external_links_json or "[]")
    except (ValueError, TypeError):
        pass
    vacation = extra.vacation_until
    if vacation and vacation < datetime.utcnow().date():
        extra.vacation_until = None
        db.session.commit()
        vacation = None
    return jsonify(status="ok", profile={
        "birthday": extra.birthday.isoformat() if extra.birthday else None,
        "profession": extra.profession, "website": extra.website,
        "interests": extra.interests, "external_links": links,
        "activity_status": extra.activity_status, "custom_status": extra.custom_status,
        "professional_account": bool(extra.professional_account),
        "professional_category": extra.professional_category,
        "public_role": extra.public_role,
        "vacation_until": vacation.isoformat() if vacation else None
    })

@app.route("/api/aeron/friends", methods=["GET", "POST"])
def aeron_api_friends():
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    if request.method == "POST":
        data = request.get_json(silent=True) or {}
        try:
            target_id = int(data.get("user_id"))
        except (TypeError, ValueError):
            return _aeron_auto_json_error("Utilizador inválido.")
        if target_id == user.id or not db.session.get(User, target_id):
            return _aeron_auto_json_error("Não é possível enviar este pedido.")
        existing = _aeron_friendship_for(user.id, target_id)
        if existing:
            if existing.status == "rejected":
                existing.status = "pending"
                existing.requested_by_id = user.id
                existing.created_at = datetime.utcnow()
                existing.accepted_at = None
                db.session.commit()
            return jsonify(status="ok", friendship_status=existing.status)
        low, high = _aeron_pair_ids(user.id, target_id)
        db.session.add(AeronFriendship(user_low_id=low, user_high_id=high, requested_by_id=user.id))
        db.session.commit()
        return jsonify(status="ok", friendship_status="pending"), 201
    rows = AeronFriendship.query.filter(
        or_(AeronFriendship.user_low_id == user.id, AeronFriendship.user_high_id == user.id)
    ).all()
    result = []
    for row in rows:
        other_id = row.user_high_id if row.user_low_id == user.id else row.user_low_id
        other = db.session.get(User, other_id)
        if other:
            result.append({"user": _aeron_json_user(other), "status": row.status,
                           "requested_by": row.requested_by_id,
                           "since": row.accepted_at.isoformat() if row.accepted_at else None})
    return jsonify(status="ok", friends=result)

@app.route("/api/aeron/friends/<int:other_id>/respond", methods=["POST"])
def aeron_api_friend_respond(other_id):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    row = _aeron_friendship_for(user.id, other_id)
    if not row or row.status != "pending" or row.requested_by_id == user.id:
        return _aeron_auto_json_error("Pedido de amizade não encontrado.", 404)
    action = str((request.get_json(silent=True) or {}).get("action") or "").lower()
    if action not in ("accept", "reject"):
        return _aeron_auto_json_error("Ação inválida.")
    row.status = "accepted" if action == "accept" else "rejected"
    row.accepted_at = datetime.utcnow() if action == "accept" else None
    db.session.commit()
    return jsonify(status="ok", friendship_status=row.status)

@app.route("/api/aeron/posts/<post_id>/edit", methods=["PATCH"])
def aeron_api_edit_post(post_id):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    post = db.session.get(Post, post_id)
    if not post:
        return _aeron_auto_json_error("Publicação não encontrada.", 404)
    if post.autor_id != user.id and not _aeron_is_admin(user):
        return _aeron_auto_json_error("Não tens permissão para editar esta publicação.", 403)
    data = request.get_json(silent=True) or {}
    new_text = str(data.get("texto") or "").strip()
    if len(new_text) > 10000:
        return _aeron_auto_json_error("O texto excede o limite permitido.")
    db.session.add(AeronPostEditAudit(post_id=post.id, user_id=user.id, previous_text=post.texto))
    post.texto = new_text
    if "formatacao" in data:
        post.formatacao = str(data.get("formatacao") or "")[:20000] or None
    db.session.commit()
    return jsonify(status="ok", edited_at=datetime.utcnow().isoformat())

@app.route("/api/aeron/posts/<post_id>/poll", methods=["POST"])
def aeron_api_create_poll(post_id):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    post = db.session.get(Post, post_id)
    if not post or post.autor_id != user.id:
        return _aeron_auto_json_error("Publicação não encontrada ou sem permissões.", 404)
    if AeronPostPoll.query.filter_by(post_id=post_id).first():
        return _aeron_auto_json_error("Esta publicação já tem uma votação.")
    data = request.get_json(silent=True) or {}
    question = str(data.get("question") or "").strip()[:300]
    options = data.get("options")
    if not question or not isinstance(options, list) or not 2 <= len(options) <= 8:
        return _aeron_auto_json_error("A votação precisa de uma pergunta e entre 2 e 8 opções.")
    poll = AeronPostPoll(post_id=post_id, question=question,
                         multiple_choice=bool(data.get("multiple_choice", False)))
    db.session.add(poll)
    db.session.flush()
    for option in options:
        label = str(option or "").strip()[:160]
        if label:
            db.session.add(AeronPollOption(poll_id=poll.id, label=label))
    if AeronPollOption.query.filter_by(poll_id=poll.id).count() < 2:
        db.session.rollback()
        return _aeron_auto_json_error("Indica pelo menos duas opções válidas.")
    db.session.commit()
    return jsonify(status="ok", poll_id=poll.id), 201

@app.route("/api/aeron/polls/<int:poll_id>/vote", methods=["POST"])
def aeron_api_vote_poll(poll_id):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    poll = db.session.get(AeronPostPoll, poll_id)
    if not poll or (poll.expires_at and poll.expires_at <= datetime.utcnow()):
        return _aeron_auto_json_error("Votação indisponível.", 404)
    data = request.get_json(silent=True) or {}
    try:
        option_id = int(data.get("option_id"))
    except (TypeError, ValueError):
        return _aeron_auto_json_error("Opção inválida.")
    option = db.session.get(AeronPollOption, option_id)
    if not option or option.poll_id != poll.id:
        return _aeron_auto_json_error("Opção inválida.")
    existing = AeronPollVote.query.filter_by(poll_id=poll.id, user_id=user.id).first()
    if existing and not poll.multiple_choice:
        return _aeron_auto_json_error("Já votaste nesta votação.")
    if AeronPollVote.query.filter_by(poll_id=poll.id, user_id=user.id, option_id=option.id).first():
        return _aeron_auto_json_error("Já votaste nesta opção.")
    db.session.add(AeronPollVote(poll_id=poll.id, option_id=option.id, user_id=user.id))
    db.session.commit()
    options = AeronPollOption.query.filter_by(poll_id=poll.id).all()
    return jsonify(status="ok", results=[
        {"option_id": o.id, "label": o.label,
         "votes": AeronPollVote.query.filter_by(poll_id=poll.id, option_id=o.id).count()}
        for o in options
    ])

@app.route("/api/aeron/coins/transactions", methods=["GET"])
def aeron_api_coin_history():
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    rows = AeronCoinTransaction.query.filter_by(user_id=user.id).order_by(AeronCoinTransaction.created_at.desc()).limit(100).all()
    return jsonify(status="ok", balance=int(user.moedas or 0), transactions=[
        {"amount": r.amount, "balance_after": r.balance_after, "reason": r.reason,
         "source": r.source, "date": r.created_at.isoformat()} for r in rows
    ])

@app.route("/api/aeron/admin/users/<int:user_id>/coins", methods=["POST"])
def aeron_api_admin_adjust_coins(user_id):
    admin = _aeron_current_user()
    if not _aeron_is_admin(admin):
        return _aeron_auto_json_error("Acesso reservado à administração.", 403)
    target = db.session.get(User, user_id)
    if not target:
        return _aeron_auto_json_error("Utilizador não encontrado.", 404)
    data = request.get_json(silent=True) or {}
    try:
        amount = int(data.get("amount"))
    except (TypeError, ValueError):
        return _aeron_auto_json_error("Quantidade inválida.")
    if amount == 0 or abs(amount) > 100000:
        return _aeron_auto_json_error("A quantidade deve estar entre -100000 e 100000, exceto zero.")
    if int(target.moedas or 0) + amount < 0:
        return _aeron_auto_json_error("O saldo não pode ficar negativo.")
    _aeron_log_coin_change(target, amount, data.get("reason") or "Ajuste administrativo", "admin", admin.id)
    db.session.commit()
    return jsonify(status="ok", balance=target.moedas)

def _aeron_can_create_promo(user):
    return bool(user and (user.id == 1 or user.role in ("admin", "verified", "creator")))

@app.route("/api/aeron/promos", methods=["POST"])
def aeron_api_create_promo():
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    if not _aeron_can_create_promo(user):
        return _aeron_auto_json_error("Só contas verificadas, criadores e administradores podem criar códigos.", 403)
    if AeronPromoCode.query.filter_by(creator_id=user.id).count() >= 10:
        return _aeron_auto_json_error("Atingiste o limite de 10 códigos.")
    data = request.get_json(silent=True) or {}
    code_value = re.sub(r"[^A-Z0-9_-]", "", str(data.get("code") or "").upper())[:40]
    try:
        coins = int(data.get("coins"))
        max_uses = int(data.get("max_uses", 1))
    except (TypeError, ValueError):
        return _aeron_auto_json_error("Quantidade de moedas ou utilizações inválida.")
    if len(code_value) < 4 or not 1 <= coins <= 100000 or not 1 <= max_uses <= 10000:
        return _aeron_auto_json_error("Código, moedas ou limite de utilizações inválido.")
    if AeronPromoCode.query.filter_by(code=code_value).first():
        return _aeron_auto_json_error("Esse código já existe.")
    expires = None
    if data.get("expires_at"):
        try:
            expires = datetime.fromisoformat(str(data["expires_at"]).replace("Z", "+00:00")).replace(tzinfo=None)
        except ValueError:
            return _aeron_auto_json_error("Data de validade inválida.")
    promo = AeronPromoCode(code=code_value, creator_id=user.id, coins=coins, max_uses=max_uses, expires_at=expires)
    db.session.add(promo)
    db.session.commit()
    return jsonify(status="ok", code=promo.code, coins=promo.coins, max_uses=promo.max_uses), 201

@app.route("/api/aeron/promos/redeem", methods=["POST"])
def aeron_api_redeem_promo():
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    data = request.get_json(silent=True) or {}
    code_value = str(data.get("code") or "").strip().upper()
    promo = AeronPromoCode.query.filter_by(code=code_value, active=True).with_for_update().first()
    if not promo or (promo.expires_at and promo.expires_at <= datetime.utcnow()) or promo.uses >= promo.max_uses:
        return _aeron_auto_json_error("Código inválido, expirado ou sem utilizações disponíveis.", 404)
    if AeronPromoRedemption.query.filter_by(promo_id=promo.id, user_id=user.id).first():
        return _aeron_auto_json_error("Já resgataste este código.")
    promo.uses += 1
    db.session.add(AeronPromoRedemption(promo_id=promo.id, user_id=user.id))
    _aeron_log_coin_change(user, promo.coins, "Código promocional " + promo.code, "promo")
    db.session.commit()
    return jsonify(status="ok", coins_received=promo.coins, balance=user.moedas)

@app.route("/api/aeron/verification/apply", methods=["POST"])
def aeron_api_verification_apply():
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    if user.role in ("admin", "verified", "creator"):
        return _aeron_auto_json_error("A tua conta já possui um cargo especial.")
    existing = AeronVerificationApplication.query.filter_by(user_id=user.id, status="pending").first()
    if existing:
        return _aeron_auto_json_error("Já tens uma candidatura pendente.")
    data = request.get_json(silent=True) or {}
    justification = str(data.get("justification") or "").strip()
    links = str(data.get("public_links") or "").strip()[:2000]
    if len(justification) < 40 or len(justification) > 5000:
        return _aeron_auto_json_error("A justificação deve ter entre 40 e 5000 caracteres.")
    db.session.add(AeronVerificationApplication(user_id=user.id, justification=justification, public_links=links))
    db.session.commit()
    return jsonify(status="ok", message="Candidatura submetida."), 201

@app.route("/api/aeron/admin/verification", methods=["GET"])
def aeron_api_admin_verification_list():
    admin = _aeron_current_user()
    if not _aeron_is_admin(admin):
        return _aeron_auto_json_error("Acesso reservado à administração.", 403)
    rows = AeronVerificationApplication.query.order_by(AeronVerificationApplication.created_at.asc()).limit(200).all()
    return jsonify(status="ok", applications=[
        {"id": r.id, "user_id": r.user_id, "username": getattr(db.session.get(User, r.user_id), "username", None),
         "justification": r.justification, "links": r.public_links, "status": r.status,
         "created_at": r.created_at.isoformat()} for r in rows
    ])

@app.route("/api/aeron/admin/verification/<int:application_id>/review", methods=["POST"])
def aeron_api_admin_verification_review(application_id):
    admin = _aeron_current_user()
    if not _aeron_is_admin(admin):
        return _aeron_auto_json_error("Acesso reservado à administração.", 403)
    application = db.session.get(AeronVerificationApplication, application_id)
    if not application or application.status != "pending":
        return _aeron_auto_json_error("Candidatura não encontrada ou já analisada.", 404)
    data = request.get_json(silent=True) or {}
    decision = str(data.get("decision") or "").lower()
    if decision not in ("approve", "reject"):
        return _aeron_auto_json_error("Decisão inválida.")
    application.status = "approved" if decision == "approve" else "rejected"
    application.reviewer_id = admin.id
    application.review_note = str(data.get("note") or "")[:500]
    application.reviewed_at = datetime.utcnow()
    if decision == "approve":
        target = db.session.get(User, application.user_id)
        if target:
            target.role = "verified"
            identity = AeronVerifiedIdentity.query.filter_by(user_id=target.id).first()
            if not identity:
                max_number = db.session.query(func.max(AeronVerifiedIdentity.public_number)).scalar() or 0
                db.session.add(AeronVerifiedIdentity(user_id=target.id, public_number=max_number + 1))
    db.session.commit()
    return jsonify(status="ok", decision=application.status)

@app.route("/api/aeron/verified/<int:number>", methods=["GET"])
def aeron_api_verified_lookup(number):
    identity = AeronVerifiedIdentity.query.filter_by(public_number=number).first()
    if not identity:
        return _aeron_auto_json_error("Identificação não encontrada.", 404)
    user = db.session.get(User, identity.user_id)
    return jsonify(status="ok", identity=f"#{identity.public_number:02d}", user=_aeron_json_user(user))

@app.route("/api/aeron/announcements", methods=["GET", "POST"])
def aeron_api_announcements():
    if request.method == "POST":
        admin = _aeron_current_user()
        if not _aeron_is_admin(admin):
            return _aeron_auto_json_error("Acesso reservado à administração.", 403)
        data = request.get_json(silent=True) or {}
        title = str(data.get("title") or "").strip()[:160]
        message = str(data.get("message") or "").strip()[:5000]
        if not title or not message:
            return _aeron_auto_json_error("Indica título e mensagem.")
        expires = None
        if data.get("expires_at"):
            try:
                expires = datetime.fromisoformat(str(data["expires_at"]).replace("Z", "+00:00")).replace(tzinfo=None)
            except ValueError:
                return _aeron_auto_json_error("Data de validade inválida.")
        item = AeronAnnouncement(admin_id=admin.id, title=title, message=message,
                                 pinned=bool(data.get("pinned", True)), expires_at=expires)
        db.session.add(item)
        db.session.commit()
        return jsonify(status="ok", id=item.id), 201
    now = datetime.utcnow()
    rows = AeronAnnouncement.query.filter_by(active=True).filter(
        or_(AeronAnnouncement.expires_at.is_(None), AeronAnnouncement.expires_at > now)
    ).order_by(AeronAnnouncement.pinned.desc(), AeronAnnouncement.created_at.desc()).limit(30).all()
    return jsonify(status="ok", announcements=[
        {"id": r.id, "title": r.title, "message": r.message, "pinned": r.pinned,
         "created_at": r.created_at.isoformat()} for r in rows
    ])

@app.route("/api/aeron/admin/announcements/<int:announcement_id>", methods=["DELETE", "PATCH"])
def aeron_api_admin_announcement_item(announcement_id):
    admin = _aeron_current_user()
    if not _aeron_is_admin(admin):
        return _aeron_auto_json_error("Acesso reservado à administração.", 403)
    item = db.session.get(AeronAnnouncement, announcement_id)
    if not item:
        return _aeron_auto_json_error("Aviso não encontrado.", 404)
    if request.method == "DELETE":
        item.active = False
    else:
        data = request.get_json(silent=True) or {}
        if "pinned" in data:
            item.pinned = bool(data["pinned"])
        if "active" in data:
            item.active = bool(data["active"])
    db.session.commit()
    return jsonify(status="ok")

@app.route("/api/aeron/app-version", methods=["GET", "POST"])
def aeron_api_app_version():
    if request.method == "POST":
        admin = _aeron_current_user()
        if not _aeron_is_admin(admin):
            return _aeron_auto_json_error("Acesso reservado à administração.", 403)
        data = request.get_json(silent=True) or {}
        platform = str(data.get("platform") or "desktop").lower()
        version = str(data.get("version") or "").strip()[:40]
        if platform not in ("desktop", "mobile") or not version:
            return _aeron_auto_json_error("Plataforma ou versão inválida.")
        download_url = _aeron_valid_release_url(data.get("download_url"))
        if data.get("download_url") and not download_url:
            return _aeron_auto_json_error("Link de atualização inválido.")
        AeronAppRelease.query.filter_by(platform=platform, active=True).update({"active": False})
        release = AeronAppRelease(platform=platform, version=version, download_url=download_url,
                                  changes=str(data.get("changes") or "")[:5000],
                                  mandatory=bool(data.get("mandatory", False)))
        db.session.add(release)
        db.session.commit()
        return jsonify(status="ok", version=release.version), 201
    platform = str(request.args.get("platform") or "desktop").lower()
    if platform not in ("desktop", "mobile"):
        return _aeron_auto_json_error("Plataforma inválida.")
    release = AeronAppRelease.query.filter_by(platform=platform, active=True).order_by(AeronAppRelease.created_at.desc()).first()
    if not release:
        return jsonify(status="ok", available=False)
    return jsonify(status="ok", available=True, version=release.version,
                   download_url=release.download_url, changes=release.changes,
                   mandatory=release.mandatory)

def _aeron_valid_release_url(value):
    value = str(value or "").strip()
    if not value:
        return None
    parsed = urlparse(value)
    if parsed.scheme != "https" or not parsed.netloc:
        return None
    return value[:1000]

@app.route("/api/aeron/presence", methods=["POST"])
def aeron_api_presence():
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    data = request.get_json(silent=True) or {}
    row = db.session.get(AeronPresence, user.id)
    if not row:
        row = AeronPresence(user_id=user.id)
        db.session.add(row)
    row.is_online = bool(data.get("online", True))
    row.last_seen = datetime.utcnow()
    typing_to = data.get("typing_to")
    row.is_typing_to = None
    row.typing_until = None
    if typing_to:
        try:
            target_id = int(typing_to)
            if target_id != user.id and db.session.get(User, target_id):
                row.is_typing_to = target_id
                row.typing_until = datetime.utcnow() + timedelta(seconds=8)
        except (TypeError, ValueError):
            pass
    db.session.commit()
    return jsonify(status="ok")

@app.route("/api/aeron/presence/<int:user_id>", methods=["GET"])
def aeron_api_presence_get(user_id):
    viewer = _aeron_current_user()
    if not viewer:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    target = db.session.get(User, user_id)
    if not target:
        return _aeron_auto_json_error("Utilizador não encontrado.", 404)
    # O estado só é exposto se o utilizador permitir mostrar a atividade pública.
    if not getattr(target, "mostrar_publicamente", True):
        return jsonify(status="ok", visible=False)
    row = db.session.get(AeronPresence, user_id)
    if not row:
        return jsonify(status="ok", online=False, last_seen=None, typing=False)
    now = datetime.utcnow()
    online = bool(row.is_online and row.last_seen >= now - timedelta(minutes=3))
    typing = bool(row.is_typing_to == viewer.id and row.typing_until and row.typing_until > now)
    return jsonify(status="ok", online=online, last_seen=row.last_seen.isoformat(), typing=typing)

@app.route("/api/aeron/clubs/<slug>/invite", methods=["POST"])
def aeron_api_club_invite(slug):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    club = AutoClub.query.filter_by(slug=slug).first()
    if not club:
        return _aeron_auto_json_error("Clube não encontrado.", 404)
    if not _aeron_club_member(club.id, user.id):
        return _aeron_auto_json_error("Tens de pertencer ao clube para convidar.", 403)
    data = request.get_json(silent=True) or {}
    try:
        invitee_id = int(data.get("user_id"))
    except (TypeError, ValueError):
        return _aeron_auto_json_error("Utilizador inválido.")
    if invitee_id == user.id or not db.session.get(User, invitee_id) or _aeron_club_member(club.id, invitee_id):
        return _aeron_auto_json_error("Não é possível convidar esse utilizador.")
    existing = AeronClubInvite.query.filter_by(club_id=club.id, invitee_id=invitee_id, status="pending").first()
    if existing:
        return jsonify(status="ok", invite_id=existing.id)
    invite = AeronClubInvite(club_id=club.id, inviter_id=user.id, invitee_id=invitee_id)
    db.session.add(invite)
    db.session.commit()
    return jsonify(status="ok", invite_id=invite.id), 201

@app.route("/api/aeron/club-invites", methods=["GET"])
def aeron_api_club_invites():
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    rows = AeronClubInvite.query.filter_by(invitee_id=user.id, status="pending").order_by(AeronClubInvite.created_at.desc()).all()
    return jsonify(status="ok", invites=[
        {"id": r.id, "club_id": r.club_id, "club": getattr(db.session.get(AutoClub, r.club_id), "name", None),
         "inviter": getattr(db.session.get(User, r.inviter_id), "username", None)}
        for r in rows
    ])

@app.route("/api/aeron/club-invites/<int:invite_id>/respond", methods=["POST"])
def aeron_api_club_invite_respond(invite_id):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    invite = db.session.get(AeronClubInvite, invite_id)
    if not invite or invite.invitee_id != user.id or invite.status != "pending":
        return _aeron_auto_json_error("Convite não encontrado.", 404)
    action = str((request.get_json(silent=True) or {}).get("action") or "").lower()
    if action not in ("accept", "reject"):
        return _aeron_auto_json_error("Ação inválida.")
    invite.status = "accepted" if action == "accept" else "rejected"
    invite.answered_at = datetime.utcnow()
    if action == "accept" and not _aeron_club_member(invite.club_id, user.id):
        db.session.add(AutoClubMember(club_id=invite.club_id, user_id=user.id, role="member"))
        db.session.add(AeronClubActivity(club_id=invite.club_id, actor_id=user.id,
                                         activity_type="member_joined", details="Entrou através de convite"))
    db.session.commit()
    return jsonify(status="ok", invite_status=invite.status)

@app.route("/api/aeron/voice-rooms", methods=["GET", "POST"])
def aeron_api_voice_rooms():
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    if request.method == "POST":
        data = request.get_json(silent=True) or {}
        title = str(data.get("title") or "").strip()[:120]
        visibility = str(data.get("visibility") or "friends").lower()
        if not title or visibility not in ("public", "private", "friends", "club"):
            return _aeron_auto_json_error("Nome ou privacidade inválidos.")
        club_id = data.get("club_id")
        if club_id:
            try:
                club_id = int(club_id)
            except (TypeError, ValueError):
                return _aeron_auto_json_error("Clube inválido.")
            if not _aeron_club_member(club_id, user.id):
                return _aeron_auto_json_error("Tens de pertencer ao clube.", 403)
        room = AeronVoiceRoom(id=str(uuid.uuid4()), owner_id=user.id, club_id=club_id,
                              title=title, visibility=visibility)
        db.session.add(room)
        db.session.add(AeronVoiceRoomMember(room_id=room.id, user_id=user.id))
        db.session.commit()
        return jsonify(status="ok", room_id=room.id), 201
    rooms = AeronVoiceRoom.query.filter_by(active=True).order_by(AeronVoiceRoom.created_at.desc()).limit(50).all()
    return jsonify(status="ok", rooms=[
        {"id": r.id, "title": r.title, "visibility": r.visibility,
         "owner": getattr(db.session.get(User, r.owner_id), "username", None),
         "participants": AeronVoiceRoomMember.query.filter_by(room_id=r.id, left_at=None).count()}
        for r in rooms if r.visibility == "public" or r.owner_id == user.id
        or (r.club_id and _aeron_club_member(r.club_id, user.id))
    ])

@app.route("/api/aeron/voice-rooms/<room_id>/join", methods=["POST"])
def aeron_api_voice_room_join(room_id):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    room = db.session.get(AeronVoiceRoom, room_id)
    if not room or not room.active:
        return _aeron_auto_json_error("Sala indisponível.", 404)
    if room.visibility == "private" and room.owner_id != user.id:
        return _aeron_auto_json_error("Esta sala é privada.", 403)
    if room.visibility == "club" and (not room.club_id or not _aeron_club_member(room.club_id, user.id)):
        return _aeron_auto_json_error("Acesso reservado aos membros do clube.", 403)
    member = AeronVoiceRoomMember.query.filter_by(room_id=room.id, user_id=user.id).first()
    if not member:
        member = AeronVoiceRoomMember(room_id=room.id, user_id=user.id)
        db.session.add(member)
    member.left_at = None
    db.session.commit()
    return jsonify(status="ok", room_id=room.id,
                   participants=AeronVoiceRoomMember.query.filter_by(room_id=room.id, left_at=None).count())

@app.route("/api/aeron/voice-rooms/<room_id>/leave", methods=["POST"])
def aeron_api_voice_room_leave(room_id):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    member = AeronVoiceRoomMember.query.filter_by(room_id=room_id, user_id=user.id, left_at=None).first()
    if not member:
        return _aeron_auto_json_error("Não estás nesta sala.", 404)
    member.left_at = datetime.utcnow()
    db.session.commit()
    return jsonify(status="ok")


class AeronBirthdayDispatch(db.Model):
    __tablename__ = "aeron_birthday_dispatches"
    id = db.Column(db.Integer, primary_key=True)
    birthday_user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    friend_user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    birthday_year = db.Column(db.Integer, nullable=False)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    __table_args__ = (db.UniqueConstraint("birthday_user_id", "friend_user_id", "birthday_year",
                                           name="uq_aeron_birthday_dispatch"),)

class AeronClubPoll(db.Model):
    __tablename__ = "aeron_club_polls"
    id = db.Column(db.Integer, primary_key=True)
    club_id = db.Column(db.Integer, db.ForeignKey("aeron_auto_clubs.id"), nullable=False, index=True)
    creator_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    question = db.Column(db.String(300), nullable=False)
    expires_at = db.Column(db.DateTime, nullable=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronClubPollOption(db.Model):
    __tablename__ = "aeron_club_poll_options"
    id = db.Column(db.Integer, primary_key=True)
    poll_id = db.Column(db.Integer, db.ForeignKey("aeron_club_polls.id"), nullable=False, index=True)
    label = db.Column(db.String(160), nullable=False)

class AeronClubPollVote(db.Model):
    __tablename__ = "aeron_club_poll_votes"
    id = db.Column(db.Integer, primary_key=True)
    poll_id = db.Column(db.Integer, db.ForeignKey("aeron_club_polls.id"), nullable=False, index=True)
    option_id = db.Column(db.Integer, db.ForeignKey("aeron_club_poll_options.id"), nullable=False)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    __table_args__ = (db.UniqueConstraint("poll_id", "user_id", name="uq_aeron_club_poll_user"),)

@app.route("/api/aeron/clubs/<slug>/polls", methods=["GET", "POST"])
def aeron_api_club_polls(slug):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    club = AutoClub.query.filter_by(slug=slug).first()
    if not club:
        return _aeron_auto_json_error("Clube não encontrado.", 404)
    member = _aeron_club_member(club.id, user.id)
    if not member:
        return _aeron_auto_json_error("Apenas membros podem consultar votações.", 403)
    if request.method == "POST":
        if member.role not in ("owner", "moderator"):
            return _aeron_auto_json_error("Só o proprietário ou moderadores podem criar votações.", 403)
        data = request.get_json(silent=True) or {}
        question = str(data.get("question") or "").strip()[:300]
        options = data.get("options")
        if not question or not isinstance(options, list) or not 2 <= len(options) <= 8:
            return _aeron_auto_json_error("Indica uma pergunta e entre 2 e 8 opções.")
        poll = AeronClubPoll(club_id=club.id, creator_id=user.id, question=question)
        db.session.add(poll)
        db.session.flush()
        for option in options:
            label = str(option or "").strip()[:160]
            if label:
                db.session.add(AeronClubPollOption(poll_id=poll.id, label=label))
        if AeronClubPollOption.query.filter_by(poll_id=poll.id).count() < 2:
            db.session.rollback()
            return _aeron_auto_json_error("A votação precisa de pelo menos duas opções válidas.")
        db.session.commit()
        return jsonify(status="ok", poll_id=poll.id), 201
    polls = AeronClubPoll.query.filter_by(club_id=club.id).order_by(AeronClubPoll.created_at.desc()).limit(50).all()
    result = []
    for poll in polls:
        options = AeronClubPollOption.query.filter_by(poll_id=poll.id).all()
        result.append({"id": poll.id, "question": poll.question,
                       "expires_at": poll.expires_at.isoformat() if poll.expires_at else None,
                       "options": [{"id": op.id, "label": op.label,
                                    "votes": AeronClubPollVote.query.filter_by(poll_id=poll.id, option_id=op.id).count()}
                                   for op in options]})
    return jsonify(status="ok", polls=result)

@app.route("/api/aeron/clubs/polls/<int:poll_id>/vote", methods=["POST"])
def aeron_api_club_poll_vote(poll_id):
    user = _aeron_current_user()
    if not user:
        return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    poll = db.session.get(AeronClubPoll, poll_id)
    if not poll or not _aeron_club_member(poll.club_id, user.id):
        return _aeron_auto_json_error("Votação não encontrada ou sem acesso.", 404)
    if poll.expires_at and poll.expires_at <= datetime.utcnow():
        return _aeron_auto_json_error("Esta votação terminou.", 400)
    data = request.get_json(silent=True) or {}
    try:
        option_id = int(data.get("option_id"))
    except (TypeError, ValueError):
        return _aeron_auto_json_error("Opção inválida.")
    option = db.session.get(AeronClubPollOption, option_id)
    if not option or option.poll_id != poll.id:
        return _aeron_auto_json_error("Opção inválida.")
    if AeronClubPollVote.query.filter_by(poll_id=poll.id, user_id=user.id).first():
        return _aeron_auto_json_error("Já votaste nesta votação.")
    db.session.add(AeronClubPollVote(poll_id=poll.id, option_id=option.id, user_id=user.id))
    db.session.commit()
    return jsonify(status="ok")

@app.route("/api/aeron/tasks/birthdays", methods=["POST"])
def aeron_api_daily_birthdays():
    # Agendar este endpoint uma vez por dia num cron externo. Não depende de
    # threads locais, pelo que funciona também com vários workers do Gunicorn.
    expected = os.environ.get("AERON_CRON_SECRET", "")
    supplied = request.headers.get("X-AERON-CRON", "")
    if not expected or not hmac.compare_digest(expected, supplied):
        return _aeron_auto_json_error("Não autorizado.", 401)
    today = datetime.utcnow().date()
    birthday_profiles = UserProfileExtra.query.filter(UserProfileExtra.birthday.isnot(None)).all()
    created = 0
    for profile in birthday_profiles:
        birthday = profile.birthday
        if birthday.month != today.month or birthday.day != today.day:
            continue
        birthday_user = db.session.get(User, profile.user_id)
        if not birthday_user or not getattr(birthday_user, "ativo", True):
            continue
        relations = AeronFriendship.query.filter(
            AeronFriendship.status == "accepted",
            or_(AeronFriendship.user_low_id == birthday_user.id,
                AeronFriendship.user_high_id == birthday_user.id)
        ).all()
        for relation in relations:
            friend_id = relation.user_high_id if relation.user_low_id == birthday_user.id else relation.user_low_id
            if AeronBirthdayDispatch.query.filter_by(
                birthday_user_id=birthday_user.id, friend_user_id=friend_id, birthday_year=today.year
            ).first():
                continue
            notification = Notification(
                id=str(uuid.uuid4()), user_id=friend_id, tipo="birthday",
                origem_id=birthday_user.id,
                mensagem=f"Hoje é o aniversário de {birthday_user.username}!"
            )
            db.session.add(notification)
            db.session.add(AeronBirthdayDispatch(
                birthday_user_id=birthday_user.id, friend_user_id=friend_id, birthday_year=today.year
            ))
            created += 1
    db.session.commit()
    return jsonify(status="ok", notifications_created=created)

# Criar apenas as tabelas novas, mantendo as tabelas e registos antigos.
try:
    with app.app_context():
        db.create_all()
except Exception:
    app.logger.exception("Falha ao criar as tabelas adicionais AERON.")
# ================= FIM DAS EXTENSÕES ADITIVAS =================


#================= START =================

# =====================================================
# AERON GROUPS - comunidades públicas e privadas
# =====================================================
class AeronCommunityGroup(db.Model):
    __tablename__ = "aeron_community_groups"
    id = db.Column(db.Integer, primary_key=True)
    name = db.Column(db.String(120), nullable=False)
    description = db.Column(db.Text, nullable=False, default="")
    visibility = db.Column(db.String(20), nullable=False, default="public")
    owner_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

class AeronCommunityGroupMember(db.Model):
    __tablename__ = "aeron_community_group_members"
    id = db.Column(db.Integer, primary_key=True)
    group_id = db.Column(db.Integer, db.ForeignKey("aeron_community_groups.id", ondelete="CASCADE"), nullable=False, index=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id", ondelete="CASCADE"), nullable=False, index=True)
    role = db.Column(db.String(20), nullable=False, default="member")
    status = db.Column(db.String(20), nullable=False, default="member")
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    __table_args__ = (db.UniqueConstraint("group_id", "user_id", name="uq_aeron_group_member"),)

class AeronCommunityGroupMessage(db.Model):
    __tablename__ = "aeron_community_group_messages"
    id = db.Column(db.Integer, primary_key=True)
    group_id = db.Column(db.Integer, db.ForeignKey("aeron_community_groups.id", ondelete="CASCADE"), nullable=False, index=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    body = db.Column(db.Text, nullable=False, default="")
    image_url = db.Column(db.String(1000), nullable=True)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)

# Cria apenas as novas tabelas de grupos; as tabelas existentes e os dados são preservados.
with app.app_context():
    db.create_all()


def _aeron_group_member(group_id, user_id):
    return AeronCommunityGroupMember.query.filter_by(group_id=group_id, user_id=user_id, status="member").first()

def _aeron_group_can_manage(group, user):
    return bool(user and (group.owner_id == user.id or _aeron_is_admin(user)))

@app.route("/api/aeron/groups", methods=["GET", "POST"])
def aeron_api_groups():
    user = _aeron_auto_user()
    if not user: return _aeron_auto_json_error("Inicia sessão para continuar.", 401)
    if request.method == "GET":
        groups = AeronCommunityGroup.query.order_by(AeronCommunityGroup.created_at.desc()).all()
        items=[]
        for g in groups:
            member=_aeron_group_member(g.id,user.id)
            pending=AeronCommunityGroupMember.query.filter_by(group_id=g.id,user_id=user.id,status="pending").first()
            if g.visibility == "private" and not member and not _aeron_group_can_manage(g,user):
                # Nome/descrição são listados para permitir pedido de entrada; mensagens ficam protegidas.
                pass
            items.append({"id":g.id,"name":g.name,"description":g.description,"visibility":g.visibility,"joined":bool(member),"pending":bool(pending),"owner":_aeron_group_can_manage(g,user),"member_count":AeronCommunityGroupMember.query.filter_by(group_id=g.id,status="member").count()})
        return jsonify(status="ok",items=items)
    data=request.get_json(silent=True) or {}
    name=str(data.get("name") or "").strip()[:120]; desc=str(data.get("description") or "").strip()[:3000]
    if len(name)<3 or len(desc)<10: return _aeron_auto_json_error("Indica um nome e uma descrição com pelo menos 10 caracteres.")
    visibility="private" if data.get("visibility")=="private" else "public"
    g=AeronCommunityGroup(name=name,description=desc,visibility=visibility,owner_id=user.id)
    db.session.add(g); db.session.flush(); db.session.add(AeronCommunityGroupMember(group_id=g.id,user_id=user.id,role="owner",status="member")); db.session.commit()
    return jsonify(status="ok",id=g.id),201

@app.route("/api/aeron/groups/<int:group_id>", methods=["GET","DELETE"])
def aeron_api_group_detail(group_id):
    user=_aeron_auto_user()
    if not user: return _aeron_auto_json_error("Inicia sessão para continuar.",401)
    g=db.session.get(AeronCommunityGroup,group_id)
    if not g: return _aeron_auto_json_error("Grupo não encontrado.",404)
    member=_aeron_group_member(g.id,user.id)
    if request.method=="DELETE":
        if not _aeron_group_can_manage(g,user): return _aeron_auto_json_error("Só o proprietário ou um administrador pode apagar o grupo.",403)
        AeronCommunityGroupMessage.query.filter_by(group_id=g.id).delete(synchronize_session=False)
        AeronCommunityGroupMember.query.filter_by(group_id=g.id).delete(synchronize_session=False)
        db.session.delete(g); db.session.commit(); return jsonify(status="ok")
    if g.visibility=="private" and not member and not _aeron_group_can_manage(g,user): return _aeron_auto_json_error("Este grupo é privado.",403)
    msgs=AeronCommunityGroupMessage.query.filter_by(group_id=g.id).order_by(AeronCommunityGroupMessage.created_at.asc()).limit(200).all()
    return jsonify(status="ok",group={"id":g.id,"name":g.name,"description":g.description,"visibility":g.visibility},messages=[{"id":m.id,"user_id":m.user_id,"username":(db.session.get(User,m.user_id).username if db.session.get(User,m.user_id) else "utilizador"),"body":m.body,"image_url":m.image_url,"created_at":m.created_at.isoformat(),"can_delete":bool(m.user_id==user.id or _aeron_group_can_manage(g,user))} for m in msgs])

@app.route("/api/aeron/groups/<int:group_id>/join",methods=["POST"])
def aeron_api_group_join(group_id):
    user=_aeron_auto_user()
    if not user:return _aeron_auto_json_error("Inicia sessão para continuar.",401)
    g=db.session.get(AeronCommunityGroup,group_id)
    if not g:return _aeron_auto_json_error("Grupo não encontrado.",404)
    existing=AeronCommunityGroupMember.query.filter_by(group_id=g.id,user_id=user.id).first()
    if existing and existing.status=="member":return jsonify(status="ok",joined=True)
    if g.visibility=="private":return _aeron_auto_json_error("Este grupo é privado. Envia um pedido de acesso.",403)
    if existing: existing.status="member"
    else: db.session.add(AeronCommunityGroupMember(group_id=g.id,user_id=user.id,status="member"))
    db.session.commit();return jsonify(status="ok",joined=True)

@app.route("/api/aeron/groups/<int:group_id>/request",methods=["POST"])
def aeron_api_group_request(group_id):
    user=_aeron_auto_user()
    if not user:return _aeron_auto_json_error("Inicia sessão para continuar.",401)
    g=db.session.get(AeronCommunityGroup,group_id)
    if not g:return _aeron_auto_json_error("Grupo não encontrado.",404)
    if g.visibility!="private":return _aeron_auto_json_error("Este grupo é público; podes entrar diretamente.")
    existing=AeronCommunityGroupMember.query.filter_by(group_id=g.id,user_id=user.id).first()
    if existing and existing.status=="member":return _aeron_auto_json_error("Já és membro deste grupo.")
    if existing: existing.status="pending"
    else: db.session.add(AeronCommunityGroupMember(group_id=g.id,user_id=user.id,status="pending"))
    db.session.commit();return jsonify(status="ok",pending=True),201

@app.route("/api/aeron/groups/<int:group_id>/requests",methods=["GET","POST"])
def aeron_api_group_requests(group_id):
    user=_aeron_auto_user()
    if not user:return _aeron_auto_json_error("Inicia sessão para continuar.",401)
    g=db.session.get(AeronCommunityGroup,group_id)
    if not g:return _aeron_auto_json_error("Grupo não encontrado.",404)
    if not _aeron_group_can_manage(g,user):return _aeron_auto_json_error("Só o proprietário ou um administrador pode gerir pedidos.",403)
    if request.method=="GET":
        rows=AeronCommunityGroupMember.query.filter_by(group_id=g.id,status="pending").all()
        return jsonify(status="ok",items=[{"user_id":m.user_id,"username":(db.session.get(User,m.user_id).username if db.session.get(User,m.user_id) else "utilizador")} for m in rows])
    data=request.get_json(silent=True) or {};uid=data.get("user_id");action=data.get("action")
    try:uid=int(uid)
    except (TypeError,ValueError):return _aeron_auto_json_error("Utilizador inválido.")
    row=AeronCommunityGroupMember.query.filter_by(group_id=g.id,user_id=uid,status="pending").first()
    if not row:return _aeron_auto_json_error("Pedido pendente não encontrado.",404)
    if action=="accept":row.status="member"
    elif action=="reject":db.session.delete(row)
    else:return _aeron_auto_json_error("Ação inválida.")
    db.session.commit();return jsonify(status="ok")

@app.route("/api/aeron/groups/<int:group_id>/leave",methods=["POST"])
def aeron_api_group_leave(group_id):
    user=_aeron_auto_user()
    if not user:return _aeron_auto_json_error("Inicia sessão para continuar.",401)
    g=db.session.get(AeronCommunityGroup,group_id)
    if not g:return _aeron_auto_json_error("Grupo não encontrado.",404)
    m=AeronCommunityGroupMember.query.filter_by(group_id=g.id,user_id=user.id).first()
    if m and m.role=="owner":return _aeron_auto_json_error("O proprietário deve apagar o grupo ou transferir a propriedade.",409)
    if m:db.session.delete(m);db.session.commit()
    return jsonify(status="ok",joined=False)

@app.route("/api/aeron/groups/<int:group_id>/messages",methods=["POST"])
def aeron_api_group_message(group_id):
    user=_aeron_auto_user()
    if not user:return _aeron_auto_json_error("Inicia sessão para continuar.",401)
    g=db.session.get(AeronCommunityGroup,group_id)
    if not g:return _aeron_auto_json_error("Grupo não encontrado.",404)
    if not _aeron_group_member(g.id,user.id):return _aeron_auto_json_error("Só os membros podem participar.",403)
    data=request.get_json(silent=True) or {};body=str(data.get("body") or "").strip()[:5000];image=_aeron_auto_valid_url(data.get("image_url"))
    if not body and not image:return _aeron_auto_json_error("Escreve uma mensagem ou indica uma imagem.")
    decisao = _aeron_moderar_conteudo(user, body, "mensagem de grupo") if body else {"allowed": True}
    if not decisao.get("allowed", True):
        return _aeron_auto_json_error(decisao.get("message", "Conteúdo bloqueado pela moderação AERON."), 422)
    m=AeronCommunityGroupMessage(group_id=g.id,user_id=user.id,body=body,image_url=image);db.session.add(m);db.session.commit()
    return jsonify(status="ok",id=m.id),201

@app.route("/api/aeron/groups/<int:group_id>/messages/<int:message_id>", methods=["DELETE"])
def aeron_api_group_message_delete(group_id, message_id):
    user=_aeron_auto_user()
    if not user:return _aeron_auto_json_error("Inicia sessão para continuar.",401)
    group=db.session.get(AeronCommunityGroup,group_id)
    message=db.session.get(AeronCommunityGroupMessage,message_id)
    if not group or not message or message.group_id!=group_id:return _aeron_auto_json_error("Mensagem não encontrada.",404)
    if message.user_id!=user.id and not _aeron_group_can_manage(group,user):return _aeron_auto_json_error("Não tens permissão para apagar esta mensagem.",403)
    db.session.delete(message);db.session.commit();return jsonify(status="ok")

# =============================================================
# AERON AI MODERATION, WARNINGS, TEMPORARY PENALTIES & VERIFIED
# Extensão aditiva: não altera nem elimina tabelas existentes.
# =============================================================

class AeronModerationStrike(db.Model):
    __tablename__ = "aeron_moderation_strikes"
    id = db.Column(db.Integer, primary_key=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    category = db.Column(db.String(60), nullable=False)
    severity = db.Column(db.String(20), nullable=False, default="medium")
    reason = db.Column(db.String(500), nullable=False)
    source = db.Column(db.String(60), nullable=False)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow, index=True)
    suspended_until = db.Column(db.DateTime, nullable=True)

class AeronUserWarning(db.Model):
    __tablename__ = "aeron_user_warnings"
    id = db.Column(db.Integer, primary_key=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, index=True)
    admin_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=True)
    title = db.Column(db.String(160), nullable=False, default="Aviso da AERON")
    reason = db.Column(db.Text, nullable=False)
    created_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow, index=True)
    read_at = db.Column(db.DateTime, nullable=True)

class AeronVerifiedBadge(db.Model):
    __tablename__ = "aeron_verified_badges"
    id = db.Column(db.Integer, primary_key=True)
    user_id = db.Column(db.Integer, db.ForeignKey("users.id"), nullable=False, unique=True, index=True)
    verified_at = db.Column(db.DateTime, nullable=False, default=datetime.utcnow)
    reason = db.Column(db.String(120), nullable=False, default="1000 seguidores")


def _aeron_atualizar_selo_verificado(user):
    if not user:
        return False
    try:
        seguidores = Follow.query.filter_by(followed_id=user.id).count()
        selo = AeronVerifiedBadge.query.filter_by(user_id=user.id).first()
        if seguidores >= 1000 and not selo:
            db.session.add(AeronVerifiedBadge(user_id=user.id, reason="Atingiu 1000 seguidores"))
            db.session.commit()
            selo = True
        return bool(selo)
    except Exception:
        db.session.rollback()
        app.logger.exception("Falha ao atualizar selo verificado do utilizador %s", user.id)
        return False


def _aeron_suspensao_ativa(user):
    strike = AeronModerationStrike.query.filter_by(user_id=user.id).filter(
        AeronModerationStrike.suspended_until.isnot(None),
        AeronModerationStrike.suspended_until > datetime.utcnow()
    ).order_by(AeronModerationStrike.suspended_until.desc()).first()
    return strike


def _aeron_moderar_conteudo(user, texto, origem):
    """Classifica texto antes da publicação/envio. Não analisa imagens/ficheiros."""
    if not user:
        return {"allowed": False, "message": "Sessão inválida."}
    suspensao = _aeron_suspensao_ativa(user)
    if suspensao:
        restante = max(1, int((suspensao.suspended_until - datetime.utcnow()).total_seconds() // 60))
        return {"allowed": False, "message": f"A tua conta está temporariamente impedida de publicar/enviar mensagens. Restam cerca de {restante} minutos."}
    texto = str(texto or "").strip()
    if not texto:
        return {"allowed": True}

    # Regras de bloqueio determinístico para ameaças graves e exploração sexual infantil.
    lower = texto.casefold()
    indicadores_criticos = (
        "nudes de menor", "nudes de menores", "pornografia infantil",
        "sexo com menor", "sexo com menores", "criança nua", "crianca nua",
        "crianças nuas", "criancas nuas", "child sexual abuse", "child porn",
        "sexual exploitation of a minor"
    )
    categoria = None
    severidade = None
    motivo = None
    if any(x in lower for x in indicadores_criticos):
        categoria, severidade, motivo = "sexual_content_minors", "critical", "Conteúdo relacionado com exploração sexual de menores é estritamente proibido."

    # A IA classifica linguagem abusiva, assédio, ameaças e conteúdo sexual explícito.
    api_key = (os.environ.get("GROQ_API_KEY") or os.environ.get("GROP_API_KEY") or "").strip()
    fail_open = os.environ.get("AERON_MODERATION_FAIL_OPEN", "false").strip().lower() in ("1", "true", "yes", "on")
    if categoria is None and not api_key and not fail_open:
        return {"allowed": False, "message": "A moderação AERON AI está temporariamente indisponível. O conteúdo não foi enviado; tenta novamente mais tarde."}
    if categoria is None and api_key:
        try:
            from openai import OpenAI
            client = OpenAI(api_key=api_key, base_url=os.environ.get("GROQ_API_URL", "https://api.groq.com/openai/v1").rstrip("/"), timeout=12.0, max_retries=0)
            modelo = os.environ.get("GROQ_MODERATION_MODEL", os.environ.get("GROQ_MODEL", "openai/gpt-oss-120b"))
            resposta = client.chat.completions.create(
                model=modelo,
                temperature=0,
                max_tokens=180,
                messages=[
                    {"role":"system","content":"És o classificador de segurança da rede social AERON. Analisa apenas o texto fornecido. Não confundas conversa educativa, notícia, denúncia ou apoio à vítima com promoção. Bloqueia: ameaças credíveis, assédio direcionado grave/repetido, discurso de ódio dirigido, pornografia/descrições sexuais explícitas, solicitação ou partilha de conteúdo sexual envolvendo menores. Para insulto ligeiro isolado usa warning. Responde APENAS JSON: {\"action\":\"allow|warning|block\",\"category\":\"none|harassment|hate|threat|explicit_sexual|sexual_content_minors\",\"severity\":\"low|medium|high|critical\",\"reason\":\"breve motivo em português\"}."},
                    {"role":"user","content":texto[:5000]}
                ]
            )
            raw = (resposta.choices[0].message.content or "").strip()
            raw = raw[raw.find("{"):raw.rfind("}")+1]
            result = json.loads(raw)
            action = result.get("action")
            category = str(result.get("category") or "none")[:60]
            severity = str(result.get("severity") or "low")[:20]
            motivo = str(result.get("reason") or "Conteúdo contrário às regras da comunidade.")[:500]
            if action == "allow":
                return {"allowed": True}
            if action == "warning":
                _aeron_registar_infracao(user, category, severity, motivo, origem, aplicar_suspensao=False)
                return {"allowed": True, "warning": True, "message": "Atenção: mantém uma comunicação respeitosa. Foi registado um aviso."}
            if action == "block":
                categoria = category
        except Exception as exc:
            app.logger.warning("AERON moderation unavailable (%s): %s", origem, str(exc)[:300])
            if not fail_open:
                return {"allowed": False, "message": "A moderação AERON AI está temporariamente indisponível. O conteúdo não foi enviado; tenta novamente mais tarde."}

    if categoria:
        _aeron_registar_infracao(user, categoria, severidade or "high", motivo or "Conteúdo proibido.", origem, aplicar_suspensao=True)
        return {"allowed": False, "message": "Conteúdo bloqueado pela moderação AERON AI: " + (motivo or "viola as regras da comunidade.")}
    return {"allowed": True}


def _aeron_moderar_imagem(user, ficheiro, origem):
    """Classifica imagens com modelo de visão Groq/OpenAI compatível.
    O ficheiro é enviado ao fornecedor configurado apenas porque a moderação
    multimodal foi pedida pelo operador da AERON. Requer GROQ_API_KEY e modelo
    de visão compatível; sem configuração, mantém a política fail-closed."""
    try:
        conteudo = ficheiro.read()
        ficheiro.seek(0)
        mime = (getattr(ficheiro, "mimetype", None) or "image/jpeg").split(";", 1)[0]
        if not mime.startswith("image/"):
            return {"allowed": False, "message": "Formato de imagem inválido."}
        return _aeron_moderar_imagem_bytes(user, conteudo, mime, origem)
    except Exception as exc:
        app.logger.warning("Falha na leitura da imagem para moderação: %s", str(exc)[:250])
        return {"allowed": False, "message": "Não foi possível analisar a imagem com segurança."}


def _aeron_moderar_imagem_bytes(user, conteudo, mime, origem):
    api_key = (os.environ.get("GROQ_API_KEY") or os.environ.get("GROP_API_KEY") or "").strip()
    fail_open = os.environ.get("AERON_MODERATION_FAIL_OPEN", "false").strip().lower() in ("1", "true", "yes", "on")
    if not api_key:
        return {"allowed": True} if fail_open else {"allowed": False, "message": "A moderação de imagens AERON AI não está configurada; a imagem não foi enviada."}
    try:
        from openai import OpenAI
        client = OpenAI(api_key=api_key, base_url=os.environ.get("GROQ_API_URL", "https://api.groq.com/openai/v1").rstrip("/"), timeout=20.0, max_retries=0)
        modelo = os.environ.get("AERON_VISION_MODERATION_MODEL", "meta-llama/llama-4-scout-17b-16e-instruct")
        data_uri = "data:" + mime + ";base64," + base64.b64encode(conteudo).decode("ascii")
        resposta = client.chat.completions.create(model=modelo, temperature=0, max_tokens=180, messages=[
            {"role":"system","content":"És o moderador visual da rede social AERON. Analisa a imagem, não a pessoa. Bloqueia pornografia explícita, nudez sexual explícita, exploração sexual de menores, violência gráfica extrema, ameaças visuais e conteúdo proibido. Não bloqueies imagens comuns, arte não explícita, saúde/educação ou contexto jornalístico legítimo. Responde APENAS JSON: {\"action\":\"allow|warning|block\",\"category\":\"none|explicit_sexual|sexual_content_minors|graphic_violence|harassment|other\",\"severity\":\"low|medium|high|critical\",\"reason\":\"motivo breve em português\"}. Se não conseguires determinar, usa warning em vez de block."},
            {"role":"user","content":[{"type":"text","text":"Classifica esta imagem segundo as regras AERON."},{"type":"image_url","image_url":{"url":data_uri}}]}
        ])
        raw=(resposta.choices[0].message.content or "").strip(); raw=raw[raw.find("{"):raw.rfind("}")+1]
        result=json.loads(raw); action=result.get("action"); cat=str(result.get("category") or "other")[:60]
        severity=str(result.get("severity") or "medium")[:20]; reason=str(result.get("reason") or "Imagem sinalizada pela moderação.")[:500]
        if action == "allow": return {"allowed":True}
        if action == "warning":
            _aeron_registar_infracao(user,cat,severity,reason,origem,aplicar_suspensao=False)
            return {"allowed":True,"warning":True,"message":"A imagem foi sinalizada para revisão."}
        _aeron_registar_infracao(user,cat,severity,reason,origem,aplicar_suspensao=True)
        return {"allowed":False,"message":"Imagem bloqueada pela moderação AERON AI: "+reason}
    except Exception as exc:
        app.logger.warning("Moderação visual indisponível (%s): %s",origem,str(exc)[:300])
        return {"allowed":True} if fail_open else {"allowed":False,"message":"A moderação visual AERON AI está indisponível. A imagem não foi enviada."}


def _aeron_moderar_anexo(user, caminho, tipo, mime, origem):
    if tipo == "image":
        with open(caminho, "rb") as f:
            class UploadProxy:
                mimetype = mime
                def read(self): return f.read()
                def seek(self, pos): return f.seek(pos)
            return _aeron_moderar_imagem(user, UploadProxy(), origem)
    # Áudio: transcrição para aplicar o mesmo classificador textual existente.
    api_key = (os.environ.get("GROQ_API_KEY") or os.environ.get("GROP_API_KEY") or "").strip()
    fail_open = os.environ.get("AERON_MODERATION_FAIL_OPEN", "false").strip().lower() in ("1", "true", "yes", "on")
    if not api_key:
        return {"allowed":True} if fail_open else {"allowed":False,"message":"A moderação de áudio AERON AI não está configurada; o áudio não foi enviado."}
    try:
        from openai import OpenAI
        client=OpenAI(api_key=api_key,base_url=os.environ.get("GROQ_API_URL","https://api.groq.com/openai/v1").rstrip("/"),timeout=30.0,max_retries=0)
        with open(caminho,"rb") as audio:
            transcricao=client.audio.transcriptions.create(model=os.environ.get("AERON_AUDIO_MODERATION_MODEL","whisper-large-v3-turbo"),file=audio)
        texto=(getattr(transcricao,"text","") or "").strip()
        return _aeron_moderar_conteudo(user,texto,origem+" (transcrição)")
    except Exception as exc:
        app.logger.warning("Moderação de áudio indisponível (%s): %s",origem,str(exc)[:300])
        return {"allowed":True} if fail_open else {"allowed":False,"message":"Não foi possível analisar o áudio com segurança; o envio foi cancelado."}


def _aeron_registar_infracao(user, categoria, severidade, motivo, origem, aplicar_suspensao=True):
    anteriores = AeronModerationStrike.query.filter_by(user_id=user.id).count()
    minutos = 0
    if aplicar_suspensao:
        if severidade == "critical": minutos = 1440
        elif severidade == "high": minutos = 60 if anteriores == 0 else 1440
        else: minutos = 10 if anteriores == 0 else 60 if anteriores == 1 else 1440
    ate = datetime.utcnow() + timedelta(minutes=minutos) if minutos else None
    strike = AeronModerationStrike(user_id=user.id, category=categoria, severity=severidade, reason=motivo[:500], source=origem, suspended_until=ate)
    db.session.add(strike)
    db.session.add(AeronUserWarning(user_id=user.id, title="Aviso de moderação AERON", reason=(motivo[:420] + (f" Suspensão temporária: {minutos} minutos." if minutos else " Foi registado um aviso preventivo."))))
    db.session.commit()


@app.route("/api/avisos", methods=["GET"])
def aeron_user_warnings_api():
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", error="Inicia sessão."), 401
    rows = AeronUserWarning.query.filter_by(user_id=user.id).order_by(AeronUserWarning.created_at.desc()).limit(100).all()
    return jsonify(status="ok", items=[{"id":w.id,"title":w.title,"reason":w.reason,"created_at":w.created_at.isoformat(),"read":bool(w.read_at)} for w in rows])

@app.route("/api/avisos/<int:warning_id>/read", methods=["POST"])
def aeron_user_warning_read(warning_id):
    user = mobile_user_atual()
    if not user:
        return jsonify(status="error", error="Inicia sessão."), 401
    row = AeronUserWarning.query.filter_by(id=warning_id,user_id=user.id).first()
    if not row:
        return jsonify(status="error", error="Aviso não encontrado."), 404
    row.read_at = datetime.utcnow(); db.session.commit()
    return jsonify(status="ok")

@app.route("/api/admin/avisos", methods=["POST"])
def aeron_admin_send_warning():
    admin = mobile_user_atual()
    if not admin or not _aeron_is_admin(admin):
        return jsonify(status="error", error="Apenas administradores podem enviar avisos."), 403
    data = request.get_json(silent=True) or {}
    try: target_id = int(data.get("user_id"))
    except (TypeError, ValueError): return jsonify(status="error", error="Indica um ID de utilizador válido."), 400
    target = db.session.get(User, target_id)
    if not target: return jsonify(status="error", error="Utilizador não encontrado."), 404
    title = str(data.get("title") or "Aviso da AERON").strip()[:160]
    reason = str(data.get("reason") or "").strip()[:3000]
    if len(reason) < 5: return jsonify(status="error", error="Escreve o motivo do aviso."), 400
    row = AeronUserWarning(user_id=target.id, admin_id=admin.id, title=title, reason=reason)
    db.session.add(row); db.session.commit()
    try:
        db.session.add(Notification(id=str(uuid.uuid4()), user_id=target.id, tipo="warning", origem_id=admin.id, mensagem=title))
        db.session.commit()
    except Exception:
        db.session.rollback()
    return jsonify(status="ok", warning_id=row.id, message="Aviso enviado."), 201

@app.route("/avisos", methods=["GET"])
def aeron_user_warnings_page():
    user = mobile_user_atual()
    if not user: return redirect("/mobile")
    rows = AeronUserWarning.query.filter_by(user_id=user.id).order_by(AeronUserWarning.created_at.desc()).limit(100).all()
    cards = "".join(f'<article style="background:#111c2d;border:1px solid #334155;border-radius:12px;padding:16px;margin:12px 0"><b>{escape(w.title)}</b><p style="white-space:pre-wrap">{escape(w.reason)}</p><small>{w.created_at.strftime("%d/%m/%Y %H:%M UTC")}</small></article>' for w in rows) or '<p>Não tens avisos.</p>'
    return f'<!doctype html><html lang="pt"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Avisos — AERON</title><body style="margin:0;background:#080d18;color:#edf4ff;font-family:Arial;padding:24px"><main style="max-width:850px;margin:auto"><a href="/desktop" style="color:#e7c96d">← Voltar à AERON</a><h1>🔔 Avisos</h1>{cards}</main></body></html>'

@app.route("/admin/avisos", methods=["GET"])
def aeron_admin_warnings_page():
    admin = mobile_user_atual()
    if not admin or not _aeron_is_admin(admin): return "Sem permissões", 403
    return """<!doctype html><html lang="pt"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Enviar avisos — AERON</title><body style="background:#080d18;color:#edf4ff;font-family:Arial;padding:25px"><main style="max-width:700px;margin:auto"><h1>Enviar aviso</h1><form id="f"><label>ID do utilizador<br><input name="user_id" type="number" required></label><p><label>Título<br><input name="title" value="Aviso da AERON" maxlength="160" style="width:100%"></label></p><label>Motivo / mensagem<br><textarea name="reason" required minlength="5" maxlength="3000" rows="6" style="width:100%"></textarea></label><p><button>Enviar aviso</button></p><output id="o"></output></form></main><script>document.getElementById("f").onsubmit=async e=>{e.preventDefault();let f=e.target;let r=await fetch("/api/admin/avisos",{method:"POST",credentials:"same-origin",headers:{"Content-Type":"application/json"},body:JSON.stringify(Object.fromEntries(new FormData(f)))});let d=await r.json();document.getElementById("o").textContent=d.message||d.error||"Erro";if(r.ok)f.reset()}</script></body></html>"""

# Create new extension tables safely. Existing tables/data are untouched.
try:
    with app.app_context():
        db.create_all()
except Exception:
    app.logger.exception("Falha ao criar tabelas de moderação/avisos/verificação AERON.")



# ============================================================
# AERON — ANEXOS, VISUALIZAÇÃO ÚNICA E APAGAR CONVERSA
# ============================================================

@app.route("/messages/upload", methods=["POST"])
def aeron_upload_message():
    user = mobile_user_atual()
    if not user:
        return jsonify(error="Inicia sessão."), 401
    try:
        to_user_id = int(request.form.get("to_user_id"))
    except (TypeError, ValueError):
        return jsonify(error="Destinatário inválido."), 400
    tipo = str(request.form.get("tipo") or "image").lower()
    view_once = str(request.form.get("view_once") or "0").lower() in ("1", "true", "yes")
    ficheiro = request.files.get("file")
    if tipo not in ("image", "audio") or not ficheiro or not ficheiro.filename:
        return jsonify(error="Anexo inválido."), 400
    destinatario = db.session.get(User, to_user_id)
    if not destinatario or user.id == to_user_id:
        return jsonify(error="Destinatário inválido."), 404
    if existe_bloqueio(user.id, to_user_id):
        return jsonify(error="Não é possível enviar anexos a este utilizador."), 403
    mime = (ficheiro.mimetype or "").lower().split(";", 1)[0].strip()
    extensao = os.path.splitext(ficheiro.filename)[1].lower()
    imagens = {"image/jpeg": ".jpg", "image/png": ".png", "image/webp": ".webp", "image/gif": ".gif"}
    audios = {"audio/webm": ".webm", "audio/ogg": ".ogg", "audio/mpeg": ".mp3", "audio/mp4": ".m4a", "audio/wav": ".wav", "audio/x-wav": ".wav", "video/webm": ".webm"}
    permitidos = imagens if tipo == "image" else audios
    if mime not in permitidos:
        return jsonify(error="Formato de ficheiro não permitido."), 415
    if view_once and tipo != "image":
        return jsonify(error="A visualização única está disponível apenas para fotografias."), 400
    menor, maior = sorted((user.id, to_user_id))
    conversa = MessageConversation.query.filter_by(user1_id=menor, user2_id=maior).first()
    if conversa and conversa.status == "blocked":
        return jsonify(error="Esta conversa está bloqueada."), 403
    if conversa and conversa.status == "pending" and conversa.requested_by_id != user.id:
        return jsonify(error="Tens de aceitar o pedido antes de responder."), 403
    # Respeitar privacidade de contas e estado de suspensão.
    if getattr(user, "banido", False) or getattr(user, "bloqueado", False):
        return jsonify(error="A tua conta não pode enviar mensagens."), 403
    nome = uuid.uuid4().hex + permitidos[mime]
    pasta = os.path.join(app.config.get("UPLOAD_FOLDER", UPLOAD_FOLDER), "messages")
    os.makedirs(pasta, exist_ok=True)
    caminho = os.path.join(pasta, nome)
    try:
        ficheiro.save(caminho)
        decisao_anexo = _aeron_moderar_anexo(user, caminho, tipo, mime, "anexo de mensagem privada")
        if decisao_anexo and not decisao_anexo.get("allowed", True):
            try: os.remove(caminho)
            except OSError: pass
            return jsonify(status="blocked", error=decisao_anexo.get("message", "O anexo viola as regras da comunidade."), moderation=decisao_anexo), 422
        relativo = "messages/" + nome
        msg = Message(id=str(uuid.uuid4()), from_user_id=user.id, to_user_id=to_user_id,
                      texto="", lida=False, tipo=tipo, media_url=relativo,
                      view_once=view_once, delivered_at=None)
        if conversa is None:
            conversa = MessageConversation(user1_id=menor, user2_id=maior,
                requested_by_id=user.id, status="pending")
            db.session.add(conversa)
        db.session.add(msg)
        db.session.commit()
        return jsonify(status="ok", message_id=msg.id), 201
    except Exception:
        db.session.rollback()
        try:
            if os.path.exists(caminho): os.remove(caminho)
        except OSError: pass
        app.logger.exception("Erro ao guardar anexo de mensagem")
        return jsonify(error="Não foi possível guardar o anexo."), 500

@app.route("/messages/media/<string:message_id>", methods=["GET"])
def aeron_serve_message_media(message_id):
    user = mobile_user_atual()
    if not user: return jsonify(error="Inicia sessão."), 401
    msg = db.session.get(Message, message_id)
    if not msg or user.id not in (msg.from_user_id, msg.to_user_id):
        return jsonify(error="Anexo não encontrado."), 404
    if existe_bloqueio(msg.from_user_id, msg.to_user_id):
        return jsonify(error="Anexo indisponível devido a um bloqueio."), 403
    if MessageHidden.query.filter_by(message_id=msg.id, user_id=user.id).first():
        return jsonify(error="Anexo indisponível."), 404
    if MessageDeletedForEveryone.query.filter_by(message_id=msg.id).first():
        return jsonify(error="Anexo apagado."), 404
    if msg.view_once and user.id == msg.from_user_id:
        return jsonify(error="O conteúdo de visualização única só pode ser aberto pelo destinatário."), 403
    if msg.view_once and msg.opened_at:
        return jsonify(error="Este conteúdo já foi aberto."), 410
    caminho_relativo = msg.media_url or ""
    if not caminho_relativo.startswith("messages/"):
        return jsonify(error="Anexo inválido."), 404
    pasta = os.path.join(app.config.get("UPLOAD_FOLDER", UPLOAD_FOLDER), "messages")
    nome = os.path.basename(caminho_relativo)
    if msg.view_once:
        msg.opened_at = datetime.utcnow()
        db.session.commit()
    return send_from_directory(pasta, nome, as_attachment=False, conditional=True, max_age=0)

@app.route("/messages/<string:message_id>/open-once", methods=["POST"])
def aeron_open_once_message(message_id):
    user = mobile_user_atual()
    if not user: return jsonify(error="Inicia sessão."), 401
    msg = db.session.get(Message, message_id)
    if not msg or user.id != msg.to_user_id or not msg.view_once:
        return jsonify(error="Conteúdo indisponível."), 404
    if msg.opened_at: return jsonify(error="Este conteúdo já foi aberto."), 410
    if MessageDeletedForEveryone.query.filter_by(message_id=msg.id).first():
        return jsonify(error="Conteúdo apagado."), 404
    return jsonify(status="ok", url="/messages/media/" + msg.id), 200

@app.route("/messages/conversation/<int:other_id>/delete-for-me", methods=["POST"])
def aeron_delete_conversation_for_me(other_id):
    user = mobile_user_atual()
    if not user: return jsonify(error="Inicia sessão."), 401
    if user.id == other_id: return jsonify(error="Conversa inválida."), 400
    ids = [m.id for m in Message.query.filter(db.or_(
        db.and_(Message.from_user_id == user.id, Message.to_user_id == other_id),
        db.and_(Message.from_user_id == other_id, Message.to_user_id == user.id))).all()]
    try:
        existentes = {x.message_id for x in MessageHidden.query.filter(
            MessageHidden.user_id == user.id, MessageHidden.message_id.in_(ids)).all()} if ids else set()
        for mid in ids:
            if mid not in existentes: db.session.add(MessageHidden(message_id=mid, user_id=user.id))
        db.session.commit()
        return jsonify(status="ok"), 200
    except Exception:
        db.session.rollback(); app.logger.exception("Erro ao ocultar conversa")
        return jsonify(error="Não foi possível apagar a conversa."), 500

# ============================================================
# MIGRAÇÃO ADITIVA: acrescenta apenas colunas novas, sem apagar dados.
# ============================================================
def _aeron_migrate_message_columns():
    additions = {
        "messages": {
            "delivered_at": "TIMESTAMP NULL", "read_at": "TIMESTAMP NULL",
            "tipo": "VARCHAR(20) NOT NULL DEFAULT 'text'", "media_url": "VARCHAR(500) NULL",
            "view_once": "BOOLEAN NOT NULL DEFAULT FALSE", "opened_at": "TIMESTAMP NULL"
        },
        "likes": {"emoji": "VARCHAR(16) NOT NULL DEFAULT '👍'"},
        "message_reports": {"context": "TEXT NULL"}
    }
    inspector = inspect(db.engine)
    tabelas = set(inspector.get_table_names())
    with db.engine.begin() as conn:
        for tabela, colunas in additions.items():
            if tabela not in tabelas: continue
            existentes = {c["name"] for c in inspect(db.engine).get_columns(tabela)}
            for coluna, definicao in colunas.items():
                if coluna not in existentes:
                    conn.execute(text(f'ALTER TABLE "{tabela}" ADD COLUMN "{coluna}" {definicao}'))

# Executar migração aditiva depois de a função estar definida (também em WSGI/Render).
try:
    with app.app_context():
        db.create_all()
        _aeron_migrate_message_columns()
except Exception:
    app.logger.exception("Falha na migração aditiva do sistema de mensagens AERON.")

if __name__ == "__main__":
    with app.app_context():
        db.create_all()
        _aeron_migrate_message_columns()

    port = int(os.environ.get("PORT", 10000))
    app.run(host="0.0.0.0", port=port)
