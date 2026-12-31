#!/usr/bin/env bash
# 用临时 PAT 推送 folk 分支（token 只经 stdin/env 传入，不落盘）
#
# 用法：
#   GH_PAT=github_pat_xxx bash tools/push-folk.sh
# 或用文件（推完立刻删除该文件）：
#   bash tools/push-folk.sh /tmp/token.txt
set -euo pipefail

REPO_DIR="/home/user"
BRANCH="folk"

TOKEN="${GH_PAT:-}"
if [ -z "$TOKEN" ] && [ -n "${1:-}" ] && [ -f "$1" ]; then
  TOKEN="$(tr -d '\r\n' < "$1")"
fi
if [ -z "$TOKEN" ]; then
  echo "缺少 token：请用 GH_PAT=... 或传一个含 token 的文件路径" >&2
  exit 1
fi

cd "$REPO_DIR"

# 只在本条命令内注入认证头，不写入 .git/config
AUTH="$(printf 'x-access-token:%s' "$TOKEN" | base64 -w0)"
git -c http.extraHeader="AUTHORIZATION: basic $AUTH" push origin "$BRANCH"

unset TOKEN AUTH
echo
echo "推送完成，远端状态："
git ls-remote origin "refs/heads/$BRANCH"
echo
echo "本地 HEAD: $(git rev-parse --short HEAD)"
echo "提醒：用完请立即到 GitHub 吊销该 token。"
