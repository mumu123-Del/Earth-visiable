#!/bin/bash
export PATH="$HOME/.elan/bin:$PATH"
cd "$HOME/nse" || exit 1
echo "=== lake build --help (jobs) ==="
lake build --help 2>&1 | grep -i -B1 -A1 -E 'job|thread|parallel' | head -n 12
echo "=== state before relaunch ==="
ls -la "$HOME"/*.txt "$HOME"/*.log 2>/dev/null
pgrep -a lake; pgrep -c lean
if [ -f "$HOME/timeline.txt" ] && grep -q BUILD_EXIT "$HOME/timeline.txt"; then mv -f "$HOME/timeline.txt" "$HOME/timeline_attempt1.txt"; fi
if [ -f "$HOME/build.log" ]; then mv -f "$HOME/build.log" "$HOME/build_attempt1.log"; fi
echo "START_BUILD $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
setsid -f nohup bash -c 'cd "$HOME/nse" && export PATH="$HOME/.elan/bin:$PATH" && lake build > "$HOME/build.log" 2>&1; echo "BUILD_EXIT=$? $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"' >/dev/null 2>&1
sleep 25
echo "=== build.log after 25s ==="; tail -n 6 "$HOME/build.log" | cut -c 1-160
echo "lean procs: $(pgrep -c lean || echo 0)"; echo "timeline:"; cat "$HOME/timeline.txt"
echo "=== Comparator README head ==="; sed -n '1,110p' .lake/packages/Comparator/README.md | cut -c 1-220
