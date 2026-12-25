# usage: scan.sh rounds "m p K d" ... ; runs jobs concurrently, one thread each
R=$1; shift; D=../workspace/logs
for a in "$@"; do f=$D/p2_"${a// /_}"_${KAP:-0.1}.log; ( timeout 100 ../.venv/Scripts/python -u p2_sdp.py $a $R ${TB:-1e-3} > "$f" 2>&1 ) & done; wait
for a in "$@"; do f=$D/p2_"${a// /_}"_${KAP:-0.1}.log; echo "== $a"; grep "  it" "$f" | tail -1; tail -n +2 "$f" | grep "   k" | awk "{printf \"%s \", \$NF} END {print \"\"}"; done
