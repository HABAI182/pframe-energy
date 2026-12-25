export KAP=0.01
for a in "3 7 7 6" "3 7 7 7" "3 7 8 7" "7 5 4 8" "7 5 5 8" "7 5 6 8" "6 5 7 8" "6 5 8 8" "6 5 8 7"; do timeout 420 ../.venv/Scripts/python -u p2_sdp.py $a 9 1e-3 > ../workspace/logs/final_"${a// /_}".log 2>&1 & done; wait
grep -H "  it" ../workspace/logs/final_*.log | tail -100
