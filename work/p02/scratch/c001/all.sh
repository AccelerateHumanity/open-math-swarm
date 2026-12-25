bash b3.sh > b3.log 2>&1
timeout 420 ./arcdel 3 > arc.log 2>&1
python3 defect.py > defect.log 2>&1
