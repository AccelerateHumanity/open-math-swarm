cd /home/user/open-math-swarm/work/q05/scratch/Kourovka_21_2
until python3 ../../../../cloud/run.py 900 gap -q dump2.g > tables.txt 2>err.txt; do sleep 5; done; echo ok >> err.txt
