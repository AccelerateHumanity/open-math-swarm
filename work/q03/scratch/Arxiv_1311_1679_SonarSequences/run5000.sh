cd /home/user/open-math-swarm/work/q03/scratch/Arxiv_1311_1679_SonarSequences
./gen 5000 > g5000.txt
grep -c NOTFOUND g5000.txt
./ver < g5000.txt | tail -3
cut -d: -f1 g5000.txt | awk '{print $2}' | sort | uniq -c
