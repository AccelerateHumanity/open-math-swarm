cd /home/user/open-math-swarm/work/q03/scratch/Arxiv_1311_1679_SonarSequences
./gen2 2000 20 > g2000.txt
grep NOTFOUND g2000.txt | tr '\n' ' '; echo
./ver < g2000.txt | tail -3
