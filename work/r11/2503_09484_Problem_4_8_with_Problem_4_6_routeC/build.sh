D=$(dirname $0)
( cat $D/part1.lean $D/part2.lean; echo "set_option maxRecDepth 100000 in"; echo "/-- certificate for all partitions of 46, produced by gencert.py -/"; echo "def cert46 : Cert :="; echo "  open Cert in"; sed 's/ (B/\n (B/g' /root/lab/tmp/c46.txt | awk '{if(length(l $0)>110){print "  " l; l=$0}else l=l $0} END{print "  " l}'; cat $D/part3.lean ) > $D/solution.lean
