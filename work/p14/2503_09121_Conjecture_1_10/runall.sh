#!/bin/bash
for cfg in "14 3" "15 3" "16 3" "14 4" "15 4" "16 4" "14 5" "15 5" "16 5" "14 6" "15 6" "17 3"; do
  set -- $cfg; s=$(date +%s); /root/lab/tmp/exh $1 $2; echo "  time $(( $(date +%s)-s ))s"
done
