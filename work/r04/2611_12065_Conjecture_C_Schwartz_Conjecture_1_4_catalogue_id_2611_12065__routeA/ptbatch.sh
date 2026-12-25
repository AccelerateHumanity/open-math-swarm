#!/bin/sh
# ptbatch.sh TAG "a b seed secs T0 T1 K" ... 
tag=$1; shift
printf '%s\n' "$@" | xargs -P 2 -L1 sh -c './pt $0 $1 $2 $3 $4 $5 $6 > /root/lab/tmp/sch/'$tag'_$0_$1_$2.txt 2>> /root/lab/tmp/sch/'$tag'.log'
