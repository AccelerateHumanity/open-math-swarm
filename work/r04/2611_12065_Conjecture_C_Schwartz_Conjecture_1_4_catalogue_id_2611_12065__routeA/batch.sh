#!/bin/sh
# batch.sh TAG "jobs lines": runs annealer jobs, logs best values
tag=$1; shift
printf '%s\n' "$@" | xargs -P 2 -L1 sh -c './anneal $0 $1 $2 $3 $4 $5 $6 > /root/lab/tmp/sch/'$tag'_$0_$1_$2.txt 2>> /root/lab/tmp/sch/'$tag'.log'
