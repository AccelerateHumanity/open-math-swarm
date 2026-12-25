#!/bin/bash
G=/root/lab/tmp/nauty/pynauty-2.8.8.1/src/nauty2_8_8/geng
$G -cq 9 | /root/lab/tmp/domfilter > /root/lab/tmp/surv9.txt
$G -cq 10 | /root/lab/tmp/domfilter > /root/lab/tmp/surv10.txt
wc -l /root/lab/tmp/surv9.txt /root/lab/tmp/surv10.txt
