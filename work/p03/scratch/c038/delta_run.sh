set -e
for p in "$@"; do
python3 delta_gen2.py $p /root/lab/tmp/dlt/h$p.bin
/root/lab/tmp/dlt/scan /root/lab/tmp/dlt/h$p.bin > /root/lab/tmp/dlt/hits$p.txt
echo "p=$p hits: $(wc -l < /root/lab/tmp/dlt/hits$p.txt)"
done
