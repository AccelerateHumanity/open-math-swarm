cd "$(dirname "$0")"; ls -Sr g | while read f; do ./per g/$f 20; done > res.txt 2>&1
