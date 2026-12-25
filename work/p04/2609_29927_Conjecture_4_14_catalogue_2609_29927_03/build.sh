#!/bin/sh
# build.sh OUT part... : concatenates the parts into one file
out=$1; shift
sed '$d' partA.lean > $out
cat "$@" >> $out
echo "
end Swarm" >> $out
