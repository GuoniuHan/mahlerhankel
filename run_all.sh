#!/bin/sh
# run_all.sh -- reruns every runnable program of this repository and writes its output to partX/out/<program>.out.
# Usage: sh run_all.sh        (the parts run in parallel; about 25 minutes on 24 cores)
# Each program is run from its own folder (the programs load ../lib/hfrac.sage and the files of their folder).
ROOT=$(cd "$(dirname "$0")" && pwd)

run() {   # run <part> <outname> <command...>
  part=$1; name=$2; shift 2
  ( cd "$ROOT/$part" && "$@" > "out/$name.out" 2>&1; echo "$part/$name: exit $?" )
}

( run partA gexamples sage gexamples.sage
  run partA verify    sage verify.sage
  run partA stern     sage stern.sage
  for c in A7f A7g A7h A8d; do ( cd "$ROOT/partA" && CLASS=$c sage four.sage > "out/four_$c.out" 2>&1; echo "partA/four_$c: exit $?" ); done ) &
( run partA classify  sage classify.sage ) &
( run partE certE3 sage certE3.sage
  run partE certE4 sage certE4.sage
  run partE certE6 sage certE6.sage ) &
( run partH familyH sage familyH.sage
  run partH certH1  sage certH1.sage ) &
( run partK tableK2 sage tableK2.sage D=4 cpus=6
  run partK certK   sage certK.sage
  run partK certL3  sage certL3.sage p=29 rho=1,5,-3,-5,1
  run partK checkL3 sage checkL3.sage NMAX=6000 ) &
( run partK classK1 sage classK1.sage D=9 ) &
( run partM certM3  sage certM3.sage
  run partM checkL3 sage checkL3.sage NMAX=6000 ) &
( run partO certO sage certO.sage ) &
wait
rm -f "$ROOT"/part*/*.sage.py
echo "all done"
