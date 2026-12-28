#!/bin/sh
# Runs the checks and compares the result with output.txt. Needs only Python 3, about half a minute.
cd "$(dirname "$0")" || exit 1
for f in rows roots counts entropy; do python3 -B "$f.py" || exit 1; done > new.txt
cmp new.txt output.txt && rm new.txt && echo "all checks agree with output.txt"
