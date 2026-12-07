#!/bin/bash

if [[ "$1" = "" ]]; then
    echo "extract_def.sh name"
    exit 1
fi
name="$1"
def_start="^(def|lemma|theorem|prop) $name\b"
def_end=":="
single_line="${def_start}.*${def_end}"

for fname in $(grep -l -E "$def_start" $(find . -name "*.lean")) ; do
    echo "== $fname"
    if grep -q -E "$single_line" $fname; then
        sed -n -E "/$single_line/p" $fname
    else
        sed -n -E "/$def_start/,/:=/p" $fname
    fi
done

