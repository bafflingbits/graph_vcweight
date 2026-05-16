
# Formalized proofs of Quantum-State Graph properties

## informal proofs

See .tex filed in doc/ for initial informal proofs.

## install lean v4.28.0

```
wget https://github.com/leanprover/lean4/releases/download/v4.28.0/lean-4.28.0-linux.zip
unzip lean-4.28.0-linux.zip
```

Update PATH accordingly, binaries are in lean-4.28.0-linux/bin
```
export PATH=$PATH:$PWD/lean-4.28.0-linux/bin
```

(Optional) Skip building mathlib and use pre-compiled files
```
lake exe cache get
```

## build / verify proof

lake build


## Note on design process

Unfortunately, I cannot program in Lean. I can read most definitions and lemma statements,
but that is about it. So the horrible code is due to this being vibe coded with lots of
re-architecting, backtracking, and patience.

Toolkit defs/lemma "architecture" created with a lot of discussion and iteration with Gemini Pro.
Similarly with stubbing out lemmas, and then filling them in.

Last sets of lemmas filled out by Aristotle through multiple sessions.

## Note from Aristotle:

This project was edited by [Aristotle](https://aristotle.harmonic.fun).

To cite Aristotle:
- Tag @Aristotle-Harmonic on GitHub PRs/issues
- Add as co-author to commits:
```
Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>
```
