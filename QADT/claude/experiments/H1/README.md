# H1: duplicate builtin bindings

Experiment for hazard H1 of the brief. Five of these modules are *expected to fail*: `Both`, `WithNat`, `WithEquality`, `WithList` and `MidB` (reached through `Top`). They are not part of either library, and `tools/check.sh` does not check them.

```sh
cd experiments/H1
for f in Both WithNat WithEquality WithList Top; do agda --no-libraries $f.agda; done
```

Result with Agda 2.8.0.2 (24 November 2026): each command fails with `DuplicateBuiltinBinding`. `NatA`, `NatB` and `PreludeLike` check on their own. See `TODO.md`, item 3.
