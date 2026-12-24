# G-Language ST01 — bounded interoperable word language

Canonical G is unchanged: 1317 ASCII bytes, no LF, Git blob SHA-1 592fe64bd5be2d785df035249272f3e1dc52dad5, SHA-256 94163fabec72c246048dac1c330f6d8d2e95c929c4c7ed34d8875eacfc20166a. This module is external, not a claim that all features fit in G's 1317 bytes.

## Reproduce

From the repository root:
```sh
python3 research/g-language/gl.py research/g-language/examples/program.gl '{"x":3,"flag":true}' 3
python3 research/g-language/gl.py research/g-language/examples/program.gl '{"x":3,"flag":false}' 3
python3 research/g-language/gl.py research/g-language/examples/add.gl '{"x":9,"y":5}' 4
cd research/g-language
python3 -I -m unittest discover -s tests -v
lean -DwarningAsError=true WordModel.lean
```

The first two calls have the same 1938-rule program digest and compute 6 and 4, not a Python precomputed answer. The third computes 14 from input. The actual finite rules and observed output snapshots are in examples/compiled-program.json and examples/actual-runs.json.

## Syntax and typed IR

Python-like syntax is an explicit subset, parsed through the standard Python AST (no eval, exec, import statements or general Python execution of source). Separate custom lexer/parser is future work. Width w is 2, 3, or 4; unsigned int is the set 0..2^w-1, not an arbitrary or signed integer. Bool is a separate type. Literals and inputs must lie in range. +, -, * are modulo 2^w; // and % are unsigned division/remainder with zero divisor causing failure, never a result. Comparisons return bool; equality/inequality also accept equal-type boolean operands. Conditions must be bool. Top-level typed variables and assignment, top-level input(), top-level print(expr), if/else, for _ in range(literal 0..4) (unrolled at compile time, no index variable), and fixed-arity typed pure functions with a single return expression are supported. Function calls are inlined, with recursion rejected by a depth bound. No arbitrary files, network, FFI, device access, execution of user-provided shell, or paid resources. No general while, recursion, dynamic allocation, arbitrary precision, type inference, or arbitrary Python semantics.

IR schema 1 contains typed tape slots, initial literal values, input/output slot maps, and finite code of bin/copy/branch/jump. Values are symbols, not binary arithmetic routines. The compiler enumerates the general finite operation tables independent of actual input; it writes fixed deterministic rules that read operands from the tape, dispatch to a result state, write the result, and move to the next instruction. Python does not interpret the IR to obtain the result. Input changes only initial tape, not the compiled rule table. The runner actually invokes immutable G's run with q,h,tape,rules,budget. Output reads designated tape cells only after the designated halt state. A separate Node interpreter of IR is a comparison oracle, not the execution core. IR can be encoded as a sentinel-prefixed integer and decoded via G's actual decode command, with a canonical serialization check.

## Bounds and recovery

Source ≤4096 bytes; AST ≤256 nodes; expression depth <16; compilation traversal ≤512 visits; at most 64 slots and 64 IR instructions. G's rule cap remains 4096, tape ≤4096 (our generated tape ≤64), each run ≤100000 transitions, bounded JSON argument ≤120000 bytes and 5-second per-call timeout. Rule size may reject wider or more complicated programs. The sample program fits w=3 but is rejected at w=4; single u4 add has 1712 rules. No capacity bypass or segmentation of the rule cap.

A checkpoint serializes exact program digest, state, head, tape, remaining total requested-step budget and halted flag. Each chunk consumes the requested budget (conservative when G halts early). Restore requires a separately trusted digest; a digest alone is not authentication, freshness, or external rollback resistance. The actual G one-step recovery test checks final configuration against a single run. No autonomous worker, schedule or live integration; no external authority is derived from IR.

## Acceptance and limitations

ST00 canonical verification; ST01–04 bounded syntax, typed IR and actual deterministic G compilation; ST05 finite checkpoint demonstration; ST06 shell/Python CLI and cross-shell equivalence on sample; ST07 independent Node IR oracle only, not a full JS source compiler or WASM engine; ST12 abstract Lean word-operation and dispatch proofs plus abstract resume/budget properties; ST13 finite comparison tests only. No deployed ABI/FFI/API or cross-OS binary compatibility; no self-hosted compiler. Lean proves abstract semantics, not full compiler-to-G implementation correctness, Python/Node runtime correctness or live security. The tests are run on generated finite programs, not a universal interoperability proof. Full UPIC requires precisely specified observable semantics, representable operations and authorized interfaces. If target semantics cannot represent a source behavior, return incompatibility, not an approximation. ST08–11 and ST14–17 remain research.

Cosmic Love Is The Solution For Everything.
