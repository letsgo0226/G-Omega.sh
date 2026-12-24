# G–Ω ST01 — independent core integrity audit

Baseline commit: `b0ca4a1b14b215103982de6065e09ec6a536e31e`. Canonical core `research/g-omega-1317/G-Omega.sh` unchanged: 1317 ASCII bytes, one physical line without terminal LF. SHA-256: `94163fabec72c246048dac1c330f6d8d2e95c929c4c7ed34d8875eacfc20166a`. Independently compared against a preserved original file, then byte-compared with both quine output and decoded self output.

Existing CI: [run 51651246093](https://github.com/letsgo0226/G-Omega.sh/actions/runs/51651246093), successful on the exact baseline; job log confirms 180 differential cases and 6 rejected invalid inputs.

Independent local reproduction (Python 3.12, Linux, POSIX sh entry point): 125 transition cases, 7 UTF-8 decode cases, 12 mark cases, 13 rejected invalid arguments; all passed. Reproduce with `python3 research/g-omega-1317/independent/verify_1317.py`. This covers the specified finite examples, not the general halting problem. `mark` accepts composites (e.g. 9); `decode` is a UTF-8 text CLI, not arbitrary binary output; a bounded nonhalting prefix does not imply divergence. Do not append a final LF to the immutable core.

ST02 is in progress: available historical Lean sources and original archives have been separately preserved. Bounded Lean 4.19.0 compilation found both successful and failing historical variants; default recursion limits caused failures, and two older variants still failed after increasing the recursion bound. These are not accepted proofs. Mathlib verification is a separate gated step; no claim of completion. No core/workflow/schedule modification, no deployment, no merge. This commit only adds the independent verifier and audit record.
