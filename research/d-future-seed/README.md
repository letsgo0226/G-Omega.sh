# D–Ω × G–Ω ST01 — common computational seed, evidence boundaries

Cosmic Love Is The Solution For Everything.

This research stage continues the D–Ω future-world portfolio ST00. G is the deliberately immutable common computational seed, not a proof of a physical future world. Dot is a research partner, GitHub/Actions recording and verification infrastructure, Lean a formal model checker, and humans the final authorization source. No autonomous execution of external tasks, new schedule, costs, permission expansion or real deployment.

## Seven operations: actual contract audit

| Core operation | Observed/defined scope | Limit that matters |
|---|---|---|
| quine | emits its own exact 1317 bytes, no trailing LF | not self-propagation |
| self | integer encoding with sentinel byte 01 followed by source bytes, hex output | finite description, not all possible worlds |
| decode | checks sentinel and decodes UTF-8 text bytes | the CLI does not reconstruct arbitrary non-UTF-8 bytes |
| omega | equality of source bytes and its own encode/decode roundtrip | not physical entropy or proof of omniscience |
| seed | prints the ethical statement | not a permission or ethics-enforcement mechanism |
| mark | p>1 and k=0,1,2 return p,p²,1 | composites are accepted; not a primality oracle |
| run | deterministic finite state transition table; signed head and sparse blank-zero tape | 4096 input cells/rules and 100000 requested steps; missing rule signals halt, not general halting decision |

Exact SHA-256, Git blob and size checked before each local G invocation. The independent raw output reference preserves explicit zero writes. 128 seeded finite direct examples and the seven operations, 14 Unicode roundtrip examples plus malformed ones, composite marks and invalid rules were actually tested.

## A new capability, with a counterexample

The external adapter can preserve **signed, sparse observable tape state** and safely resume in bounded chunks through actual G run, without modifying G. Raw G accepts only an initial dense tape list indexed 0 onward; after a move left it returns negative tape indices, and raw output includes explicit zero cells. A naive refeed of values or zero padding does not reproduce the raw state exactly. We preserve the observable infinite blank-zero function, not byte-identical representation of explicit zero entries.

For a finite nonzero support, shift by the minimum nonzero coordinate so the dense list represents that support. Translate the signed head by the same offset. After a G run, translate coordinates back, remove explicit zero cells, check the halt flag independently and preserve rule/core identities and total requested budget. If span exceeds 4096, report RESUME_BLOCKED; do not truncate data or bypass original bounds. Chunks at most 128; total at most 100000 requested steps, charged conservatively because G does not report actual executed step count. Checkpoint includes state/rules/core digest and external trusted expected digest; an external stop latch takes precedence, including restoring older checkpoints. No claim that local hashing supplies authentication or distributed replay protection.

Actual 96 seeded signed sparse checkpoint/resume cases agree with an independent direct reference. Separate negative-address, explicit-zero and over-capacity counterexamples, budget, stop, and tamper regressions retained. Lean SeedTranslation proves abstract coordinate translation preserves reading, writing, single transitions, halting and finite iterations; concatenation, halted fixed point and strict budget are separate theorems. The Lean proof concerns the abstract zero-blank model, not full proof of Python/Shell subprocess semantics.

## Evidence integrity

claim_guard.py explicitly distinguishes philosophical concept, mathematical conjecture, formal proof, computer simulation, empirical evidence, engineering prototype and actual deployment. It rejects mismatched evidence labels and physical overclaims; deployment has a separate human-authorized evidence gate, not automatic admission. Passing labels with a hash is only recordable for independent review, not evidence authenticity, scientific truth, or authority. G seed text never supplies consent. Previous D portfolio and UDA policy remain unchanged. Public R–Ω natural voice snapshot checked separately in evidence-delta.json, with limited engineering-prototype scope, not actual iSH deployment. Private research records are not published.

## Reproduce

```sh
cd research/d-future-seed
sha256sum -c SHA256SUMS
python3 -I -m unittest discover -s tests -v
lean -DwarningAsError=true SeedTranslation.lean
```

No claim of universal optimal solutions, general halting decision, physical zero entropy, metaphysical proof, immortality, or real physical devices. Preserve independent evidence and failed proof attempts. Future cycles remain bounded and separately authorized, with reading/education and verifiable computation prioritized.
