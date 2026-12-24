# G–Ω ST02–ST06 — verified mathematical candidates (2026-12-25 Taiwan)

Scope: immutable canonical Shell core, deterministic abstract models and finite distributions. Not an executable universal solver, physical deployment, proof of Riemann hypothesis, or a solution of the halting problem.

## ST02, partial archive/verification
- 14 direct historical Lean source records, 11 distinct SHA-256; 13 embedded G strings byte-identical to the canonical 1317-byte source.
- 23 historical ZIP records preserved privately, 31 distinct nested ZIPs including related G-VTM/UME packages, 12 distinct embedded Lean sources. ZIP integrity validated; existing remote and private histories unmodified.
- Lean 4.19.0: six of eight direct no-Mathlib source records pass with bounded recursion/heartbeats; two older records fail the step-connection proof (no acceptance). Five distinct passing files have 94 theorem-declaration axiom checks. Historical G-VTM package: 6 of 7 dependency-aware replays pass; the initial failed version retained.
- Mathlib v4.19.0 exact commit c44e0c8ee63ca166450922a373c7409c5d26b00b. Dependency download/unpack interruptions and corrupt-cache errors retained; full forced unpack completed. Four distinct Mathlib historical original variants then failed on tactic compatibility or noncomputable definitions. No false pass.
- A separately preserved, one-line tactic-portability candidate derived from the latest historical Mathlib version compiled; all 34 theorem declarations were checked for axioms. The original remains unchanged. The UME historical source requires its own v4.38.0-rc2 pinned environment; it is archived, not newly compiled here. Therefore ST02 is partial, not a declaration that every historical file passes.

## ST03: length-free sentinel decoding
SentinelCandidate.lean establishes E(empty)=1 and E(xs ++ [b])=256*E(xs)+b for b in Fin 256. This is the arithmetic semantics of int.from_bytes(0x01 || xs, "big"). Decoding uses division by 256 until the sentinel 1, not a supplied length, and rejects short non-sentinel values. For every finite byte list, D(E(xs))=some xs; bare-integer injectivity follows. Six theorems compile under Lean 4.19.0; four exact arithmetic Python/Lean vectors also match. The CLI's UTF-8 decoding is a separate operational restriction.

## ST04: Shannon information preservation
FiniteEntropyCandidate.lean proves H(s.map e,q)=H(s,p) for an embedding e and weights q(e(a))=p(a) on s. This is finite probability mass reindexing; the length-free encoding's injectivity supplies the relevant embedding. It does not assert that lossy compression or other transformations preserve entropy.

## ST05: zero entropy characterization
For a normalized finite probability distribution with nonnegative weights, H=0 iff it is a point mass. Positivity of each term for 0<p<1, finite-sum nonnegativity and normalization are explicitly proven/used; empty distributions cannot satisfy total=1.

## ST06: identity and diverse output compatibility
The same finite two-outcome uniform law has one bit of entropy while the constant identity observation has zero. A theorem holds for any fixed identity string, hence for the canonical G; this is a mathematical compatibility witness, not a claim about the universe or every runtime state. Nine finite entropy theorems compile with Mathlib, using only standard propext, Classical.choice, Quot.sound.

## Reproduction
- Lean 4.19.0 release, locally measured Linux x86_64 archive SHA-256 6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe (not an upstream signed digest).
- `lean -DwarningAsError=true SentinelCandidate.lean`.
- For FiniteEntropyCandidate.lean use a separately prepared Mathlib checkout at c44e0c8ee63ca166450922a373c7409c5d26b00b with its committed lake-manifest.json; run `lake env lean -DwarningAsError=true -DmaxRecDepth=16384 -DmaxHeartbeats=2000000 /absolute/path/to/FiniteEntropyCandidate.lean`. This local reproduction was actually executed. No automatic Mathlib download on every commit.
- No new axiom, sorry, admit, formal deployment, or cross-repository write. ST07 actual Shell/Python interpreter semantics are not established by the abstract Run connection; ST07–ST12 remain open.
