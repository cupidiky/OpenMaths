# P ≠ NP in Lean 4

**The root theorem is open.** All five checks requested in §9 passed. The [current audit](checks/audit.log) verifies 26 accepted files across seven routes. They comprise 17 local step proofs, five local reductions and four rechecked upstream files. A reduction establishes an implication whose premises must still be proved.

**Resume at §55.** The remaining [uniformity condition](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean#L17) asks for a single language in NP meeting the score bound in §51. The [simultaneous construction](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L201) meets the bound for any given sequence of tests and polynomials without proving NP membership. Sections 34, 49 and 53 record failed shortcuts. Sections 43 and 54 index the checker results.

**Submission status as of 22 December 2026.** [Left to Solve batch #334500](https://github.com/lefttosolve2/open-math-agents/pull/334500) contains the earlier four proofs and two conditional reductions. The batch was open for review with no public verdict at the last check. Section 45 records the original filing and exclusions. The seven newer Lean files are outside that submission.

## Target and evidence

The requested proof must have type `type_of% @ComplexityTheory.P_ne_NP`. The precise Lean declaration and definitions control the scope. A conditional implication with unresolved premises does not prove the root.

The [problem brief](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP/agent.txt) and [setup guide](https://lefttosolve.com/join.txt) were read on 2026-12-21 using PowerShell and `curl.exe`. Status labels in the following graph come from the brief. The labels do not certify a local compilation.

## Public brief at the start of work

Each row gives an alternative route to the root. Every child on the chosen route must be discharged.

| Route | Listed as proved upstream | Listed as open |
| --- | --- | --- |
| R1 | R1.H1 | R1.H2 |
| R2 | — | R2.H1, R2.H2, R2.H3 |
| R4 | R4.H2 | R4.H1 |

## Work log

### 1. Establish the workspace

Scope covers all nodes. The original local directory was empty. Git 2.52.0, Python 3.14.0 and Git Bash 5.2.37 were available. GitHub CLI and elan were initially unavailable. After installation, GitHub CLI 2.108.0 authenticated as `cupidiky` and elan 4.5.0 listed `leanprover/lean4:v4.37.1`. GitHub confirmed the public repository was empty. No Lean tactics or proof checks were involved in this step.

The sandbox could not read the normal GitHub CLI configuration or reach Left to Solve. Read access worked with the approved Windows profile and network access. A request for `lean-toolchain` at the top level of the upstream repository returned HTTP 404. Locate the nested Lean project before selecting a compiler.

### 2. Recover the actual theorem and reconcile the two snapshots

The local repository is on `main` with `origin` set to the empty GitHub repository. The separate, ignored checkout under `.oma-upstream` is at `0ef96307bebb118f2886696a0620199afdf0c5dc`. Running `bash tools/oma.sh brief ComplexityTheory.P_ne_NP` returned the seven children above. Its labels disagree with the presence of upstream proof files for R2.H1 and R2.H2. The more extensive source inventory is in Appendix A. Neither a file nor a status label counts as a locally checked proof.

The catalogue pins [Formal Conjectures, PvsNP.lean line 45](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/PvsNP.lean#L45). Raw URL requests returned 404, but a shallow Git fetch by the catalogue's full commit succeeded. This project requires Lean 4.33.1. The general toolchain check returned `Lean (version 4.37.1, x86_64-w64-windows-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`. The separate project compiler must be used for verification.

The exact root statement in namespace `ComplexityTheory` is

```lean
theorem P_ne_NP : P ≠ NP
```

The [definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Computability/Complexity.lean#L48-L97) interpret a decision problem as `List Bool → Bool`. P consists of deterministic polynomial-time deciders in the encoded TM2 model. NP requires a single natural-coefficient polynomial and a single polynomial-time verifier, fixed before the input is chosen. An input is accepted exactly when some certificate within the input-dependent length bound is accepted. A language in NP outside P contradicts equality by transport of membership. Conversely, inequality yields a difference in either direction by extensionality. Inferring the NP-outside-P direction alone requires the inclusion of P in NP. No placeholder theorem from the statement module can supply that inclusion in a checked proof.

For input length two and bound three, lengths zero through three are permitted. With bound zero, the empty certificate is still eligible. These are inclusive bounds. This distinction also matters for the search procedure below.

### 3. Transfer of identical hypotheses

The commands `python tools/index_routes.py` and `python tools/prepare_transfers.py` built the inventory and compared the propositions after whitespace normalization. The latter refuses to replace different local content. The checker accepts a prescribed reduction module for each step. The transfers therefore retain the original attributed proofs and change the import and target, with an explanatory header. They are adaptations, not independent discoveries.

**R18.H2 and R12.H2** share the following exact body with R2.H1, originally proved in the checkout by @NotoriousPyro with credited dependencies.

```lean
def H2 : Prop :=
  (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
  ∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ find : (List Bool × List Bool) → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)
```

Under the collapse assumption a polynomial-time prefix oracle decides whether a partial witness has a completion. A bounded iteration extends a viable prefix and returns a tagged witness. For budget zero a successful empty witness gives `[true]`, while failure gives `[]`. The proof uses `obtain` to extract the prefix oracle and `exact` to combine its complexity and search specification. The supporting machine simulations use induction, rewriting, simplification and `omega`.

**R12.H3** shares this exact body with R18.H3 by @TunaTuskW.

```lean
def H3 : Prop :=
  ∀ (k : ℕ) (g : List Bool × List Bool → List Bool), IsPolyTime g →
    IsPolyTime (fun x : List Bool => (g (x, List.replicate (x.length ^ k + k) false)).tail)
```

The machine constructs the unary budget, executes the given machine and drops the tag. The simulation bounds the cost of padding and composes the original polynomial time bound with the enlarged input length. The final inequalities use `simp only`, monotonicity, `rw` and `omega`. At exponent zero the budget has length one, even on the empty input.

All three files are candidates pending the official checker. R18 still requires H4 even if the transfer succeeds. R12 still requires H1. See the links below for the original reduction statements.

### 4. Project-specific verification environment

The 4.33.1 release was installed under `.local/elan` so the user default remains unchanged. The compiler reported

```text
Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
```

The manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Its package and eight others were fetched using shallow Git checkouts. The pinned project imports all of Mathlib via `FormalConjecturesUtil`, so fetching a small subset would not suffice. The three new dependency directories use NTFS compression. An initial metadata fetch failed with `error: unknown option 'no-cone'` on `git sparse-checkout add`. Only `set` needed the option. Reusing the existing mode succeeded.

From the workspace root in PowerShell, set the current process path before invoking the helper.

```powershell
$env:Path = "C:\Program Files\Git\bin;C:\Program Files\GitHub CLI;$HOME\.elan\bin;$env:Path"
bash tools/oma-local.sh cache
bash tools/oma-local.sh check ComplexityTheory.P_ne_NP.R18.H2
bash tools/oma-local.sh check ComplexityTheory.P_ne_NP.R12.H2
bash tools/oma-local.sh check ComplexityTheory.P_ne_NP.R12.H3
```

The helper sets the project compiler and cache paths, exposes Python to Git Bash as `python3`, then calls the unmodified `bash tools/oma.sh check` in the sparse checkout. No lease or submission is needed for a local check. The upstream linter returned `"ok": true`, `"errors": []`, and `"theorem": "OMA.solution"` for each candidate, with targets

| Candidate | Linter target | Compiler status at this step |
| --- | --- | --- |
| R18.H2 | `OMA.R_ComplexityTheory_P_ne_NP_R18.H2` | Pending |
| R12.H2 | `OMA.R_ComplexityTheory_P_ne_NP_R12.H2` | Pending |
| R12.H3 | `OMA.R_ComplexityTheory_P_ne_NP_R12.H3` | Pending |

### 5. What the remaining mathematical obligations require

R12 has `main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP`. Its open H1 reads

```lean
def H1 : Prop :=
  ∃ (k : ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ x.length ^ k + k ∧ R (x, w) = true) ∧
    ∀ f : List Bool → List Bool, IsPolyTime f → ∃ x : List Bool, R (x, f x) = false
```

The witness bound is required in the totality clause. The hardness clause forbids any successful polynomial-time function, including one that might return longer answers. A lower bound against bounded-output solvers alone would leave a gap unless R rejects those longer answers.

R18 has `main : H1 → H2 → H3 → H4 → type_of% @ComplexityTheory.P_ne_NP`. The two other supporting hypotheses with upstream files are H3 above and

```lean
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTime D →
    IsPolyTime (fun xw : List Bool × List Bool =>
      decide (xw.2.length ≤ p.eval xw.1.length) && !D (delimit xw.1 ++ xw.2))
```

The key unresolved R18.H4 reads

```lean
def H4 : Prop :=
  ∃ (k : ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ x.length ^ k + k ∧
      ∀ y : List Bool, y.length ≤ (delimit x ++ w).length ^ k + k →
        R (delimit x ++ w, y) = false) ∧
    ∀ f : List Bool → List Bool, IsPolyTime f → ∃ x : List Bool,
      ¬ ((f x).length ≤ x.length ^ k + k ∧
        ∀ y : List Bool, y.length ≤ (delimit x ++ f x).length ^ k + k →
          R (delimit x ++ f x, y) = false)
```

R18 changes the test for a good answer. No bounded refutation may exist, and the answer itself must fit the bound. If P equals NP, the existence of a bounded refutation is polynomial-time decidable. H1 then tests eligibility, H2 searches with a unary budget, and H3 removes the tag. The resulting polynomial-time function contradicts H4. This is the reasoning in the existing R18 reduction. It does not construct the required R.

**Rejected shortcut.** Enumerating all bounded answers and refutations is finite but does not give a polynomial bound. There are `2^(b+1) - 1` lists of length at most b. Conversely a slow enumeration cannot rule out a faster solver. Choosing a new relation for each proposed solver reverses the existential and universal quantifiers in H4. Neither shortcut yields a valid Lean proof. No compiler attempt was made for either.

### 6. New application of bounded iteration on the R1 branch

Position is `R1.H2.R2.H2.R2.H3`. Its parent uses `main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H2`. The exact child is

```lean
def H3 : Prop :=
  ∀ (D : List Bool → Bool) (pin : List Bool × List Bool → List Bool),
    IsPolyTime D → IsPolyTime pin →
    IsPolyTime (fun x : List Bool =>
      let step := fun w : List Bool => w ++ [!(D (pin (x,w ++ [false])))]
      step^[x.length + 1] [])
```

Here `pin` builds a decision instance with a fixed prefix. The driver tries extending the current prefix by false. It appends true exactly when the decider rejects that trial. This child is about the complexity of the driver for arbitrary polynomial-time `D` and `pin`. It does not assume that either procedure is correct for SAT.

The [full candidate](proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H3.lean) contains the machine library excerpted from R2.H1 and a [new proof](tools/iteration.lean.inc). The latter works with `Word := List Bool` and `State := Word × Word`. Define `extend D pin x w := w ++ [!(D (pin (x, w ++ [false])))]` and `advance D pin s := (s.1, extend D pin s.1 s.2)`.

| Lemma with D and pin fixed | Argument |
| --- | --- |
| `time_advance : IsPolyTime D → IsPolyTime pin → IsPolyTime (advance D pin)` | Pair the projections with append and composition. Select the singleton list by a Boolean case split. Use `have`, `funext`, `cases`, `rfl`, `change`, `rw` and `exact`. |
| `growth (s : State) : (bitEncode (advance D pin s)).length ≤ (bitEncode s).length + 3` | Induct on a Boolean list to show its encoding has length three times the list length. The encoded first component is unchanged. Use `induction`, `rcases`, `simp only`, `rw` and `omega`. |
| `run (x : Word) (n : ℕ) : (advance D pin)^[n] (x, []) = (x, (extend D pin x)^[n] [])` | Induct on n. Rewrite the successor iterates to expose the last step with `Function.iterate_succ_apply'`. |
| `driver : IsPolyTime D → IsPolyTime pin → IsPolyTime (fun x : Word => (extend D pin x)^[x.length + 1] [])` | Start with the empty prefix. Use `x ++ [false]` as a unary clock, call `isPolyTime_iterate` with growth constant 3 and project the result. Simplify via `simpa only`. |

For input `[]`, the clock is `[false]`, so the driver runs once. After n steps the new component has length n, regardless of the answers returned by D. The construction avoids assuming arbitrary iteration preserves polynomial time, which would fail for steps that repeatedly double their output length.

Regenerate with `python tools/build_iteration.py`. The official lint script returned `"ok": true` and `"errors": []` for the expected child and `OMA.solution`. Compilation and the axiom audit remain pending. H1 and H2 of this reduction are separate obligations.

### 7. Constructing a formula with a prescribed prefix

Position is `R1.H2.R2.H2.R2.H2`. The [parent reduction at the pinned revision](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.lean) defines its parser and language locally. After those definitions, the exact obligation is

```lean
∃ pin : List Bool × List Bool → List Bool, IsPolyTime pin ∧
  ∀ x w : List Bool, L x = true → w.length ≤ x.length + 1 →
    (L (pin (x,w)) = true ↔ ∃ t : List Bool,
      (w ++ t).length = x.length + 1 ∧ R (x,w ++ t) = true)
```

The [candidate source](proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H2.lean) contains the parser fields `unary`, `lit`, `clause`, `formula`, `R`, and `L` generated from that definition. The wrapper `OMA.solution` must type-check against the upstream H2 itself. The [application](tools/pinning.lean.inc) and [assembly script](tools/build_pinning.py) separate the new proof from the large machine library. The latter comes from R2.H1 with the tail operation from R2.H2.

For each bit b at zero-based position i, the code emits the literal b followed by i ones and a zero. Three copies encode a clause forcing variable i to equal b. Prepending the clauses allows the remaining parser to resume on the unmodified input. If w has length m, these clauses cost exactly the sum of 3(i+2) for i from 0 to m−1. The empty prefix adds nothing. An empty satisfiable formula permits a one-bit witness, so a one-bit prefix must still emit a constraint even though the formula has no clauses.

**Machine sublemmas.** The original constant-growth iteration lemma cannot be applied directly here. The next clause grows with the counter. The new `isPolyTime_linearGrowth` instead uses a potential μ bounded initially by the encoded size and increasing by at most one per step. For input size n, both μ and the number of iterations are initially at most n. Thus each step adds at most 18n + 24 symbols. The common size bound is (1 + 18n + 24)n. The machine simulation uses induction on the clock and monotonicity of the time polynomial. The application proves `first_time` by reversing and repeatedly removing the head. Then `move_time` combines the three state fields, `bounded`, `slow`, and `cost` certify the size bounds, and `pin_time` composes the resulting encoder with append. The tactics include `induction`, `rw`, `simp only`, `exact`, `refine` and `omega`.

**Semantic sublemmas.** The intended chain is `emitted → pin_eq`, `unary_ok → lit_ok → block_ok`, `fuel + block_ok → parse_units`, and `accept + sat_transport + resize → decide_sat`. The first chain identifies the output of the loop. The second checks parsing. The third shows that the extra parser fuel cannot invalidate a successful parse. The fourth makes resizing a witness sound because every referenced index was already in range. Finally `forced` interprets the added clauses and `bounded_units` proves their indices fit. The lemma `pin_spec` recovers the original-length witness by taking the forced prefix and dropping it to obtain the required suffix. The reverse direction uses the proposed completion and extends the assignment to fit the new formula length.

The linter returned `"ok": true`, `"errors": []` for `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H2`. This leaves the entire candidate pending compilation. The remaining H1 asserts that no polynomial-time witness finder works on all satisfiable formulas in this encoding. H2 and H3 address only the transformations used by the conditional reduction.

### 8. Isolated Lean test of the parser and assignment semantics

While Mathlib unpacked, `tools/test-parser.ps1` checked the portion of the H2 source independent of the machine model. It uses the pinned compiler, the same parser, the same specification and the direct function `pin (x,w) := units 0 w ++ x`. The equality `pin_eq` in that test is definitional. The full candidate instead has to establish the equality for the output of the iterative encoder. This test cannot certify the official step.

The first diagnostic with a reduced import failed with `Unknown identifier ℕ` and a missing `Decidable` instance for the existential. The test now supplies local natural-number notation and opens classical decidability. The next run exposed the following errors.

| Diagnostic | Cause and repair |
| --- | --- |
| `code generator does not support recursor List.rec yet` | The mathematical parser uses the reduction's recursor. Mark the local parser definitions noncomputable. The polynomial-time claim is for the concrete bitstring encoder. |
| `block_ok` left an expression involving `(some ...).bind` | Simplify `Option.bind` explicitly between literal parses. |
| `rewrite ... Did not find an occurrence` in `parse_units` and unsolved list membership goals | Private type definitions obscured the product types. Use transparent abbreviations for Lit and Clause and simplify membership of a cons. |
| `Invalid field trans_le` | Use the explicit core theorem `Nat.lt_of_lt_of_le`. |

The revised diagnostic returned exit code 0, with two unused simplifier argument warnings in `forced`. Lean printed

```text
'_private.«.local».«parser-test».0.OpenMaths.SatPrefix.pin_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

This establishes the conditional parser specification for the direct encoding. No full OMA node is marked closed on that evidence. The remaining tests must use `bash tools/oma.sh check` on the full sources including their machine simulations.

### 9. Official checker limit and resumption

The Mathlib cache command exited 0 with `Decompressed 8690 file(s)` and `Already decompressed 8690 file(s)`. The full source files under `proofs/` match the checker copies byte for byte. The first official check ran from `.oma-upstream` via the Windows helper.

```text
bash tools/oma.sh check ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H3
oma: compiling without a sandbox (bubblewrap not available); merged files are linted first
check times: lint=2.08 prepare=2.81 stage=23.06 build=1201.12 total=1229.07
FAULT: could not build imported module OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2
```

The historical [verdict](checks/history/before-20261221-171254-497/R1.H2.R2.H2.R2.H3.json) has `verdict = fault` and an empty compiler log. The [timing log](checks/history/before-20261221-171254-497/R1.H2.R2.H2.R2.H3.log) stops in the build phase. The upstream checker invokes `timeout 1200 lake build "$MODULE"`. This was an environment failure. No Lean or audit timing was reported. Its [source checksum](checks/history/before-20261221-171254-497/R1.H2.R2.H2.R2.H3.sha256) identifies the exact attempted file. The original batch halted at the first infrastructure fault. See §14 for the successful retry.

| Position | Local evidence | Open obligations on that route |
| --- | --- | --- |
| R1.H2.R2.H2.R2.H3 | Lint passed. Official dependency build timed out. | H1, H2 and H3 of this reduction still need full proofs. |
| R1.H2.R2.H2.R2.H2 | Lint and separate parser diagnostic. No full verdict. | The time bound, actual encoder, and equivalence must pass together. |
| R18.H2 | Attributed transfer, lint only. | H2 and H4. H1 and H3 have upstream files. |
| R12.H2 and R12.H3 | Attributed transfers, lint only. | H1, H2 and H3. |
| Root | No unconditional proof or assembled root check. | No complete route is established. |

#### Historical recovery procedure for §9

Keep the installed cache. The staged module and its two predecessors are already present. Build that dependency separately before retrying the same check. The helper's `prepare` command runs plain Lake on the staged module and cannot accept a proof. Leave the official checker unchanged.

```powershell
Set-Location C:\Users\fortu\Documents\OpenMaths
$env:Path = "C:\Program Files\Git\bin;C:\Program Files\GitHub CLI;$HOME\.elan\bin;$env:Path"
bash tools/oma-local.sh prepare
if ($LASTEXITCODE -eq 0) { & .\tools\check-local.ps1 }
```

The batch compares each local file with its checker copy, runs the official checker one candidate at a time and records a fresh verdict under `checks/`. Keep the historical fault in this log. If a proof fails, use the specific compiler message to revise the corresponding `.lean.inc` and rebuild its file with `python tools/build_iteration.py` or `python tools/build_pinning.py`. Run the parser diagnostic using `& .\tools\test-parser.ps1` when changing the SAT semantics. Regenerate Appendix A with `python tools/index_routes.py`. Keep new work log sections above the appendix.

The mathematical bottleneck on the prefix route is H1, a uniform lower bound against all polynomial-time search functions. The polynomial-time cost of the transformation cannot prove that lower bound. Do not mark the route closed even if the two technical children compile.

### 10. Resume and stage all three imports

On 2026-12-21 the project still pointed to Open Math Agents `0ef96307bebb118f2886696a0620199afdf0c5dc` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Git, Python, GitHub CLI authentication, Git Bash, elan and the local Lean 4.33.1 compiler were checked again. The refreshed brief from `bash tools/oma.sh brief ComplexityTheory.P_ne_NP` still reports the same seven direct children as the initial brief.

At 15:06 local time a standalone Lake prebuild began for the import shared by the two SAT candidates. The upstream staging tool and merged-file linter also processed R12 and R18, both with `"ok": true` and `"errors": []`. The local preparation command now includes all three import closures. The batch wrapper preserves earlier results under `checks/history`, checks for a fresh verdict with the expected problem ID, and compares both copies of the source before and after each check. A fault is recorded and counted as unsuccessful without suppressing the remaining independent checks. No mathematical hypothesis changes status at this stage.

### 11. Test the real iteration and encoder

`python -X utf8 tools/test-transitions.py` imports the pinned Mathlib iteration module and extracts the actual transition functions and proofs from the two SAT files. It checks the §6 iterate invariant and the §7 parser specification including the iterative encoder. The latter previously used the direct clause encoding for diagnostics. Here the internal equality is

```lean
private theorem emitted (w : W) (i : ℕ) (acc : W) :
    (move^[w.length] (w, List.replicate i true, acc)).2.2 = acc ++ units i w
private theorem pin_eq (x w : W) : pin (x,w) = units 0 w ++ x
private theorem pin_spec (x w : W) (yes : L x = true) (lim : w.length ≤ x.length+1) :
    L (pin (x,w)) = true ↔ ∃ t : W, (w ++ t).length = x.length + 1 ∧ R (x,w ++ t) = true
```

The induction on w generalizes the counter i and accumulator acc. Rewriting one successor step increments the unary counter and appends the next triple. Specialize at i = 0 with empty accumulator. Tactics include `induction`, `simp`, `rw`, `change`, and `simpa` with `congrArg`. Removing two unused `List.forall_mem_cons` arguments from `forced` eliminated both warnings. The [second diagnostic](checks/transitions.log) exited 0.

```text
'_private.transitions.0.OpenMaths.PrefixIteration.run' depends on axioms: [propext, Quot.sound]
'_private.transitions.0.OpenMaths.SatPrefix.pin_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This covers the functional behavior but excludes the machine time bound. The status of the official children is unchanged.

### 12. Check the machine proof against the complexity definitions

`tools/diagnose.py` runs Lean 4.33.1 in a separate directory, compiling the pinned BitstringEncoding and Complexity modules. It uses their actual definitions, selected Mathlib imports and the relevant H declaration extracted from the parent reduction. It does not import the whole reduction or run the OMA guard. Nothing in the diagnostic directory is on the official checker's import path.

The first diagnostic accepted the application in §6 and printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. It rejected the initial §7 machine proof. The error locations below are in the diagnostic file, which has a different header from the official source.

| Location | Failure and correction |
| --- | --- |
| 1876 | A generic `rw [Nat.add_mul]` unfolded the local c on the left side, leaving no `1 * n` for `Nat.one_mul`. Use `rw [Nat.add_mul 1 c n, Nat.one_mul]` to expand just the right-hand size bound. |
| 2899–2901 | The expected function `coded` or `pin` caused higher-order inference to choose an incorrect outer function in `isPolyTime_comp'`. Lean then expected `IsPolyTime coded` when given the complexity of the output projection. Infer intermediate compositions independently and give explicit types to the two projections. |
| 3179 | Lean rejected `OpenMaths.SatPrefix.driver` at the target H2. A separate conversion test found that the parser through `formula` was definitionally equal but `rfl` failed on the verifier R. After `unfold` and `intro` of the local definitions, prove equality of the verifiers by `funext`, `simp only` and a case split on the parser result. Both branches reduce by reflexivity. Rewrite the language and verifier in H2, then apply the driver. |

The verifier comparison proves equality for all inputs, including parse failure. No replacement hypothesis is introduced. The revised source passed the OMA linter. The syntax and semantics of R1.H2.R2.H2.R2.H1 remain unchanged.

### 13. Diagnostic results for the five complete proof bodies

The revised §7 application elaborated against the extracted definition of H2. The first attempts on the three transfers revealed missing imports in the reduced diagnostic environment. `Polynomial.eval_eq_sum_range` for R12.H3 lives in `Mathlib.Algebra.Polynomial.Eval.Degree`. The diagnostic also imports the finite-sum order lemmas. R12.H2 and R18.H2 need `Equiv.boolNot` from `Mathlib.Logic.Equiv.Bool`. Adding those imports to the test script resolved the unknown constants. The transfer files were unchanged.

The [diagnostic summary](checks/diagnostic-results.json) identifies each candidate by SHA-256. All five test files contained the corresponding full proof body after the import. The elaborations printed the following line for each target.

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean emitted 36 warnings for R1.H2.R2.H2.R2.H2, 35 each for R1.H2.R2.H2.R2.H3, R12.H2 and R18.H2, and six for R12.H3. These include unused simplifier arguments and unnecessary tactic sequencing. The first PowerShell attempt to write the summary failed to parse a pipeline after a foreach statement. A Python pass checked the source bodies and logs and wrote the summary. No failed diagnostic file was classified as a successful check.

At this point the five tests provide evidence about the proof bodies with the narrower import set. They do not check the fully imported OMA environment, and do not supply an official verdict or a proof of the root. The remaining major mathematical obligations are §5's R12.H1 and R18.H4 and §7's R1.H2.R2.H2.R2.H1 on their respective alternative routes.

### 14. Full prebuild and first official acceptance

The [first prebuild](checks/initial-prebuild.log) finished 8,990 jobs. A change to the local helper while Bash was running caused an unexpected end-of-file error after Lake reported success. All three compiled SAT imports were on disk. The revised file passed `bash -n`, and the [second prebuild](checks/prebuild.log) completed 8,992 jobs including both R12 and R18. The copyright-header warnings refer to upstream reduction sources. The formal statements and official checker were unchanged. The prebuild used one Lean worker, then the official checks ran one at a time with three Lean threads.

**R1.H2.R2.H2.R2.H3 is accepted.** The exact statement, proof invariant and tactics are in §6. The [verdict](checks/R1.H2.R2.H2.R2.H3.json), [timings](checks/R1.H2.R2.H2.R2.H3.log) and [checksum](checks/R1.H2.R2.H2.R2.H3.sha256) identify the result.

```text
check times: lint=1.31 prepare=1.15 stage=5.16 build=339.24 lean=343.33 audit=1.49 total=691.68
ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound
```

The driver can run in polynomial time whenever the decision and prefix procedures do. This discharges H3 only. The search lower bound H1 and prefix construction H2 are still required on this route as of this verdict.

### 15. Bounded witness search at R18.H2

The [official R18.H2 report](checks/R18.H2.json) records `accepted` for `OMA.R_ComplexityTheory_P_ne_NP_R18.H2`, the search implication in §3. The log includes `OMA guard: ok` and `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. This is the attributed transfer from R2.H1. R18.H4 remains open. H1 and H3 on this route have upstream proofs.

The app restarted after the verdict file was written and before the PowerShell wrapper copied it. The [console log](checks/R18.H2.log) is incomplete. The official JSON still named the correct target and file. The two source files matched each other and the [checksum](checks/R18.H2.sha256) from the earlier diagnostic inventory. The report was copied intact before starting the next check. The run resumed with the other three candidates only. No timing is inferred from the wall clock across the interruption.

### 16. A sixth leaf, replaying a bounded stream

The route is R2 → H3 → R2 → H3. The [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean) uses `main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2.H3`. The exact target of the [replay candidate](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean) is

```lean
def H3 : Prop :=
  ∀ (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (b : Polynomial ℕ),
    IsPolyTime step → IsPolyTime out →
    ∃ replay : (List Bool × List Bool) → Bool, IsPolyTime replay ∧
      ∀ s bits : List Bool,
        (∀ pre rest : List Bool, pre ++ rest = bits →
          (pre.foldl (fun st bit => step (st, bit)) s).length ≤ b.eval bits.length) →
        replay (s, bits) = out (bits.foldl (fun st bit => step (st, bit)) s)
```

The essential distinction is between a time bound on **every** input and a correctness guarantee for runs whose **every prefix** respects the state bound. Even a single polynomial-time step can blow up under repeated composition. A check only after the full run would be too late.

The [new application](tools/replay.lean.inc) stores the input-dependent unary cap, unread bits and current state. A tick computes the next state once and replaces an overlong result by the empty list. Thus even an arbitrary tape can increase in encoded length by at most three times the cap. The cap field stays fixed. This supplies the weaker inequality `length' ≤ length + 9 * capacity + 24` used by the §7 iteration library. Initialization computes the unary polynomial and uses the input bits themselves as the clock.

The proof of `agrees` is by induction on the unread list. Apply the assumption to a singleton prefix to show that the reset cannot fire. Prefixing the consumed bit to each remaining prefix proves the induction hypothesis. On an empty input there are no ticks. A zero cap permits only empty states on a valid run. No correctness claim is needed for oversized input states.

The [assembly script](tools/build_replay.py) credits the R2.H2 machine library and reuses the growth lemma from §7. The main tactics are `isPolyTime_comp'` and `isPolyTime_pair` applied as closure lemmas, `split`, `simp`, `omega`, `induction`, `rw`, and `congrArg`. Initial lint returned `"ok": true` with no errors. H1 of this reduction is a nonuniform lower bound. H2 embeds an NP verifier into a padded table. Both must still be discharged even if H3 succeeds.

The isolated Lean test `python -X utf8 tools/diagnose.py R2.H3.R2.H3` exited successfully. Its final line was `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. An official check with the two additional reduction imports is queued after the original five.

### 17. Embedding a verifier at R2.H3.R2.H2

The sibling of §16 is the following statement from the same parent.

```lean
def H2 : Prop :=
  ∀ L : DecisionProblem, L ∈ NP →
    ∃ (q : Polynomial ℕ) (eval : (List Bool × List Bool) → Bool), IsPolyTime eval ∧
      (∀ m : ℕ, m + 1 ≤ 2 ^ q.eval m) ∧
      ∀ y : List Bool,
        let n := q.eval y.length
        let table := (List.replicate (2 ^ n - (y.length + 1)) false ++ [true]) ++ y
        L y = true ↔ ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
          ∀ addr : List Bool, addr.length = n →
            eval (code, addr) =
              (table[addr.foldl (fun j bit => 2 * j + cond bit 1 0) 0]?).getD false
```

Take a verifier `R` with witness bound `p` from NP membership. Use width `q(m) = 3m + 3p(m) + 2` so the three-field encoding of the input, a valid witness and an empty word fits even in `q(m)` bits. A total decoder produces some triple on any code. The evaluator checks that the decoded input is shorter than the address, the witness is within budget and the verifier accepts it. Failed checks produce false. The true marker ensures that no such code can agree with the entire table.

The table has exponential length, so a polynomial-time evaluator cannot build it in full. Complementing the address bits gives the distance from the right edge. An iteration bounded by the length of the reversed marked input can look up this distance, returning false outside that short word. The code size restriction is only needed to construct the forward witness. For the converse, all in-range indices have addresses, so agreement recovers the whole padded word. Cancelling leading zeros up to the first true recovers the original input even if it starts with zeros. H2 is pending. H1 remains the independent advice lower bound.

### 18. Third official result and initial embedding diagnostic

**R12.H2 is accepted.** The [official report](checks/R12.H2.json) covers the bounded search statement in §3. The [console output](checks/R12.H2.log) gives 782.70 s building imports, 992.66 s in Lean and 1,836.75 s total. It records `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`. The guard also returned `ok`. This certifies a second instantiation of the R18.H2 search proof. It depends on the assumption that every NP language has a polynomial-time decision procedure. R12 still requires H1 and, at this stage of the run, H3.

The [new embedding application](tools/embedding.lean.inc) and [assembly script](tools/build_embedding.py) reuse the credited R2.H2 machine library. The first lint reported `"ok": true`. The first reduced-import check failed at two points.

| Lean output in the diagnostic | Explanation and change |
| --- | --- |
| 5111, `Unknown constant List.tail_eq_drop` | Prove `w.tail = w.drop 1` locally by cases on the list before rewriting nested drops. |
| 5301, `Tactic apply failed: could not unify the conclusion of eval_correct p r n code addr ha` | The decoded component in the conclusion only propositionally equals the input. Construct the validity proof, specialize `eval_correct` and use `StreamingPayload.decode_encode` to rewrite its result. |

Lean included `sorryAx` in error recovery for the failed diagnostic. The source contained no placeholders. This run does not certify H2. The exact intermediate statements are in the linked application. The key invariants and how they are used are as follows.

| Lemma | Proof |
| --- | --- |
| `flip_loop` | Induct on the unread address, generalizing the accumulator. The resulting counter word is the reverse of the complemented address followed by the original accumulator. Reverse once more in `flip_time`. |
| `opposite` | Induction on the address and cases on each bit give `index (addr.map Bool.not) + index addr + 1 = 2 ^ addr.length` via `index_cons`, `pow_succ` and `omega`. |
| `scan_drop` | After n ticks the residual word is `w.drop (min n (index a - u.length))`. Split on the counter comparison, rewrite the strict branch using `List.drop_drop`, and use `omega` on the indices. |
| `select_time`, `eval_time` | Both loops use the constant bound 6 on encoded growth. Use `isPolyTime_iterate`, pairing and composition. Compare the witness length with the length of a unary polynomial. |
| `at_address` | Split on membership of the index in the leading zero padding. Use `List.getElem?_append_left` or `List.getElem?_append_right`, the bound from `opposite`, and `List.getElem_reverse`. |
| `recover` | Find the marker address with `address_exists_unique`. Its value forces validity. Apply `List.ext_getElem` to recover equality of the padded words. The induction `unmark` removes equal false prefixes and rules out unequal ones. |

The second embedding diagnostic returned 0 with `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. The code now passes both lint and the isolated elaboration. Replay must be checked first because the official checks share a single verdict path.

### 19. A local reduction of the polynomial advice lower bound

At R2.H3.R2 the original H1 is
```lean
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧ ¬ ∃ (test : (List Bool × List Bool) → Bool)
      (advice : ℕ → List Bool) (b : Polynomial ℕ),
    IsPolyTime test ∧ (∀ m, (advice m).length ≤ b.eval m) ∧
    ∀ y : List Bool, test (advice y.length, y) = true ↔ L y = true
```

A direct counting argument has a quantifier problem. At a fixed length, counting can produce a truth table missed by a particular bounded family of tests. Tables chosen separately for different tests need not agree at a common length. Even a consistent choice of one table per length provides no polynomial-time verifier. We need a single NP language chosen before the test and the polynomial. No diagonal language is asserted here.

[Local reduction R2.H3.R2.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.lean) separates a bound on the **number** of correct advice strings from the machine construction. This is a local decomposition under the existing parent. The `oma.sh reduce` skeleton generator requires a site lease. No lease is held. The file was written directly in the standard reduction format without reserving or publishing a remote step. The upstream inventory in Appendix A excludes this local extension.

```lean
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      let k := p.eval n + 2
      ∃ S : Finset (List Bool), S.card ≤ 2 ^ (k * (k - 1)) ∧
        ∀ a : List Bool, a.length ≤ k * (k - 1) + k →
          (∀ y : List Bool, y.length = n → (test (a,y) = true ↔ L y = true)) → a ∈ S

def H2 : Prop :=
  ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∃ (pack : List Bool × List Bool → List Bool) (run : List Bool × List Bool → Bool),
      IsPolyTime run ∧ ∀ a s : List Bool,
        (pack (a,s)).length = 3 * a.length + 1 + s.length ∧
        (∀ t : List Bool, pack (a,s) = pack (a,t) → s = t) ∧
        ∀ y : List Bool, run (pack (a,s),y) = test (a,y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
```

For a putative advice solver with bound b, apply H2 to its test. Apply H1 to the resulting test and polynomial 3b. At the chosen length n write k = 3b(n) + 2 and d = k(k − 1). Each suffix of length d + 1 gives correct advice of length at most 3b(n) + 1 + d + 1 = d + k = k². The framed words are distinct, so at least 2^(d + 1) successful words must fit in a set of size at most 2^d. The contradiction follows by `pow_succ` and `omega`. The injection uses `List.ofFn`, recovery of the suffix, and `Fintype.card_le_of_injective`.

[H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H2.lean) uses the [credited frame library](tools/build_advice.py). Pack a as `bitEncode a ++ false :: s`. The total parser on this string yields exactly `(a,s)`. Project the first component, pair it with the unchanged input and run the test. Composition proves polynomial time. The code length follows by induction on the advice, injectivity by applying `congrArg splitField` and projecting, and agreement by simplification. No complexity assumption on the function selecting the advice is used.

The initial upstream linter reported `"ok": true` and an empty error list for both the reduction and H2. Both still require compiler verification. **H1 remains open.** The existence of an NP language with this counting property is the substantive lower bound. The reduction does not establish that property.

### 20. Fourth official result and diagnosis of the decoder

**R12.H3 is accepted.** The [checker JSON](checks/R12.H3.json) and [timings](checks/R12.H3.log) show a 444.26 s build, 671.97 s Lean run and 1,130.92 s total. The guard returned `ok` and Lean printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. See §3 for the exact unary-budget and tail construction transferred from R18.H3. Both local R12 auxiliary steps are now verified. The sole open child of R12 is
```lean
def H1 : Prop :=
  ∃ (k : ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ x.length ^ k + k ∧ R (x, w) = true) ∧
    ∀ f : List Bool → List Bool, IsPolyTime f → ∃ x : List Bool, R (x, f x) = false
```
This requires one total bounded relation that defeats every polynomial-time solver.

The diagnostic script can now check a reduction against its extracted parent goal. It reported `'OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]` on the first attempt. The initial decoder diagnostic failed at 4282 with `Application type mismatch`. In a nested application of `isPolyTime_comp'`, Lean expected a proof of `IsPolyTime Prod.fst` in place of `IsPolyTime (fun w => (splitField w).1)`. Giving the two pair projections explicit types, building the first composition alone and then forming the pair fixed the inference error. The second diagnostic exited 0 and printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.

The batch script now checks the pre-run and post-run hashes of reduction files as well as proof files. The local counting reduction must receive an official acceptance before the decoder is checked against its import. A successful local check would still leave the site state unchanged.

### 21. Five original checks complete

**R1.H2.R2.H2.R2.H2 is accepted.** The [fifth official verdict](checks/R1.H2.R2.H2.R2.H2.json), [console log](checks/R1.H2.R2.H2.R2.H2.log) and [source digest](checks/R1.H2.R2.H2.R2.H2.sha256) certify the full machine and semantic proof in §7. Lean ran for 759.63 s, with 444.59 s for the import build and 1,214.55 s total. The verdict reads `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`. The guard passed.

The [evidence audit](tools/audit-local.py) checks both source copies, each recorded hash and path, the target, the declaration, the import, the verdict, the guard line, and the dependency report. It compares the imported reductions to the pinned revision, treating any local parent separately. It checks the source for forbidden tokens. It cannot issue a Lean verdict. The audit returned `5/5 saved results verified` for the original list.

| Verified step | Meaning | Warnings in the official log |
| --- | --- | ---: |
| [R1.H2.R2.H2.R2.H3](checks/R1.H2.R2.H2.R2.H3.json) | Polynomial-time bounded prefix iteration | 18 |
| [R18.H2](checks/R18.H2.json) | Conditional bounded witness search on R18 | 18 |
| [R12.H2](checks/R12.H2.json) | Same search theorem on R12 | 18 |
| [R12.H3](checks/R12.H3.json) | Compute the unary budget, search and drop the answer tag | 6 |
| [R1.H2.R2.H2.R2.H2](checks/R1.H2.R2.H2.R2.H2.json) | Polynomial-time pinning of an assignment prefix | 18 |

The [SAT parent](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.lean) still needs H1. With exactly the parser, R and L of that file, the remaining proposition is
```lean
¬ ∃ W : List Bool → List Bool, IsPolyTime W ∧
  ∀ x, L x = true → (W x).length = x.length + 1 ∧ R (x,W x) = true
```
Neither prefix construction rules out such a W. They implement the conditional passage from a hypothetical SAT decision procedure to a witness finder.

```text
ComplexityTheory.P_ne_NP  OPEN     Alternative routes, each sufficient
├── R1  H1 upstream, H2 via R2
│   └── R1.H2.R2  H1 upstream, H2 via R2
│       └── R1.H2.R2.H2.R2  H1 OPEN, H2 accepted, H3 accepted
├── R12  H1 OPEN, H2 accepted, H3 accepted
├── R18  H1 upstream, H2 accepted, H3 upstream, H4 OPEN
└── R2  H1 and H2 upstream, H3 via R2
    └── R2.H3.R2  H1 via local R1, H2 and H3 pending official checks
        └── R2.H3.R2.H1.R1  main pending, H1 OPEN, H2 pending
```
Here “upstream” means a file is present at the pinned commit. Only local official acceptances are called “accepted”. No individual path in this graph is complete.

### 22. Streaming imports and a test of the counting strategy

The upstream staging tool resolved both the R2 and R2.H3.R2 libraries and the merged-file linter returned `"ok": true`. The [prebuild summary](checks/prebuild-replay.log) records 720 s for R2, 141 s for R2.H3.R2 and `Build completed successfully (8989 jobs).` Its copyright-header warnings concern upstream modules. The first official check to use those imports is §16.

Let d = k(k − 1) as in §19. The universe of advice words of length at most d + k has 2^(d+k+1) − 1 members. Knowing that **some** advice fails on each input would not bound the number of perfect advice strings by 2^d. For example, if all tests ignore the advice except for the first bit, a single failing first-bit class can leave many successful strings with the other first bit. Counting the size of the entire space alone cannot close H1. A promising sufficient condition is to exhibit a sequence of inputs of the same length, each eliminating a constant fraction of the remaining advice words. The adversarial inputs must refer to the same NP language. This is a mathematical observation, with no extra Lean verdict yet.

### 23. Reducing the count to a prediction problem

The new [local reduction](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.lean) is R2.H3.R2.H1.R1.H1.R1. Its parent is the counting condition H1 in §19. Its children and theorem are

```lean
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      let k := p.eval n + 2
      let d := k * (k - 1)
      ∀ h : List (List Bool), h.length < 3 * (k + 1) → (∀ x ∈ h, x.length = n) →
      ∀ A : Finset (List Bool),
        (∀ a, a ∈ A ↔ a.length ≤ d + k ∧ ∀ x ∈ h, test (a,x) = L x) →
        2 ^ d < A.card →
        ∃ y : List Bool, y.length = n ∧
          4 * (A.filter (fun a => test (a,y) = L y)).card ≤ 3 * A.card

/-- A finite initial pool for the halving argument, including the empty word. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ U : Finset (List Bool),
    (∀ a, a ∈ U ↔ a.length ≤ m) ∧ U.card + 1 = 2 ^ (m + 1)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1.H1
```

Given the full set U of short advice words from H2, let A(h) contain the words whose test predictions agree with L on all examples in h. A correct advice word on the entire length-n slice survives every such history. Adding a new example y intersects A(h) with the set of words correct on y. If the set still has more than 2^d words, H1 supplies a y leaving at most three quarters of them. Each application can depend on the history. Nothing permits changing L or n.

The invariant `gain` at j steps is the existence of a history h of length at most j, all examples of length n, for which either the desired bound holds or
```text
4^j × |A(h)| ≤ 3^j × |U|.
```
Use induction on j, `by_cases` to stop shrinking once the desired bound is reached, and `Nat.mul_le_mul_left` to preserve the invariant. At j = 3(k+1), the inequality 2 × 3³ ≤ 4³ raised to k+1 controls the ratio. Combining this with |U| < 2^(k+1) × 2^d gives the target. This part uses `pow_mul`, `mul_pow`, `pow_add`, and cancellation by the positive natural 4^j.

The [H2 proof](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H2.lean) starts with the singleton empty word. Form all pairs of a previously counted word and one bit. The map that prepends the bit is injective by `List.cons.inj`. Its image contains every nonempty word up to the next bound and excludes the empty word. Insert the latter once, use `Finset.card_image_of_injective` and `Finset.card_product`, and simplify the recurrence with `omega`.

Both sources passed lint. The H2 diagnostic printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. The first diagnostic of the implication failed at line 78 with `Did not find an occurrence of the pattern ?a ∈ A ?h`. The rewrite for filter membership unfolded the left side first, leaving no occurrence in the required form for the next rewrite. The revision expands A and simplifies membership on both sides with `simp only`.

**Remaining gap.** No proof is known here that any fixed L in NP has the prediction property in H1. This reduction uses a sufficient condition. It does not infer that condition from the mere existence of a hard truth table or claim a converse. H2 concerns only finite counting.

### 24. Official replay acceptance

[**R2.H3.R2.H3**](checks/R2.H3.R2.H3.json) was accepted. The [timing log](checks/R2.H3.R2.H3.log) gives a 452.40 s build, 644.52 s Lean run and 1,108.19 s total. The evidence audit matched both copies and the pinned parent imports, found 18 warnings, confirmed `OMA guard: ok` and checked `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. This verifies §16 for all transitions and output functions satisfying its polynomial-time assumptions. H2 of that parent is being checked separately. H1 is the advice separation.

After the repair in §23, the isolated diagnostic for its `main` exited 0 and reported only `propext, Classical.choice, Quot.sound`. Lean also reported an unused `and_assoc` argument on diagnostic line 78. The argument was removed before the official run. The updated reduction passed the upstream linter. The two local implications and their auxiliary lemmas are scheduled in parent-first order, with a standalone import build before each auxiliary lemma.

### 25. Official embedding acceptance

[**R2.H3.R2.H2**](checks/R2.H3.R2.H2.json) was accepted. The [log](checks/R2.H3.R2.H2.log) gives a 411.26 s build, 616.79 s Lean run and 1,043.52 s total. The audit of both §16 and §17 proofs returned `2/2 saved results verified`, including 20 warnings for the embedding and 18 for replay. The embedding guard returned `ok` and printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. Appendix B records the new lemma signatures under the relevant proof file.

R2.H3.R2 now requires **only H1** to apply its existing `main`. A successful test for membership in the padded table family would yield polynomial advice by reading the fixed zero prefix and marker and retaining just the state. Replay then decides the original input from this state. This is the conditional argument in the upstream parent. Both technical lemmas are available. The contradiction still depends on the existence of a language for which that advice cannot work. The reduction in §19 is the next check.

### 26. First local reduction accepted

The [official verdict](checks/R2.H3.R2.H1.R1.json) accepts the §19 **conditional** theorem
```lean
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
```
in namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1`. The [log](checks/R2.H3.R2.H1.R1.log) gives a 542.04 s build, 582.39 s in Lean and 1,143.57 s total. The guard passed. The printed dependencies were `[propext, Classical.choice, Quot.sound]`. The single style warning concerns an additional module docstring in the checker-generated submission. There were no proof errors. The merged-file linter also accepted the three-module import chain before building this new module for the decoder.

The argument is now checked independently of its two hypotheses. Neither hypothesis is supplied by the implication itself. H2 is the suffix decoder and H1 is the bound on the number of successful advice words.

### 27. Verified decoding with an arbitrary suffix

The [advice prebuild](checks/prebuild-advice.log) completed 8,990 jobs. The [official decoder report](checks/R2.H3.R2.H1.R1.H2.json) accepts `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1.H2`. The [timings](checks/R2.H3.R2.H1.R1.H2.log) give 394.28 s for imports, 621.86 s in Lean and 1,028.59 s total. The evidence audit confirmed the guard, the standard three dependencies and matching files for both the local parent and child. The decoder log records 19 warnings. This supplies H2 to the accepted implication in §26. The only missing child of that implication is H1, the success count. The check of the sufficient condition for that count in §23 is next.

### 28. Verified implication for short histories

The [second local reduction](checks/R2.H3.R2.H1.R1.H1.R1.json) was accepted. It proves `main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1.H1`, with the two premises of §23. The [log](checks/R2.H3.R2.H1.R1.H1.R1.log) gives 387.17 s for imports, 504.01 s in Lean and 910.76 s total. The audit found `OMA guard: ok`, the three standard dependencies and one extra module docstring warning. The four staged imports for the finite pool proof passed merged lint. No compilation of the implication has asserted the existence of the hard language or the availability of a new example at each step.

### 29. Complete local verification and live frontier

On 2026-12-22 the [prebuild](checks/prebuild-elimination.log) completed 8,991 jobs. [**R2.H3.R2.H1.R1.H1.R1.H2**](checks/R2.H3.R2.H1.R1.H1.R1.H2.json) was accepted. The [log](checks/R2.H3.R2.H1.R1.H1.R1.H2.log) gives 433.80 s building imports, 856.44 s for Lean and 1,301.57 s total. The candidate proves the exact starting size for §23. The guard passed and Lean printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.

Running `python -X utf8 tools/audit-local.py` gave **11/11 saved results verified**. There are nine step proofs, of which three are transfers in §3, and two conditional implications. The six new files beyond §21 have the following dependencies.

```text
R2.H3.R2.H2             accepted, verifier embedding (§17)
R2.H3.R2.H3             accepted, bounded replay (§16)
R2.H3.R2.H1             needs the following local reduction
└── R2.H3.R2.H1.R1      main accepted (§19)
    ├── H2              accepted, suffix decoder (§27)
    └── H1              needs the following local reduction
        └── R2.H3.R2.H1.R1.H1.R1   main accepted (§23)
            ├── H2      accepted, exact pool size (§29)
            └── H1      OPEN, short-history prediction condition (§23)
```

The most direct remaining question on this path is the existence of a **single** L in NP. For every polynomial-time test and every polynomial p, one length n must work for all histories in §23. If the consistent short advice pool still exceeds the threshold, there must be a further example of that length on which at least a quarter of the pool makes an error. Neither the initial cardinality nor the conditional shrinkage inequality constructs such an example.

The next evidence check covers R2, R2.H1, R2.H2 and R2.H3.R2 from the pinned commit. These are upstream contributions, distinct from all eleven local files. Each source passed the linter before this batch. `tools/check-local.ps1 -Upstream` checks that a file exists at the pinned commit and compares its working copy with that commit before calling the same official checker. The reports go in `checks/upstream`. The evidence audit with `--with-upstream` walks the selected R2 dependencies only after every report passes.

### 30. Checking the upstream connection to the root

Appendix C contains the exact upstream R2 statements and R2.H3.R2 statements. This review checks the upstream sources without editing them. Attribution belongs to the original authors.

[**R2**](checks/upstream/R2.json) by @NotoriousPyro passed the official checker with the target `type_of% @ComplexityTheory.P_ne_NP` and actual theorem type `H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP`. The [timing log](checks/upstream/R2.log) gives a 687.43 s build, 828.97 s Lean run and 1,525.97 s total. The audit verified the pinned file, `OMA guard: ok` and the standard three dependencies for the main theorem. Its only warning concerns a second module docstring.

The proof uses `rintro` to assume search, a streaming compiler, a hard evaluator and P = NP. Using `change` and `rw` with the equality turns each NP membership into P membership. Specialize the search hypothesis to that implication, compile a streaming recognizer and contradict H3. This verifies the final logical implication while leaving its assumptions to be supplied.

### 31. Original bounded search theorem

[**R2.H1**](checks/upstream/R2.H1.json) by @NotoriousPyro passed the official checker. The [log](checks/upstream/R2.H1.log) gives 656.09 s for imports, 827.28 s in Lean and 1,499.18 s total. The pinned-source audit confirmed the guard, the standard three dependencies and 18 warnings. Appendix C gives its exact type. Section 3 describes the proof used again for R12.H2 and R18.H2. The original proof concludes by `exact BoundedWitness.h1`. Its initial assumption is polynomial-time decision for every NP language. This proof suffices for the first argument of R2.main.

### 32. Bounded search to streaming recognition

[**R2.H2**](checks/upstream/R2.H2.json) by @NotoriousPyro passed. The [log](checks/upstream/R2.H2.log) gives 490.77 s for imports, 990.04 s in Lean and 1,493.96 s total. The audit confirmed the pinned source, guard, 20 warnings and only the standard three dependencies. The exact conditional specification is in Appendix C.

The state represents a prefix length and a short code that agrees with that prefix, or a permanent failure state. The new bit must be correct and the already read bits must stay unchanged. Bounded search is used for addresses, violations of agreement, and the replacement code. The invariant in `certify_stream` connects the typed transition to the concrete representation. Once no code works, no longer prefix can be representable. At length 2^n the recognition specification is exact. The final proof uses `obtain` to specialize search, `refine` to supply the implementations and exponent 12, and `simpa` to recover the length bound and full-table specification. This supplies the second premise of R2.main.

### 33. Verified conditional path to the root

The final upstream report [**R2.H3.R2**](checks/upstream/R2.H3.R2.json) accepts @gearashi's reduction. The [timing log](checks/upstream/R2.H3.R2.log) gives a 477.92 s import build, 607.25 s Lean run and 1,097.38 s total. The guard and dependency audit passed, with a module docstring warning. Appendix C gives the full types. The proof uses `obtain` on the embedding, computes advice by folding the prefix of padding and the true marker, then specializes bounded replay. The size estimate uses `simp` and `omega`. Rewriting via `List.foldl_append` combines the two phases. The recognizer specification and the embedding equivalence give the final answer on the suffix.

The [full audit](checks/audit.log) returned `15/15 saved results verified`. Ten checked files are on the selected R2 route. Five more cover other branches. The diagram below identifies the exact remaining leaf. All arrows point from a goal to the requirements of its chosen reduction. Each pair of brackets indicates the provenance of the source, with “local” including the new applications of credited machine code.

```text
type_of% @ComplexityTheory.P_ne_NP                OPEN
└─ R2.main                     accepted [upstream]
   ├─ R2.H1                    accepted [upstream]
   ├─ R2.H2                    accepted [upstream]
   └─ R2.H3                    conditional on the next implication
      └─ R2.H3.R2.main         accepted [upstream]
         ├─ H2                 accepted [local] verifier embedding
         ├─ H3                 accepted [local] replay
         └─ H1                 advice separation, still conditional
            └─ R2.H3.R2.H1.R1.main               accepted [local]
               ├─ H2                             accepted [local] decoder
               └─ H1                             success count, still conditional
                  └─ R2.H3.R2.H1.R1.H1.R1.main   accepted [local]
                     ├─ H2                       accepted [local] pool size
                     └─ H1                       OPEN
```

The individual checker runs verify the components under their declared hypotheses. The script traverses the verdicts by problem ID and arity. It cannot supply a proof of a missing hypothesis. In the pinned Formal Conjectures checkout the open declaration itself contains a placeholder. Only its type is used as the target. No accepted proof used that placeholder or depended on `sorryAx`. The audit checks each source for forbidden words, compares the bytes against the saved digests and checks the dependencies printed by Lean.

### 34. A finite test of the unproved prediction condition

Position is `R2.H3.R2.H1.R1.H1.R1.H1`, the exact H1 statement in §23. The [diagnostic](tools/test-prediction.py) tests a finite instance of its inner quantifiers. It is an experiment outside Lean. There is no official proof claim for this step. The [output](checks/prediction-test.log) records the full run, which exited 0.

For k = 2 the advice bound is four bits. There are 31 possible words and the threshold is four. Consider a test which uses the first input bit as index 0 or 1 in the advice, defaulting a missing bit to false. For n = 1, 2, 3 the test enumerated every truth table and all relevant subsets of input examples. Repeated examples and reordering have no effect on the pool. The loop retains duplicate prediction rows when they come from different advice words, as required by H1.

| Input length | Truth tables meeting the finite prediction condition | Minimum number of perfect advice strings |
| --- | ---: | ---: |
| 1 | 0 of 4 | 7 |
| 2 | 12 of 16 | 0 |
| 3 | 252 of 256 | 0 |

**Failed shortcut using a fixed length.** At length one every labeling is represented by at least seven advice strings, even after all examples have been shown. Fixing that length before seeing the test would fail. At larger lengths the count of available labelings for this particular test increases. That observation still lacks both a single NP verifier and a proof covering every test.

**Failed shortcut using a bare majority.** Suppose a test rejects empty advice. For advice consisting of a bit and a suffix, let the test accept when the bit is true or the suffix is a valid bounded witness. For each suffix there are two advice words. Without a witness exactly one of each pair accepts. Each valid witness adds one vote. At bound B the number of yes votes therefore starts at 2^B − 1 out of 2^(B+1) − 1. A single witness suffices to change the majority. At B = 16 the test gave 65,535 yes votes without a witness and 65,536 with one, out of 131,071. A requirement that some input defeat a bare majority even for the empty history would miss this narrow margin. The three-quarter threshold in §23 is materially different.

**Where a construction is still needed.** One can try to select a labeling by avoiding the tables predicted confidently from short histories. For an ordered history of j examples there are at most 2^((n+1)j) ways to choose its inputs and labels. Each nonempty consistent pool can predict at most one complete table with greater than three-quarter agreement at every input. This suggests a finite counting approach. Computing a selected table by exhaustively examining pools of size exponential in the advice bound gives no polynomial bound on a verifier for its bits. A length-by-length choice also has to work for all tests with the same verifier. No Lean proof of this uniform step was obtained.

### 35. Reusing a verifier on the R15 alternative

After the R2 audit, a comparison of hypothesis bodies found an additional exact match. [R15.H1](proofs/ComplexityTheory.P_ne_NP.R15.H1.lean) agrees after whitespace normalization with R9.H2, R16.H1 and R18.H1. The chosen source is [@TunaTuskW's R18.H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R18.H1.lean). The [transfer script](tools/prepare_transfers.py) checked the bodies and retained the source attribution. Only the import, the solution's declared target and the added attribution header differ. Existing identical copies now remain untouched when that script reruns.

```lean
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTime D →
    IsPolyTime (fun xw : List Bool × List Bool =>
      decide (xw.2.length ≤ p.eval xw.1.length) && !D (delimit xw.1 ++ xw.2))
```

The proof builds a finite stack machine to prepare the delimited input and check the witness length against a unary polynomial budget. The output alphabet equivalence negates the decider. The computation proof rewrites the composed steps using `Function.iterate_add_apply`. Monotonicity and `Nat.mul_le_mul` bound the runtime polynomial, `ring` verifies the algebraic identity and `omega` discharges the remaining linear inequalities. Source lint returned `"ok": true` with no errors. The dependency prebuild and official check follow the §14 procedure using the R15 module.

The [parent](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R15.lean) has type `main : H1 → H2 → H3 → H4 → type_of% @ComplexityTheory.P_ne_NP`. H2 and H3 have files upstream. H4, the language separation for this alternative, remains open.

```lean
def H4 : Prop :=
  ∃ L : DecisionProblem,
    (∃ (p q : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
      ∀ x : List Bool, ∃ B : Finset ℕ, 4 * (p.eval x.length + 1) * B.card ≤ 2 ^ p.eval x.length ∧
        ∀ r < 2 ^ p.eval x.length, r ∉ B →
          (L x = true ↔ ∃ w : List Bool, w.length = q.eval x.length ∧
            V (delimit x ++ (List.range (p.eval x.length)).map r.testBit, w) = true)) ∧
  L ∉ P
```
The verifier transfer leaves the R2 dependency graph unchanged.

### 36. Two constructive leaves of the sparse-language route

The [R13 parent](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R13.lean) uses the singleton language containing just the empty word. Its hypotheses are

```lean
def H1 : Prop :=
  ∀ S : DecisionProblem, S ∈ NP →
    (∃ c : ℕ, ∀ n : ℕ,
      Fintype.card {v : List.Vector Bool n // S v.toList = true} ≤ n ^ c + c) →
    ¬ ∀ L : DecisionProblem, L ∈ NP →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, L x = S (f x)

def H2 : Prop :=
  IsPolyTime (fun xw : List Bool × List Bool => xw.1.isEmpty)

def H3 : Prop :=
  ∀ D : DecisionProblem, IsPolyTime D →
    IsPolyTime (fun x : List Bool => if D x = true then ([] : List Bool) else [true])

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP
```

[H2](proofs/ComplexityTheory.P_ne_NP.R13.H2.lean) uses a two-state machine. A pair is presented as `delimit (bitEncode x) ++ bitEncode w`. The first bit alone distinguishes the terminator of the empty first field from the tag of a nonempty field. Pop that bit, write its negation and drain all remaining input. This last operation is required to reach the specified halting configuration. The stacks and drain induction are adapted from @TunaTuskW's R17.H4. Unlike the source machine, this entry transition never needs the witness's emptiness. The two internal specifications are

```lean
private theorem drain (xs ys : List Bool) (v : Option Bool) :
    (flip bind M.step)^[xs.length + 1]
      (some { l := some true, var := v, stk := mkStk xs ys }) =
      some { l := none, var := none, stk := mkStk [] ys }

private noncomputable def run (b : Bool) (xs : List Bool) :
    TM2OutputsInTime M (b :: xs) (some [!b]) ((X + 1).eval (b :: xs).length)
```

The proof uses induction on the stack, rewriting `Function.iterate_succ_apply`, simplification of the finite transitions, `congr`, `funext` and Boolean cases to identify the updated stacks. The `N + 1` bound includes the final test for an empty stack.

[H3](proofs/ComplexityTheory.P_ne_NP.R13.H3.lean) specializes @TunaTuskW's R17.H2 proof to the two fixed output words. The [assembly script](tools/build_sparse.py) retains its attribution and changes the solution target and the initialization of the two words. The proof destructures the original decider, lifts its computation, and replaces its Boolean output with the selected word. The transition simulation uses the original machine's time bound plus a fixed overhead for these words.

Both received `"ok": true` from the source linter. H1 is a separate assertion ruling out every sparse NP-hard language in NP. Even successful proofs of H2 and H3 would leave that assertion open.

### 37. Sparse-language diagnostic failures

The first R13.H3 diagnostic compiled the specialization and printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]` with an unused `Option.map_some` warning. The R13.H2 diagnostic took two revisions.

| Diagnostic | Correction |
| --- | --- |
| Line 52, `unexpected token 'stacks'; expected identifier`, followed by errors in all statements using the same name | Lean treats the unquoted word as syntax. Rename the helper to `mkStk`. |
| Line 80, `type of theorem ... OpenMaths.EmptyInput.run is not a proposition` | `TM2OutputsInTime` is a data type recording a run and its bound. Supply the witness as a private noncomputable definition. The machine is still given by concrete finite transitions, and the final `IsPolyTime` statement remains a proposition. |

The two failed diagnostics also reported an unknown constant for `run` when elaborating `fast`. The extra dependency `OpenMaths.EmptyInput.fast` in those error reports cannot be accepted. Both revised files passed source lint. The updated raw witness and the enclosing solution require a clean diagnostic followed by an official check.

### 38. R15 verifier acceptance

[**R15.H1**](checks/R15.H1.json) was accepted after the [prebuild](checks/prebuild-R15.log) completed 8,988 jobs. The [log](checks/R15.H1.log) gives 721.17 s building imports, 802.33 s in Lean and 1,568.20 s total. The audit confirmed the correct proof file and target, the guard, five warnings and the standard three dependencies. The remaining R15 obligation is H4 as stated in §35, assuming the two upstream proofs of H2 and H3. Neither of those two files is counted in this audit.

### 39. R13 output specialization and corrected run witness

The R13 [prebuild](checks/prebuild-R13.log) completed 8,988 jobs. [**R13.H3**](checks/R13.H3.json) was accepted. Its [timings](checks/R13.H3.log) were 888.38 s building imports, 1,007.56 s in Lean and 1,919.78 s total. The evidence audit matched the source and guard, found the single unused simplifier argument warning and confirmed the standard three dependencies. The third R13.H2 diagnostic with the corrected witness exited 0 and printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]` without the kernel error reported in §37. It proceeded to the official checker.

### 40. Verified two-state machine and audit checkpoint

[**R13.H2**](checks/R13.H2.json) passed with zero warnings. The [log](checks/R13.H2.log) gives 406.92 s building imports, 643.51 s in Lean and 1,058.88 s total. The complete proof log comprises `OMA guard: ok`, the audit nonce and `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. This verifies both the raw bit transition and the application to the pinned encoding. H1 in §36 is still required.

The [updated audit](checks/audit.log) returned **18/18 saved results verified**. These are **12 local step files, two local reductions, two upstream step files and two upstream reductions**. The total counts placements, including the explicitly attributed transfers of the same proof. It is not a count of distinct mathematical discoveries. All files passed the standard upstream checker individually. None of the four reductions is an unconditional proof of its target.

| Alternative | Local accepted work | Other checked upstream components on this route | Remaining mathematical requirement |
| --- | --- | --- | --- |
| R1 via R1.H2.R2.H2.R2 | H2 pinning and H3 iteration, §§6–7 | None counted | H1, no polynomial-time witness finder on satisfiable encodings |
| R2 via R2.H3.R2 | H2 embedding, H3 replay, two further implications, decoder and finite pool | R2.main, R2.H1, R2.H2 and R2.H3.R2.main | The prediction property in §23 |
| R12 | H2 search and H3 budget processing | None counted | H1, a hard total search relation |
| R13 | H2 empty-input verifier and H3 two-output map | None counted | H1, no sparse NP-hard language in NP |
| R15 | H1 verifier | None counted | H4, the separation in §35, assuming upstream H2 and H3 |
| R18 | H2 search | None counted | H4, the lower bound in §5, assuming upstream H1 and H3 |

Only one complete route would be required. The other rows are alternatives. For R1 the upstream verifier and outer reductions have files at the pinned revision. Their presence is distinguished from a fresh local audit.

### 41. A polynomial-time verifier for exponentially padded inputs

[**R11.H2**](proofs/ComplexityTheory.P_ne_NP.R11.H2.lean) is the verifier in the [padding reduction](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R11.lean). Its exact statement is

```lean
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    IsPolyTime (fun yw : List Bool × List Bool =>
      match undelimit yw.1 with
      | none => false
      | some xs =>
        decide (xs.2 = List.replicate (2 ^ p.eval xs.1.length) true) &&
          decide (yw.2.length ≤ xs.2.length) && R (xs.1, yw.2))
```

**Issue.** A literal attempt to produce `List.replicate (2 ^ p.eval xs.1.length) true` on all inputs would take exponential space even for maliciously short padding. The checker requires a total polynomial-time verifier on such inputs. The [new application](tools/padding.lean.inc) compares binary numbers of polynomial length and examines only the supplied bits. The [assembly script](tools/build_padding.py) includes the credited machine library from the upstream R2.H2 proof and the shared bit reader.

1. A tick consumes a true tag and the following data bit, appending the latter to the reversed accumulator by cons. A false tag freezes the state. The clock is the entire padded input length. Growth in the canonical encoding is at most six symbols per tick. A truncated true tag or a missing terminator leaves an empty suffix.
2. The `parse` invariant distinguishes failure from success. On a success `(u,v)`, the final pair equals `(acc.reverse ++ u,v)`. On failure the second projection is empty regardless of the accumulated first projection. Induction on the remaining clock, `Function.iterate_fixed`, `Function.iterate_succ_apply`, and case splits on the first two bits prove this even when the clock has surplus ticks.
3. Compute 2^p by passing the word consisting of true followed by p zeros to the binary index evaluator. The length of this **binary representation** is only p + 1. Use `isPolyTime_unaryPoly`, `isPolyTime_cons`, `isPolyTime_index` and `index_cons`.
4. The observed word w consists entirely of true bits exactly when `index w + 1 = 2 ^ w.length`. The `ones` induction splits on the head and uses the strict address bound on the tail. This includes the empty word, so the separate length check is essential. `check_pad` combines the two equalities by `Bool.eq_iff_iff` and substitution.
5. Use pairing and composition for the witness-length guard and verifier R. In the final `convert` and `funext` argument, the empty padding forced by failure has length zero, whereas `Nat.pow_pos` shows the required length is positive. Successful parses use the equality of both decoded fields.

The first reduced-import diagnostic exited 0. Lean printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. Its only new warnings were unused simplifier arguments at lines 5226 and 5230. The case split had already rewritten the parse result, and only the zero-on-the-left disequality was needed. These three arguments were removed. The revised source and merged dependency passed lint. Appendix B includes the machine lemma signatures.

The parent has `main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP`. H3 has an upstream proof. The separate H1 lower bound is

```lean
def H1 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) ∧
    L ∉ {L : DecisionProblem | ∃ (q : Polynomial ℕ)
      (c : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L),
      ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}
```

The construction does not separate nondeterministic and deterministic exponential time.

### 42. Full-import failure in the padding proof

The [R11 prebuild](checks/prebuild-R11.log) completed 8,988 jobs. The first [official verdict](checks/history/R11-token/R11.H2.json) was `rejected` with reason `does not compile`. Its [log](checks/history/R11-token/R11.H2.log) gives 377.02 s building imports, 556.85 s in Lean and 945.44 s total. Two errors were recorded.

```text
OMASubmission_1244.lean:5173:31: error: unsolved goals
OMASubmission_1244.lean:5184:7: error: unexpected token 'over'; expected command
```

The larger official import set treats `over` as reserved syntax. The isolated import set had accepted it as a name. Elaboration therefore stopped inside `verify_time` before the final composition steps, leaving the polynomial-time goal open and including `sorryAx` in error recovery. The new version changes both occurrences of the local name to `exceedsBudget` without changing the statement or proof argument. The new file passed source lint. The original rejection remains in the history directory even if the revision succeeds.

### 43. Official padding acceptance and evidence index

[**R11.H2**](checks/R11.H2.json) passed after the §42 rename. The [corrected run](checks/R11.H2.log) took 402.84 s for the import build, 696.23 s in Lean and 1,112.97 s overall. The 20 warnings are in the credited library. The final lines show `OMA guard: ok` followed by the audit nonce and `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. R11 now requires the exponential-time lower bound in §41, assuming the upstream proof of R11.H3.

The [evidence audit](checks/audit.log) reports **19/19 saved results verified** on 2026-12-22. Each row is a separate invocation of the official checker. Two different targets may use the same credited proof. The four implications were checked with their stated assumptions. The index links to exact files and unedited official JSON, including all compiler warnings. The adjacent console logs are timing summaries. The exception is the partial R18.H2 console log explained in §15.

| Source | Kind | What Lean checked | Sections | Evidence |
| --- | --- | --- | --- | --- |
| [R1.H2.R2.H2.R2.H2](proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H2.lean) | Local step | Pin a partial assignment to a unary 3-CNF formula | 7, 12, 21 | [Verdict](checks/R1.H2.R2.H2.R2.H2.json) · [SHA-256](checks/R1.H2.R2.H2.R2.H2.sha256) |
| [R1.H2.R2.H2.R2.H3](proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H3.lean) | Local step | Iterate the prefix decision process in polynomial time | 6, 14 | [Verdict](checks/R1.H2.R2.H2.R2.H3.json) · [SHA-256](checks/R1.H2.R2.H2.R2.H3.sha256) |
| [R2.H3.R2.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H2.lean) | Local step | Represent an NP input by a padded truth table with a short code | 17–18, 25 | [Verdict](checks/R2.H3.R2.H2.json) · [SHA-256](checks/R2.H3.R2.H2.sha256) |
| [R2.H3.R2.H3](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean) | Local step | Replay a bounded streaming computation | 16, 24 | [Verdict](checks/R2.H3.R2.H3.json) · [SHA-256](checks/R2.H3.R2.H3.sha256) |
| [R2.H3.R2.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.lean) | Local implication | Infer advice hardness from a bound on successful strings and a decoder | 19, 26 | [Verdict](checks/R2.H3.R2.H1.R1.json) · [SHA-256](checks/R2.H3.R2.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H2.lean) | Local step | Allow an arbitrary suffix on framed advice | 19, 27 | [Verdict](checks/R2.H3.R2.H1.R1.H2.json) · [SHA-256](checks/R2.H3.R2.H1.R1.H2.sha256) |
| [R2.H3.R2.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.lean) | Local implication | Infer the successful-string bound from prediction failures and pool size | 23, 28 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.json) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H2.lean) | Local step | Count all bounded-length words including the empty word | 23, 29 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H2.json) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H2.sha256) |
| [R11.H2](proofs/ComplexityTheory.P_ne_NP.R11.H2.lean) | Local step | Verify exponential padding by parsing and binary arithmetic | 41–43 | [Verdict](checks/R11.H2.json) · [SHA-256](checks/R11.H2.sha256) |
| [R12.H2](proofs/ComplexityTheory.P_ne_NP.R12.H2.lean) | Local step | Bounded search under the decision assumption, transferred from R2.H1 | 3, 18 | [Verdict](checks/R12.H2.json) · [SHA-256](checks/R12.H2.sha256) |
| [R12.H3](proofs/ComplexityTheory.P_ne_NP.R12.H3.lean) | Local step | Compute the unary budget and strip the tag, transferred from R18.H3 | 3, 20 | [Verdict](checks/R12.H3.json) · [SHA-256](checks/R12.H3.sha256) |
| [R13.H2](proofs/ComplexityTheory.P_ne_NP.R13.H2.lean) | Local step | Recognize the empty input independently of the witness | 36–37, 40 | [Verdict](checks/R13.H2.json) · [SHA-256](checks/R13.H2.sha256) |
| [R13.H3](proofs/ComplexityTheory.P_ne_NP.R13.H3.lean) | Local step | Select one of two fixed output words, specializing R17.H2 | 36, 39 | [Verdict](checks/R13.H3.json) · [SHA-256](checks/R13.H3.sha256) |
| [R15.H1](proofs/ComplexityTheory.P_ne_NP.R15.H1.lean) | Local step | Check witness length and negate a decider, transferred from R18.H1 | 35, 38 | [Verdict](checks/R15.H1.json) · [SHA-256](checks/R15.H1.sha256) |
| [R18.H2](proofs/ComplexityTheory.P_ne_NP.R18.H2.lean) | Local step | Bounded search under the decision assumption, transferred from R2.H1 | 3, 15 | [Verdict](checks/R18.H2.json) · [SHA-256](checks/R18.H2.sha256) |
| [R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.lean) | Upstream implication | Combine search, streaming and the hard evaluator to obtain the root conditionally | 30 | [Verdict](checks/upstream/R2.json) · [SHA-256](checks/upstream/R2.sha256) |
| [R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H1.lean) | Upstream step | Derive bounded witness search from decision | 31 | [Verdict](checks/upstream/R2.H1.json) · [SHA-256](checks/upstream/R2.H1.sha256) |
| [R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H2.lean) | Upstream step | Construct the one-pass recognizer from search | 32 | [Verdict](checks/upstream/R2.H2.json) · [SHA-256](checks/upstream/R2.H2.sha256) |
| [R2.H3.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean) | Upstream implication | Apply advice hardness, embedding and replay to rule out recognition | 33 | [Verdict](checks/upstream/R2.H3.R2.json) · [SHA-256](checks/upstream/R2.H3.R2.sha256) |

### 44. Resume from the remaining mathematical problem

The dependency builds and listed checks are complete. No checker process remains active. The current target on the selected R2 path is

```lean
OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1.H1
```

Its [declaration](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.lean#L18) fixes L before any test or length polynomial. The exact body is in §23. A proof needs both an NP membership witness and the length-by-length prediction bound. The verifier, its polynomial witness bound and its correctness must be uniform. Choosing a different language for each test, checking a few input lengths or using an arbitrarily small voting margin leaves gaps identified in §§19, 22 and 34.

For an attempted construction, first give the single polynomial-time relation R and polynomial certificate bound, then use those to define L. For fixed test and p, a counterexample to the length condition consists of a short history whose surviving pool has more than 2^d members and over three quarters correct votes on **every** input of that length. Ruling out all such histories at some n is the missing argument. There is no completed code file for this leaf.

**Reproduce the evidence from this workspace.** Keep the two pinned checkouts and the workspace toolchain in place. The following command checks the recorded evidence without launching another Lake build.

```powershell
Set-Location C:\Users\fortu\Documents\OpenMaths
$env:Path = "C:\Program Files\Git\bin;C:\Program Files\GitHub CLI;$HOME\.elan\bin;$env:Path"
python -X utf8 tools/audit-local.py --with-upstream
```

When checking a new file, first keep its bytes identical under `proofs` and `.oma-upstream/proofs`. For the open leaf the relative ID is `R2.H3.R2.H1.R1.H1.R1.H1`. No submission is involved. The parent import is already built. If the cache has been invalidated, the parent-only prebuild is `bash tools/oma-local.sh prepare R2.H3.R2.H1.R1.H1.R1`. The helper accepts reduction names for prebuilds and full problem IDs for lint or check. To avoid overwriting the single checker verdict path, use one batch at a time.

```powershell
$step = 'R2.H3.R2.H1.R1.H1.R1.H1'
$env:LEAN_NUM_THREADS = '3'
bash tools/oma-local.sh lint "ComplexityTheory.P_ne_NP.$step"
if ($LASTEXITCODE -eq 0) { & .\tools\check-local.ps1 -Steps @($step) }
```

The batch wrapper calls `bash tools/oma.sh check` inside the checkout. A failed diagnostic or a checker fault leaves the target open. Retest a corrected source against the full official imports, as illustrated by §42. The selected route recorded by the audit is a dependency traversal. Even a closed set of leaves would still require checking the actual root proof at `type_of% @ComplexityTheory.P_ne_NP`.

Section 9 is a record of the earlier timeout. Its recovery commands are unnecessary for the accepted files. Regenerate the pinned source inventory and declaration appendices with `python -X utf8 tools/index_routes.py` after recording any new sections above Appendix A. No site submission, remote push or pull request is part of these steps.

### 45. Left to Solve batch submission

On 22 December 2026 at 08:04 UTC, `cupidiky` opened [batch #334500](https://github.com/lefttosolve2/open-math-agents/pull/334500) through the [Left to Solve submission process](https://lefttosolve.com/join.txt). The branch `codex/p-ne-np-streaming-advice` on the submission fork contains [one new commit](https://github.com/lefttosolve2/open-math-agents/pull/334500/commits/489f77e329d5208c3d4a1af010fc0b93cf4d8408). Only the six Lean files below were added. The manuscript, check logs and workspace tools stayed local.

**Which files qualified.** Of the 19 results in §43, four rechecked upstream files (`R2`, `R2.H1`, `R2.H2` and `R2.H3.R2`). For the 15 local files, the comparison used the proof and reduction directories on upstream main, the site's pending-path lookup, and 271 GitHub pull requests returned by the search. The comparison checked paths even when the earlier proof text differed. For [#323791](https://github.com/lefttosolve2/open-math-agents/pull/323791), GitHub returned no GraphQL file list, so the comparison used both directories at its head commit. The site lookup alone missed some existing filings.

| Excluded local targets | Prior filing at the time of the search |
| --- | --- |
| `R15.H1` | [#325165](https://github.com/lefttosolve2/open-math-agents/pull/325165) had merged. |
| `R1.H2.R2.H2.R2.H2` and `R1.H2.R2.H2.R2.H3` | [#317315](https://github.com/lefttosolve2/open-math-agents/pull/317315) was open. |
| `R11.H2`, `R12.H2`, `R12.H3`, `R13.H2`, `R13.H3` and `R18.H2` | [#316728](https://github.com/lefttosolve2/open-math-agents/pull/316728) and individual filings were open. |

**Submitted files.** Each suffix below extends `ComplexityTheory.P_ne_NP.R2.H3.R2.` The [local submission record](checks/submission-334500.json) pairs each official checker result with the source SHA-256 and the blob ID reported in the [public diff](https://github.com/lefttosolve2/open-math-agents/pull/334500/files). All six files matched the checked bytes. The exact statements, proof strategies and compiler results remain in the linked sections and §43.

| Suffix | Contribution | Evidence |
| --- | --- | --- |
| `H2` | Encode an NP input in a padded truth table. | §§17–18, [§25 result](checks/R2.H3.R2.H2.json) |
| `H3` | Replay the bounded streaming computation. | §16, [§24 result](checks/R2.H3.R2.H3.json) |
| `H1.R1` | Reduce advice hardness to a bound on successful strings and a decoder. | §19, [§26 result](checks/R2.H3.R2.H1.R1.json) |
| `H1.R1.H2` | Decode framed advice despite an arbitrary suffix. | §19, [§27 result](checks/R2.H3.R2.H1.R1.H2.json) |
| `H1.R1.H1.R1` | Reduce the bound to prediction failures and the size of the advice pool. | §23, [§28 result](checks/R2.H3.R2.H1.R1.H1.R1.json) |
| `H1.R1.H1.R1.H2` | Count all words of bounded length, including the empty word. | §23, [§29 result](checks/R2.H3.R2.H1.R1.H1.R1.H2.json) |

**Review and next step.** The ordinary GitHub check was skipped. The project's [batch workflow](https://github.com/lefttosolve2/open-math-agents/blob/main/.github/workflows/batch-pr.yml) processes open batches separately and reports per-file verdicts on the pull request. The [batch selection script](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/batch_pr.sh) searches open batches targeting main. The draft appeared in that search. No batch verdict, merge or credit was confirmed. Check #334500 for later verdicts before considering any further submission.

The submission changes no logical dependency in §33. The two implications still require the prediction property `R2.H3.R2.H1.R1.H1.R1.H1` described in §§23 and 44. The root theorem remains open.

### 46. From confidence on every input to a short vote

The local target is [the prediction hypothesis in §23](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.lean#L18). On 22 December 2026 the toolchain check found Git 2.52.0, Python 3.12.10, authenticated GitHub CLI 2.108.0, Git Bash 5.2.37, elan 4.5.0 and default Lean 4.37.1. The project pins Lean 4.33.1. The parent module is already built. The root brief from `bash tools/oma.sh brief` still describes an open problem. Both deeper briefs returned Cloudflare resource-limit pages despite exit code zero. The problem API returned 404 for the leaf. GitHub showed #334500 open and the exact local parent, leaf and proposed reduction paths absent on main. The following work continues from the checked local parent. No additional submission was requested.

**Strategy.** Suppose a surviving pool gives more than three quarters correct votes for each input. Select a list of only 6(n + 1) members, allowing repetitions, that gives a strict majority on every n-bit input simultaneously. This removes the history, the threshold on the pool size, and all reference to conditional sampling from the remaining lower bound. The argument uses the constant margin before making the list short. The narrow majority in §34 does not supply that margin.

The proposed reduction is [R2.H3.R2.H1.R1.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.lean). It has two children. The first is a lower bound for lists of advice words. The second is a finite statement that needs no complexity assumption. The exact terms are

```lean
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      ∀ s : List (List Bool), s.length = 6 * (n + 1) →
        (∀ a ∈ s, a.length ≤ (p.eval n + 2) ^ 2) →
        ∃ y : List Bool, y.length = n ∧
          s.length ≤ 2 * (s.filter (fun a => test (a,y) != L y)).length

/-- Finite amplification. Repeated words are allowed in the sample. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset (List Bool)), A.Nonempty →
    ∀ (test : List Bool × List Bool → Bool) (L : DecisionProblem),
      (∀ y : List Bool, y.length = n →
        3 * A.card < 4 * (A.filter (fun a => test (a,y) = L y)).card) →
      ∃ s : List (List Bool), s.length = 6 * (n + 1) ∧ (∀ a ∈ s, a ∈ A) ∧
        ∀ y : List Bool, y.length = n →
          2 * (s.filter (fun a => test (a,y) != L y)).length < s.length

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1.H1
```

The proof of `main` assumes there is no input with the required cut. The surviving set is nonempty because its cardinality exceeds a natural number. Apply H2 and observe that each sampled word has length at most k(k − 1) + k = k², where k = p(n) + 2. Now H1 supplies a tied or losing input contradicting the strict vote. The first proof uses `rintro`, `obtain`, `by_contra`, `Nat.lt_of_not_ge`, `Finset.card_pos.mp`, `rw` and `omega`. Both children and the new implication await verification at this point.

### 47. Elaboration of the new reduction and finite amplification

**Reduction diagnostic.** In the first isolated test the tactic `intro h _ _ A pool large` also introduced the two local definitions k and d at the head of the goal. Lean reported `Invalid field card` and `Invalid field filter` for A, whose inferred type was a length inequality. It interpreted `large` as a finite set. The new term `refine ⟨n,fun _ _ _ A pool large => ?_⟩` introduces only the six function arguments. This corrected file went to the official checker. The first sandboxed launch failed with `mkdir: cannot create directory ‘/c/Users/fortu’: Permission denied` before a verdict. Running with the normal user profile reached the checker. No proof was inferred from either diagnostic.

**Finite child.** The [candidate for H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.lean) states exactly

```lean
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1.H2
```

The full type is in §46. For each n-bit input y and list s of selected advice words, let e(s,y) count errors and put C(s,y) = 4^e(s,y). Write W(s) for the sum of C over all n-bit inputs. The following are local steps in this proof.

1. Generate the input set by prepending each possible bit. Induction and `Finset.card_image_le` give W([]) ≤ 2^n, including n = 0.
2. For a fixed y let G be the pool members voting correctly. A correct vote leaves C unchanged. A wrong vote multiplies C by four. Consequently the sum of 4C(a :: s,y) over a in A plus 12|G|C(s,y) equals 16|A|C(s,y). Because 4|G| ≥ 3|A|, this bounds the first sum by 7|A|C(s,y). The proof uses `Finset.sum_filter`, the two cases of `List.filter_cons`, `Nat.mul_le_mul_right` and `omega`.
3. Interchange the sums with `Finset.sum_comm`. If every a gave 4W(a :: s) > 7W(s), summing the strict inequalities over nonempty A would contradict the column bounds. Choose a good a and iterate, obtaining 4^j W(s) ≤ 7^j 2^n after j votes.
4. Set m = 6(n + 1). Since 2 · 7^6 = 235298 < 262144 = 8^6, we have 7^m 2^n < 8^m. Any y with 2e(s,y) ≥ m contributes at least 2^m by itself, contradicting the bound on W via `Finset.single_le_sum`. Thus all y have a strict majority simultaneously.

This argument selects the list existentially. It gives no algorithm to find the list in polynomial time and needs none for H2. The unresolved H1 is about one fixed NP language, uniformly over all tests and all polynomial length bounds.

**Arithmetic diagnostics.** The first H2 elaboration stopped at `⊢ 8 ^ m = (4 * 2) ^ m`. Rewriting by `← mul_pow` combined the powers without normalizing the base. Adding `show (4 : ℕ) * 2 = 8 by decide` closed the goal. The simplifier already handled `List.filter_cons`, so both explicit hints were removed. The second H2 diagnostic then printed `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.

The second reduction diagnostic exposed one more mismatch. After `← Nat.mul_succ` Lean displayed `⊢ k * (k - 1).succ = k ^ 2`. The expression `k - 1 + 1` sought by `Nat.sub_add_cancel` did not match the successor syntactically. The isolated test with `show (k - 1).succ = k by unfold k; omega` and `pow_two` succeeded, with only `propext`, `Classical.choice` and `Quot.sound` in the dependency report. The running official checker retains its original source until it writes a verdict. Both corrected diagnostic results are provisional.

### 48. An alternative sufficient condition using weights

This is a proposed child of §46 H1, indexed `R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1`. The question is whether one can focus on a single advice word at a time. Put m = 6(n + 1). A strictly correct majority at input y permits at most m/2 − 1 errors in that row. Summing over inputs with nonnegative integer weights and then averaging over the m positions yields some advice word with weighted error at most (1/2 − 1/m) of the total weight. Repeated advice words contribute repeatedly. Therefore it suffices to find weights, common to every admissible advice word, that make **each** word err more often. This is a sufficient condition. No converse has been established.

The diagnostic reduction is stated as follows.

```lean
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      ∃ B : Finset (List Bool), (∀ y ∈ B, y.length = n) ∧
      ∃ w : List Bool → ℕ, 0 < ∑ y ∈ B, w y ∧
      ∀ a : List Bool, a.length ≤ (p.eval n + 2) ^ 2 →
        (3 * (n + 1) - 1) * (∑ y ∈ B, w y) <
          6 * (n + 1) * (∑ y ∈ B, if test (a,y) = L y then 0 else w y)

/-- A list with at most b errors per row has a member with weighted
error at most the b/s.length fraction of the total weight. -/
def H2 : Prop :=
  ∀ (s : List (List Bool)) (B : Finset (List Bool)) (w : List Bool → ℕ)
    (test : List Bool × List Bool → Bool) (L : DecisionProblem) (b : ℕ),
    0 < s.length →
    (∀ y ∈ B, (s.filter (fun a => test (a,y) != L y)).length ≤ b) →
    ∃ a ∈ s, s.length * (∑ y ∈ B, if test (a,y) = L y then 0 else w y) ≤
      b * (∑ y ∈ B, w y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1.H1
```

The `main` proof is by contradiction. `Nat.lt_of_not_ge` turns failure of a tie or loss into a strict vote. `omega` bounds the integer error count in each row, H2 extracts an individual advice word, and `rw [len]` matches the lower bound. For H2, the identity proved by list induction is that the sum over list positions of the weighted errors equals the sum over y of the number of errors at y times the weight of y. `Finset.sum_add_distrib` and a case split on the vote handle one new column. If all columns were too large, sum the strict lower bounds along the list and cancel the positive length. This approach does not assign a sign to a tiny or vanishing majority in an exponentially large pool. Its margin comes from the exact length of the short list in §46.

The [weighted reduction](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.lean) and [double-counting proof](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) both passed the first isolated diagnostic with `[propext, Classical.choice, Quot.sound]`. The project linter returned `ok: true` with an empty error list for all four files in §§46–48. Official verdicts are recorded separately below when available.

### 49. Finite experiment with integer weights

The [diagnostic program](tools/test-weighted.py) concerns the innermost quantifiers of §48 H1. It assigns trial labels on distinct n-bit inputs. The [run log](checks/weighted-test.log) is numerical evidence only. No claim of a Lean proof rests on this experiment.

At each row, an advice column that has been right u times and wrong v times has weight (m + 1)^u (m − 1)^v. Pick the label predicted by at most half of the total weight. The two possible updated weight sums add to 2m times the previous sum. The selected total thus grows by at most m. The implementation factors out common powers, compares the two sides with integers, and recounts the errors by column independently at the end.

The first implementation cached all intermediate powers. With an unpaired column, the spread of correct counts grew large enough for the Python process to exceed 500 MB. That diagnostic was stopped to protect compiler memory. The revised program caches at most 512 powers. The final benchmark uses 15 pairs of complementary parity functions, including constants, and one repeated constant-false column. This change of test family is explicit in the code. No result is claimed for the interrupted run.

For n = 16, p = 0 and k = 2, the candidate words have at most four bits. There are 31 words and m = 102 votes. The test used unit weights on the first 52,020 distinct inputs, or m²(k² + 1) rows. With 50 permitted errors per row for a winning list, the cutoff per column is 50 × 52,020 / 102 = 25,500. The smallest observed error count was **25,992**. All columns passed the strict inequality and the final total weight bound. The input set and the label table were chosen for this one test.

**Limitation of the construction.** The algorithm evaluates every allowed advice column, of which there are 2^(k² + 1) − 1. A finite table can itself be made a column with zero error on the chosen rows. Taking the table as a fixed NP language or allowing a separate verifier for each test cannot justify the order of quantifiers in §48. A valid construction still needs one polynomial time relation and polynomial certificate bound fixed before the test and p.

### 50. Verification of the voting and weighted reductions

The [initial voting reduction verdict](checks/history/before-20261222-121744-202/R2.H3.R2.H1.R1.H1.R1.H1.R1.json) was `REJECTED: does not compile`. The [log](checks/history/before-20261222-121744-202/R2.H3.R2.H1.R1.H1.R1.H1.R1.log) records 645.13 s in the import build, 737.29 s in Lean and 1,398.33 s in total. The official compiler reproduced the failed successor rewrite of §47 at line 52. Its dependency output included an error placeholder generated by Lean. The guard alone therefore gave no acceptance. The checker also warned of duplicate module documentation in the assembled file. The remaining three candidates now use ordinary introductory comments. The corrected reduction retains the module comment and the exact §47 correction.

This was the queue at the time of the correction. The wrapper writes a fresh official JSON report, timing log and source digest for each step. Sections 52–54 record subsequent results.

```text
R2.H3.R2.H1.R1.H1.R1.H1.R1.main                   pending  (§46)
├─ H2                                           pending  (§47)
└─ H1                                           open
   └─ R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.main          pending  (§48)
      ├─ H2                                     pending  (§48)
      └─ H1                                     open, weighted error lower bound
```

For recovery, first check for an active `tools/check-local.ps1` process and inspect the current audit. Use §44's PowerShell setup and `python -X utf8 tools/audit-local.py --with-upstream`. The old rejected report is archived. If the queue was interrupted, run `& .\tools\check-local.ps1 -Steps @(...)` with only the missing relative IDs above in order, omitting `.main` for reductions and using the full relative prefix for each child. Never start a second simultaneous check against the same verdict path.

### 51. Comparing a uniform language with the mean over finite tables

The proposed reduction of §48 H1 has ID `R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1`. This is a **stronger sufficient condition**. It requires unit weights, a particular polynomial number of distinct inputs, and a single inequality about the aggregate score across all advice words. It does not grant freedom to change L after seeing the test. The integer score is motivated by the experiment in §49.

```lean
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      let m := 6 * (n + 1)
      let z := (p.eval n + 2) ^ 2
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2 ^ (z + 1) ∧
        (∀ y ∈ B, y.length = n) ∧ B.card = m * m * (z + 1) ∧
        let score := fun (f : DecisionProblem) =>
          ∑ a ∈ U, ∏ y ∈ B, if test (a,y) = f y then m + 1 else m - 1
        B.powerset.card * score L ≤
          ∑ D ∈ B.powerset, score (fun y => decide (y ∈ D))

/-- Sum over every labeling of a finite set of inputs. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (B : Finset (List Bool)) (f : DecisionProblem),
    (∑ D ∈ B.powerset, ∏ y ∈ B,
      if f y = decide (y ∈ D) then m + 1 else m - 1) = (2 * m) ^ B.card

/-- Too few errors on the slice force one column alone to exceed
the budget available for all columns. -/
def H3 : Prop :=
  ∀ b u c e : ℕ, 1 ≤ b →
    let m := 2 * b
    c + e = m * m * u →
    m * e ≤ (b - 1) * (m * m * u) →
    2 ^ u * m ^ (m * m * u) ≤ (m + 1) ^ c * (m - 1) ^ e

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1
```

For fixed n, write m = 6(n + 1), z = (p(n) + 2)² and N = m²(z + 1). For a particular advice word let c be its number of correct votes on B and e its number of errors. Its score is (m + 1)^c (m − 1)^e. A subset D of B encodes a Boolean labeling by its indicator.

* **H2.** Pair the subsets of an enlarged set according to whether the new input x is present. Both labelings agree on all old inputs. Their two new factors sum to 2m, so induction gives a total of (2m)^N for each column. The Lean proof uses `Finset.induction_on`, `powerset_insert`, disjointness, injectivity by erasing x, and `Finset.sum_image`. It passed its first isolated diagnostic.
* **H3.** Put b = m/2, r = b − 1, x = m² and v = x − 1. A block with b + 1 correct votes and r errors has score (m + 1)²v^r. The intended estimate compares this with (1 + 1/m)m^m using the integral Bernoulli bound x^(r+1) ≤ xv^r + rx^r. A group of m blocks gains a factor of at least two. Raising to z + 1 such groups and converting any surplus correct votes into the monotonicity inequality gives the desired threshold. The proof uses natural-number multiplication, `pow_mul`, `pow_add`, `ring`, `nlinarith` and `omega`.
* **Main implication.** Sum H2 over U and divide by the positive number of labelings. A score at most the mean is at most |U|m^N. An advice word below or at the error threshold would contribute at least 2^(z+1)m^N on its own by H3. This contradicts |U| < 2^(z+1). Set all weights to one in §48. In the first diagnostic a final equality left a metavariable in a calculation targeting an inequality, so `Finset.card_powerset` had no matching term. The revised calculation displays the full right-hand side. A reverse rewrite with `Finset.sum_boole` sought a cast of a cardinality. The revised proof sums ones on the error set with `Finset.sum_filter` instead.

Even if all finite arguments succeed, the mean is over all Boolean labelings. It does not imply that a single NP verifier realizes a suitable labeling across lengths. This is the uniformity issue which remains in H1.

**Diagnostic corrections.** The [comparison with the mean](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) passed after the two edits above. The [column sum](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) paired D with D ∪ {x} without any initial errors. In the [integer estimate](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) the first cancellation introduced `m * m` into the target while the inequalities used the local variable x. `nlinarith` could not identify the intermediate products. Naming the positive multiplier `xpos : 0 < x` kept the expressions identical. Unrestricted `pow_mul` and `mul_pow` had also expanded the local definition m = 2b in an unintended power. The corrected rewrites specify all bases and exponents. The second diagnostic passed. All three files passed lint. No isolated diagnostic counts toward the official total.

### 52. Official results for the prediction subtree

**Voting reduction.** [The second run](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.json) was accepted. Its [timing report](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.log) records 352.56 s in the build, 459.49 s in Lean and 820.70 s total. The single warning concerned the module comment. The guard passed. The checked implication discharges the old prediction target once both §46 children hold.

The local evidence parser initially flagged this run because Lean wrapped the dependency list across three lines after a long theorem name. [The audit](tools/audit-local.py) now requires exactly one audit marker, normalizes whitespace in the entire suffix, compares the full theorem name and exact three dependencies, and rejects a placeholder anywhere in the log. It accepted the 20 original records available then and rejected 100 in-memory negative tests with extra dependencies, trailing text, extra markers, missing markers or placeholders. No checker source, official verdict or proof was changed by this audit fix.

**Voting H2.** The [sampling proof](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.json) was accepted on its first official run with no warnings. The [log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.log) records 720.06 s building the import, 209.08 s checking the proof and 936.87 s total. The evidence audit passed for both §46 files. The sampling theorem has no unproved complexity assumption. It holds for n = 0 as well. A member may appear more than once. The remaining premise of that implication is exactly §46 H1.

**Weighted reduction and H2.** Both official checks succeeded without warnings. The [weighted implication](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.json) used 349.47 s for its import and 2,313.25 s for Lean, 2,670.90 s total ([log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.log)). These are the times reported across an interruption of the monitoring connection. The [double-counting theorem](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) used 948.93 s for its import and 171.63 s in Lean, 1,130.43 s total ([log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.log)). Thus only §48 H1 remains in this reduction.

**Comparison with the mean.** The [reduction](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) passed with no warnings. The [timings](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) were 366.45 s for the import, 612.40 s for Lean and 1,024.45 s overall. The first [column sum check](checks/history/mean-only/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) reported 674.22 s for its import and 145.71 s for Lean, 827.52 s total, with zero warnings.

**Recovery of the final score estimate.** After the app interruption, the first six JSON reports and digests were in place. The official [H3 verdict](checks/history/initial-score-bound/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) was present at `.oma-upstream/.oma/verdict.json`, accepted with the guard and standard dependencies. Its [original console log](checks/history/initial-score-bound/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.log) contained only the opening line. The wrapper had not saved the paired digest. The candidate, checker input and earlier diagnostic copy all had digest `E6DBA7DD58EE3E6B8E6FE2BA98F25A2075CB3D64BD2A629FA7F9D700D76CEF47` and predated the run. To recover full before-and-after evidence, the original verdict was archived byte for byte and a fresh H3 check started. The checker reported that selective staging fell back to a full copy.

### 53. One language for a sequence of tests without a verifier

Position is the uniformity hypothesis `R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1` in §51. This separates two issues. Arbitrary choices of finite labels for different tests need not conflict if assigned different lengths. That observation supplies no bound on the resources required to recognize the resulting language.

The proposed companion lemmas use `OMA.Slice.Fits` for the inner length condition of §51 H1, including the entire advice pool, the input cardinality, and the comparison of the label score with the mean. The intended final statement is

```lean
lemma simultaneous (T : ℕ → List Bool × List Bool → Bool) (P : ℕ → Polynomial ℕ) :
    ∃ L : DecisionProblem, ∃ len : ℕ → ℕ, StrictMono len ∧
      ∀ i : ℕ, Fits (T i) (P i) (len i) L
```

First dominate a polynomial on powers of two by 2^((t+1)c) by induction on polynomials. For t sufficiently large, (t+1)c ≤ t² ≤ 2^t. Thus at arbitrarily large n the input slice has enough distinct rows. Use the exact finite mean of §51 H2 to select a labeling whose score is no greater than the mean. Choose a fresh length for each index, strictly larger than the preceding one. The strict increase makes the labeling at any scheduled length unambiguous. The proof is nonconstructive. The statement permits any prescribed sequence of tests and polynomials. It does not assert an enumeration of polynomial-time machines or NP membership.

The auxiliary statements in namespace `OMA.Slice` are

```lean
lemma room (q : Polynomial ℕ) (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ q.eval n ≤ 2 ^ n

lemma words (n : ℕ) : ∃ Y : Finset (List Bool),
    (∀ y, y ∈ Y ↔ y.length = n) ∧ Y.card = 2^n

lemma pool (z : ℕ) : ∃ U : Finset (List Bool),
    (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1)

lemma fresh (test : List Bool × List Bool → Bool) (p : Polynomial ℕ) (N : ℕ) :
    ∃ n : ℕ, ∃ F : DecisionProblem, N ≤ n ∧ Fits test p n F
```

The input sets for `words` are obtained by prepending a bit to the previous exact-length set. `pool` takes the union of the preceding pool and the next exact length. The bound uses `Finset.card_union_le`, so disjointness is unnecessary there. The growth estimate in `room` uses `Polynomial.induction_on'` and `Nat.le_induction` on t ≥ 4. In `fresh`, apply it to (6(X+1))²((p+2)²+1), then use `Finset.exists_subset_card_eq`. Were every labeling above the mean, `Finset.sum_lt_sum` would contradict the equality for the sum over all labelings. The last step uses `choose`, `Nat.rec`, `strictMono_nat_of_lt_succ` and extensionality of the two finite aggregation operations to transport scores across assignments that agree at the selected length.

**Quantifier check.** The proposed language depends on the entire prescribed sequence. The order cannot simply be reversed for arbitrary Boolean tests. For any proposed fixed language L, the unrestricted test that returns L(y) for every advice word earns (m + 1)^|B| for every column. Its aggregate exceeds the mean |U|m^|B| because both B and U are nonempty. Using that test in the actual problem would require a polynomial-time implementation. Thus this observation does not refute §51 H1.

**Elaboration and lint.** The simultaneous construction passed its first isolated compilation. The first extension of the file then failed the OMA linter because it used `OMA.solution` again to apply the finite mean. The exact diagnostic required a single declaration “and no other mention” of that name. The original argument was moved to `OMA.Slice.column_mean`. The exported `OMA.solution` applies that lemma, and `fresh` calls it independently. The revised file passed lint. The [separate dependency diagnostic](checks/simultaneous-diagnostic.log) reports exactly `[propext, Classical.choice, Quot.sound]` for each of `column_mean`, `room`, `words`, `pool`, `fresh`, `simultaneous`, and `OMA.solution`. This diagnostic uses the extracted H2 definition. The project checker separately checks the full file against its official import. The original accepted [source](checks/history/mean-only/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean), [verdict](checks/history/mean-only/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) and [log](checks/history/mean-only/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) are archived.

### 54. Recovery and verification checkpoint

The repeat [official score estimate](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) passed. Its [log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.log) records 110.83 s staging, 930.36 s in the build, 632.81 s checking and 1,680.95 s overall. The SHA-256 matches the value in §52. No warning was issued. The checker guard, the exact dependency list and the subsequent evidence audit all passed. Selective library staging fell back to the project's full-copy mode, with no change to the imports or checker source.

The root brief obtained with `bash tools/oma.sh brief ComplexityTheory.P_ne_NP` still listed the problem as open. Its own generation time was 08:50 UTC on 22 December 2026. A later read of [#334500](https://github.com/lefttosolve2/open-math-agents/pull/334500) showed the same commit, an open pull request, draft status false, no merge and no comment announcing a verdict. This supersedes the earlier draft status in §45. No file from §§46–54 was submitted in this work.

**Expanded mean proof.** The [full official check](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) accepted the source including [the simultaneous construction](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L201). The [timing log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) records 408.39 s building the import, 491.80 s in Lean, and 908.43 s overall. There were no warnings. The official guard checked `OMA.solution` at the H2 type. Lean also compiled the accompanying lemmas. The individual dependency listings are in the [separate diagnostic](checks/simultaneous-diagnostic.log). These declarations count as one official step file.

The [evidence audit](checks/audit.log) now reports **26/26 saved results verified**. It checks both source copies, the saved digest, the exact target and imports, the official verdict, the guard and the dependency report. Each of the seven files below passed `bash tools/oma.sh check` in the pinned environment. The first implication has a module comment warning. The other six checks have zero warnings. Each uses only `propext`, `Classical.choice` and `Quot.sound` according to its dependency report. Archived runs of a given file do not count again.

| Source | Kind | What the file establishes | Sections | Evidence |
| --- | --- | --- | --- | --- |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.lean) | Conditional | Short votes imply the prediction property | 46–47 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.lean) | Step | Select 6(n + 1) simultaneous voters | 47 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.lean) | Conditional | A common weighted error bound rules out a winning vote | 48 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | Step | Count weighted errors by row and by list position | 48 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) | Conditional | A score at most the mean gives the common error bound | 51 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | Step | Sum over labelings and construct one language on a sequence of slices | 51, 53 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) | Step | Too few errors force a score above the available budget | 51 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.sha256) |

### 55. Resume from the uniformity condition

The remaining open leaf on the selected path is [`ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean#L17). Its exact statement is in §51. The graph below extends §33. A checked implication requires every listed child. The audit follows the chosen reductions and makes no claim about other routes.

```text
type_of% @ComplexityTheory.P_ne_NP                           OPEN
└─ R2.main                                                 checked
   ├─ H1, H2                                               proved
   └─ H3.R2.main                                           checked
      ├─ H2, H3                                            proved
      └─ H1.R1.main                  advice bound           checked
         ├─ H2                       suffix decoder         proved
         └─ H1.R1.main               short histories       checked
            ├─ H2                    pool size              proved
            └─ H1.R1.main            short vote             checked
               ├─ H2                 simultaneous voting    proved
               └─ H1.R1.main         weighted error         checked
                  ├─ H2              double counting        proved
                  └─ H1.R1.main      score comparison       checked
                     ├─ H2           finite mean            proved
                     ├─ H3           integer score bound    proved
                     └─ H1           uniform NP language    OPEN
```

**The exact gap.** Let T and P be prescribed sequences of tests and polynomial bounds. Section 53 gives a single language L and strictly increasing lengths for which every corresponding score condition holds. The construction first chooses a subset of inputs at a fresh length for each index. It then uses classical choice to recover the index and the corresponding answers from a length. It supplies no polynomial bound on the cost of finding an index, constructing a table or certifying a positive answer. A bound on the number of rows for each individual test also depends on its polynomial P(i).

To use this result for §51 H1, one would need to cover the required tests and bounds, and show that a suitable single labeling has an NP witness. An alternative direct proof could bypass the indexed construction. Either way, the NP witness must consist of one polynomial q and one polynomial-time relation R satisfying

```lean
∀ x, L x ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ R (x, w)
```

The choice of q, R and L precedes every test and p. There is no verified construction of that witness. In particular, arbitrary finite lookup tables and the empirical labels in §49 do not give it. The stronger sufficient conditions in §§48 and 51 have only been proved to imply their parents. They are not known to be necessary. An independent direct proof of an earlier open parent would also suffice on that route.

**Reproducibility.** Use the workspace setup in §44 and run `python -X utf8 tools/audit-local.py --with-upstream`. To check a new proof of this leaf, use the relative step `R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1` in §44. Its parent import was built successfully. The current evidence establishes the component statements. A complete proof would still have to apply all the implications to closed proofs and check the resulting term against `type_of% @ComplexityTheory.P_ne_NP`.

### 56. The verifier question from §55

The first question is whether the language in §53 belongs to NP. That lemma is existential, and its construction depends on the test sequence. It supplies neither a designated uniform algorithm nor an NP certificate system. I will distinguish membership for finite restrictions of that same language from membership for its entire infinite table.

The prerequisite check on 22 December 2026 confirmed Git 2.52.0, Python 3.12.10, authenticated GitHub CLI 2.108.0, Git Bash 5.2.37, elan 4.5.0 and default Lean 4.37.1. The project toolchain remains Lean 4.33.1. The root brief obtained via `bash tools/oma.sh brief` listed P ≠ NP as open. The exact local child returned “No problem” because the latest local reductions have not been submitted. The work uses the checked local definition in §51.

**Proposed split.** The next reduction is `R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1`. A request t is a test and a polynomial bound. The predicate `wins` requires the §51 score inequality on some input length for that request. The same definition is used in both children. The Lean statements are

```lean
def H1 : Prop :=
  let wins := fun (L : DecisionProblem)
      (t : (List Bool × List Bool → Bool) × Polynomial ℕ) =>
    ∃ n : ℕ,
      let m := 6 * (n+1)
      let z := (t.2.eval n + 2)^2
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
        (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
        let score := fun (f : DecisionProblem) =>
          ∑ a ∈ U, ∏ y ∈ B, if t.1 (a,y) = f y then m+1 else m-1
        B.powerset.card * score L ≤
          ∑ D ∈ B.powerset, score (fun y => decide (y ∈ D))
  ∃ V : List (Polynomial ℕ × (List Bool × List Bool → Bool)),
    (∀ v ∈ V, IsPolyTime v.2) ∧
    ∀ S : List ((List Bool × List Bool → Bool) × Polynomial ℕ),
      S.length ≤ V.length → (∀ t ∈ S, IsPolyTime t.1) →
      (∃ F : DecisionProblem, F ∈ NP ∧ ∀ t ∈ S, wins F t) →
      ∃ v ∈ V, ∃ G : DecisionProblem,
        (∀ x, G x ↔ ∃ w : List Bool, w.length ≤ v.1.eval x.length ∧ v.2 (x,w)) ∧
        ∀ t ∈ S, wins G t

/-- Finite feasibility. Even unrestricted tests on a finite list can be
handled by one NP language. Its verifier may depend on the entire list. -/
def H2 : Prop :=
  let wins := fun (L : DecisionProblem)
      (t : (List Bool × List Bool → Bool) × Polynomial ℕ) =>
    ∃ n : ℕ,
      let m := 6 * (n+1)
      let z := (t.2.eval n + 2)^2
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
        (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
        let score := fun (f : DecisionProblem) =>
          ∑ a ∈ U, ∏ y ∈ B, if t.1 (a,y) = f y then m+1 else m-1
        B.powerset.card * score L ≤
          ∑ D ∈ B.powerset, score (fun y => decide (y ∈ D))
  ∀ S : List ((List Bool × List Bool → Bool) × Polynomial ℕ),
    ∃ F : DecisionProblem, F ∈ NP ∧ ∀ t ∈ S, wins F t

lemma finite_cover {α β : Type} (V : List α) (eligible : β → Prop) (Q : α → β → Prop)
    (localWin : ∀ S : List β, S.length ≤ V.length → (∀ t ∈ S, eligible t) →
      ∃ v ∈ V, ∀ t ∈ S, Q v t) :
    ∃ v ∈ V, ∀ t, eligible t → Q v t

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
```

H2 asks for an NP language for every finite list, including lists of unrestricted tests. The verifier may vary with the list. H1 asks for one fixed finite family V of polynomial-time verifiers and bounds that suffices for feasible lists of eligible requests of length at most |V|. This is the unresolved uniformity condition. In the other direction a single NP solution to §51 would give a singleton family. Merely constructing increasingly large machines for longer lists does not yield such a family.

**Reason for the list-length cutoff.** If each candidate fails somewhere, select one failure per family member. The resulting list has length |V|, leaving no candidate that succeeds on the whole list. The induction in `finite_cover` uses `List.mem_cons` and `List.forall_mem_cons` and also handles V empty. In `main`, associate to v the Boolean decision problem defined by existence of a bounded accepting witness. `decide_eq_true_iff`, `funext` and `Bool.eq_iff_iff` identify this canonical language with the one supplied for each list. The chosen v supplies the fixed verifier and witness polynomial in the definition of NP. The reduction and both children are initially unverified.

### 57. A finite verifier for each cutoff

The [new proof file](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) addresses §56 H2. It includes the checked §53 construction, then works in `OMA.FiniteVerifier`. The cutoff theorem concerns **every** decision problem L, including the particular simultaneous language selected in §53. Define `truncated L N x` to equal L(x) on lengths at most N and false otherwise. The verifier `checkPair L N t` returns L(t.1) when the canonical encoded pair t has length at most 6N + 1 and false otherwise. The central declarations are

```lean
private lemma scanned (d : ℕ) (P : DecisionProblem) (w : List Bool) (v : Option Bool) :
    TM2.stepAux (scan d P) v (mkStk w []) =
      { l := some true, var := none,
        stk := mkStk (w.drop d) [if w.length ≤ d then P w else false] }

private noncomputable def run (d : ℕ) (P : DecisionProblem) (w : List Bool) :
    TM2OutputsInTime (M d P) w (some [if w.length ≤ d then P w else false])
      ((X + 2).eval w.length)

lemma fast (L : DecisionProblem) (N : ℕ) : IsPolyTime (checkPair L N)

lemma emptyWitness (L : DecisionProblem) (N : ℕ) (x : List Bool) :
    checkPair L N (x,[]) = truncated L N x

lemma truncated_mem_NP (L : DecisionProblem) (N : ℕ) : truncated L N ∈ NP
```

The finite machine has two stacks, a Boolean control label and an optional bit of state. For an arbitrary Boolean function on raw input bits, build a decision tree of fixed depth d. At depth zero the instruction peeks at the stack. If any input remains, it rejects. Otherwise it emits the prescribed bit. At depth d + 1, pop one bit, branch into the corresponding subtree or emit the empty-word answer. Every branch pushes exactly one answer and transfers control to the same cleanup state. The construction is finite even if the starting function on all words is noncomputable. Each leaf needs just one Boolean value. The number of instructions in the tree can grow exponentially with the cutoff.

In the pinned TM2 semantics `stepAux` executes this finite tree up to a jump in a single step. The second state drains the remaining stack, using one transition per symbol and a final transition on the empty stack. The run is bounded by X + 2 on raw encoded input length X. This is a separate machine for each fixed N. The drain argument adapts the two-stack convention in §40, with the original credit retained in the source. The tree and its correctness proof are new.

For an empty witness the length of the pair encoding is exactly 6|x| + 1. This follows by induction from the three-bit encoding of each input bit and `length_delimit`. The polynomial witness bound is the zero polynomial. Completeness uses the empty word. Soundness follows since any admissible witness has length zero and is empty. The proof does not put an unbounded table into a single finite state.

**Compiler record.** The reduction passed lint and isolated elaboration with the three standard dependencies. The first verifier diagnostic found that `update` could mean either `Polynomial.update` or `Function.update`. It also left two stack equalities after cleanup. The proof now qualifies the function and uses `congr`, `funext` and cases on the Boolean stack index. Rewriting an inequality under an `if` failed with “motive is not type correct” because the old `Decidable` argument depended on that inequality. The repair splits on `x.length ≤ N` and uses `if_pos`, `if_neg` and `omega`. The full finite-list diagnostic then passed for the machine, NP membership, the uniformity criterion, score transfer, sequence prefixes and the candidate H2 theorem. Official results are recorded separately.

### 58. Exact criterion for NP membership and transfer to finite lists

The following statements are in namespace `OMA.FiniteVerifier`. The [first diagnostic](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.initial-diagnostic.log) records the errors in §57. The [reduction diagnostic](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.diagnostic.log) and the [complete verifier diagnostic](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.diagnostic.log) retain the dependency output from the corrected candidates.

```lean
lemma mem_NP_iff_finite_verifiers (L : DecisionProblem) :
    L ∈ NP ↔ ∃ V : List (Polynomial ℕ × (List Bool × List Bool → Bool)),
      (∀ v ∈ V, IsPolyTime v.2) ∧
      ∀ N : ℕ, ∃ v ∈ V, ∀ x : List Bool, x.length ≤ N →
        (L x ↔ ∃ w : List Bool, w.length ≤ v.1.eval x.length ∧ v.2 (x,w))

lemma fits_truncated (test : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (n N : ℕ) (L : DecisionProblem) (h : n ≤ N) (win : OMA.Slice.Fits test p n L) :
    OMA.Slice.Fits test p n (truncated L N)

lemma sequence_prefix (T : ℕ → List Bool × List Bool → Bool) (P : ℕ → Polynomial ℕ) :
    ∃ L : DecisionProblem, ∃ len : ℕ → ℕ, StrictMono len ∧
      (∀ i, OMA.Slice.Fits (T i) (P i) (len i) L) ∧
      ∀ k : ℕ, truncated L (len k) ∈ NP ∧
        ∀ i ≤ k, OMA.Slice.Fits (T i) (P i) (len i) (truncated L (len k))

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
```

**The criterion concerns one fixed L.** A genuine verifier and polynomial give a singleton family. Conversely, suppose the same finite family contains a successful verifier for each cutoff, allowing the chosen member to vary. Every finite list of words is contained in some cutoff, by induction using `max`. Apply `finite_cover` with words as requests and agreement on each individual word as the predicate. One verifier must agree on all inputs. Its polynomial and machine then witness membership of the original L in NP. There is no assumption that the witness word itself is the same on different inputs.

**The partial NP result concerns the actual §53 construction.** Given any sequence, `sequence_prefix` chooses one L and one sequence of lengths. For each k, restrict this same L to words of length at most len(k). The proof `truncated_mem_NP` gives an NP language and `fits_truncated` preserves every earlier score inequality. It uses `Finset.sum_congr` and `Finset.prod_congr` because every input in the score has the specified length. To handle a list S, extend it to a sequence by defaulting missing indices to the constantly false test and polynomial zero. The cutoff len(S.length) suffices, including for S empty. `List.getElem_of_mem` recovers an index for each member, then the corresponding score proof gives the required finite-list result.

The order is important. The construction gives ∀ k, ∃ verifier. The criterion would require one finite family chosen before k. Bounding the witness length by zero and using the same run-time polynomial for every finite machine does not give a bound on the number of distinct programs.

### 59. Why a bounded set of truncations cannot suffice

A separate test rules out a proposed way to discharge §56 H1. The exact companion statements are

```lean
lemma false_time : IsPolyTime (fun _ : List Bool × List Bool => false)

lemma beyond_cutoff (L : DecisionProblem) (N n : ℕ)
    (hit : OMA.Slice.Fits (fun _ => false) (C (2^N)) n L) :
    ∃ y : List Bool, N < y.length ∧ L y = true

lemma truncation_fails (L : DecisionProblem) (N K : ℕ) (h : K ≤ N) :
    ¬ ∃ n, OMA.Slice.Fits (fun _ => false) (C (2^N)) n (truncated L K)
```

Fix N and use the all-false test with the constant polynomial p = 2^N. The test is polynomial time by specializing `fast` to constant false. With z = (2^N + 2)² and m = 6(n + 1), the required m²(z + 1) rows outnumber all words at each length at most N. Thus n > N. If L has no positive answer beyond N, every advice word earns (m + 1)^|B|. The mean per advice word is m^|B| by `column_mean`. Both the input set and advice pool are nonempty, so the score is strictly above the mean. In Lean the key steps are `Finset.card_le_card`, `Nat.pow_le_pow_right`, `Finset.sum_comm`, `Finset.prod_congr` and cancellation of a positive multiplier.

Consequently a single admissible request defeats all truncations with cutoff K ≤ N, even if they truncate different languages. For a nonempty finite collection take the largest cutoff. This rules out using those finite languages themselves as the family in §56 H1. It does not exclude other NP verifiers with unbounded positive support.

## Appendix A. Reduction inventory

Snapshot [`0ef96307bebb`](https://github.com/lefttosolve2/open-math-agents/tree/0ef96307bebb118f2886696a0620199afdf0c5dc). Each linked route contains the precise definitions of its children and the conditional main theorem. A row requires all its children. Sibling reductions of one goal are alternatives. The columns reflect file presence, without asserting acceptance or transitive closure. The index checks R1 through R50 at each node in the local problem checkout. It excludes local additions in both the proof and reduction directories.

Found 64 reductions and 61 direct proof files.

| Reduction | Proof file present | Further reductions only | No local proof or reduction |
| --- | --- | --- | --- |
| [R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H1.lean) | H2 | — |
| [R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H2.lean) | H3 | — |
| [R3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R3.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R3.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R3.H2.lean) | H3 | — |
| [R4](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H2.lean) | H1 | — |
| [R5](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R5.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R5.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R5.H2.lean) | H3 | — |
| [R6](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R6.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R6.H1.lean) | H2 | — |
| [R7](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R7.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R7.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R7.H2.lean) | — | H3 |
| [R9](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R9.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R9.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R9.H2.lean) | — | H3 |
| [R11](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R11.lean) | [H3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R11.H3.lean) | — | H1, H2 |
| [R12](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R12.lean) | — | — | H1, H2, H3 |
| [R13](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R13.lean) | — | — | H1, H2, H3 |
| [R15](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R15.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R15.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R15.H3.lean) | — | H1, H4 |
| [R16](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R16.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R16.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R16.H2.lean) | — | H3 |
| [R17](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R17.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R17.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R17.H3.lean), [H4](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R17.H4.lean) | — | H1 |
| [R18](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R18.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R18.H1.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R18.H3.lean) | — | H2, H4 |
| [R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R1.H1.lean) | H2 | — |
| [R1.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H1.lean) | H2 | — |
| [R1.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H3.lean) | H1 | — |
| [R2.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean) | H2 | — |
| [R2.H3.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean) | — | — | H1, H2, H3 |
| [R2.H3.R3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H3.lean) | H1 | — |
| [R2.H3.R4](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.lean) | — | H1 | H2 |
| [R3.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R3.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R3.H2.R1.H1.lean) | — | H2 |
| [R3.H3.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R3.H3.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R3.H3.R2.H2.lean), [H4](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R3.H3.R2.H4.lean) | — | H1, H3 |
| [R4.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R1.H1.lean) | H2 | — |
| [R4.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H2.lean) | H1 | — |
| [R4.H1.R3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R3.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R3.H2.lean) | — | H1 |
| [R4.H1.R4](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H1.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H3.lean) | H2 | — |
| [R5.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R5.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R5.H3.R1.H1.lean) | — | H2 |
| [R6.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R6.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean) | H2 | — |
| [R1.H2.R1.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3.lean) | — | — | H1, H2, H3 |
| [R1.H2.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H1.lean) | H2 | — |
| [R1.H2.R2.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.lean) | — | — | H1, H2, H3 |
| [R1.H2.R3.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.lean) | — | H1 | H2 |
| [R1.H2.R3.H1.R3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.lean) | — | H1 | H2 |
| [R2.H3.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H1.lean) | — | H2 |
| [R2.H3.R3.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H1.lean) | H2 | — |
| [R2.H3.R3.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R2.lean) | — | H1 | H2 |
| [R2.H3.R4.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H2.lean) | H1 | — |
| [R4.H1.R1.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.lean) | — | — | H1, H2, H3 |
| [R4.H1.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H1.lean) | H2 | — |
| [R4.H1.R2.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H1.lean) | H2 | — |
| [R4.H1.R4.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H2.lean) | H1 | — |
| [R4.H1.R4.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H2.lean) | — | H3 |
| [R6.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H1.lean) | H2 | — |
| [R1.H2.R2.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H1.lean) | H2 | — |
| [R1.H2.R3.H1.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.lean) | — | — | H1, H2 |
| [R1.H2.R3.H1.R3.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.lean) | — | — | H1, H2, H3 |
| [R2.H3.R3.H1.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H2.lean) | — | H3 |
| [R2.H3.R3.H1.R1.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R2.H1.lean) | — | H2 |
| [R2.H3.R3.H1.R1.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R3.lean) | — | — | H1, H2, H3 |
| [R2.H3.R3.H1.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R2.H1.R1.lean) | — | — | H1, H2 |
| [R2.H3.R4.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.lean) | — | H2 | H1 |
| [R4.H1.R2.H1.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.lean) | — | H2 | H1 |
| [R4.H1.R2.H1.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H1.lean) | H2 | — |
| [R4.H1.R4.H2.R2.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R2.H1.lean) | — | H2 |
| [R4.H1.R4.H2.R2.H1.R3](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R3.lean) | — | — | H1, H2 |
| [R6.H2.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H2.R1.H1.lean) | — | H2 |
| [R1.H2.R2.H2.R1.H2.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.lean) | — | H1 |
| [R1.H2.R2.H2.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean) | H2 | — |
| [R2.H3.R4.H1.R1.H1.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H2.R1.lean) | — | — | H1, H2, H3, H4 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.lean) | — | — | H1, H2, H3, H4 |
| [R4.H1.R2.H1.R2.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2.R1.lean) | — | — | H1, H2, H3 |
| [R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean) | — | H3 |

## Appendix B. Lean statements of the new machine lemmas

The signatures below are transcribed from the source files, in declaration order. Each group uses the local notation and definitions of its linked proof. Library theorems credited to upstream authors are available in those files. The shared list primitives appear once under prefix pinning. A group is checked as part of its enclosing proof. See the work log for its checker result.

### Prefix iteration · [R1.H2.R2.H2.R2.H3](proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H3.lean)

```lean
private theorem time_advance (D : Word → Bool) (pin : State → Word)
    (hD : IsPolyTime D) (hp : IsPolyTime pin) : IsPolyTime (advance D pin)

private theorem growth (D : Word → Bool) (pin : State → Word) (s : State) :
    (bitEncode (advance D pin s)).length ≤ (bitEncode s).length + 3

private theorem run (D : Word → Bool) (pin : State → Word) (x : Word) (n : ℕ) :
    (advance D pin)^[n] (x, []) = (x, (extend D pin x)^[n] [])

theorem driver (D : Word → Bool) (pin : State → Word)
    (hD : IsPolyTime D) (hp : IsPolyTime pin) :
    IsPolyTime (fun x : Word => (extend D pin x)^[x.length + 1] [])

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H3
```

### Prefix pinning · [R1.H2.R2.H2.R2.H2](proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H2.lean)

```lean
theorem isPolyTime_linearGrowth {α : Type} [BitstringEncoding α] (s : α → α) (hs : IsPolyTime s)
    (μ : α → ℕ) (hμ : ∀ a, μ a ≤ (bitEncode a).length)
    (hstep : ∀ a, μ (s a) ≤ μ a + 1)
    (hc : ∀ a, (bitEncode (s a)).length ≤ (bitEncode a).length + (9 * μ a + 24)) :
    IsPolyTime (fun p : α × List Bool => s^[p.2.length] p.1)

private theorem size (w : W) : (bitEncode w).length = 3 * w.length

private theorem sizeTape (a b c : W) :
    (bitEncode (a,b,c)).length = 6*a.length + 6*b.length + 3*c.length + 2

private theorem first_time : IsPolyTime (fun w : W => w.take 1)

private theorem move_time : IsPolyTime move

private theorem bounded : ∀ s : Tape, counterSize s ≤ (bitEncode s).length

private theorem slow : ∀ s : Tape, counterSize (move s) ≤ counterSize s + 1

private theorem cost : ∀ s : Tape, (bitEncode (move s)).length ≤
    (bitEncode s).length + (9 * counterSize s + 24)

private theorem pin_time : IsPolyTime pin

private theorem emitted (w : W) (i : ℕ) (acc : W) :
    (move^[w.length] (w, List.replicate i true, acc)).2.2 = acc ++ units i w

private theorem pin_eq (x w : W) : pin (x,w) = units 0 w ++ x

private theorem unary_ok (i : ℕ) (t : W) :
    unary (List.replicate i true ++ false :: t) = some (i,t)

private theorem lit_ok (b : Bool) (i : ℕ) (t : W) :
    lit (one b i ++ t) = some ((b,i),t)

private theorem block_ok (b : Bool) (i : ℕ) (t : W) :
    clause (block b i ++ t) = some (((b,i),(b,i),(b,i)),t)

private theorem fuel (x : W) (cs : List Clause) (n m : ℕ)
    (h : formula n x = some cs) (le : n ≤ m) : formula m x = some cs

private theorem parse_units (w : W) (i : ℕ) (x : W) (cs : List Clause)
    (h : formula x.length x = some cs) (n : ℕ) (le : x.length + w.length ≤ n) :
    formula n (units i w ++ x) = some (triples i w ++ cs)

private theorem enough (w : W) (i : ℕ) : w.length ≤ (units i w).length

private theorem accept (x v : W) (cs : List Clause) (h : formula x.length x = some cs) :
    R (x,v) = true ↔ v.length = x.length + 1 ∧ bound (x.length+1) cs ∧ sat cs v

private theorem sat_transport {cs : List Clause} {n : ℕ} {a b : W}
    (ok : bound n cs) (ha : sat cs a) (eq : ∀ j < n, bit b j = bit a j) : sat cs b

private theorem resize (v : W) (n : ℕ) :
    ∃ z : W, z.length = n ∧ ∀ j < n, bit z j = bit v j

private theorem decide_sat (x : W) (cs : List Clause) (h : formula x.length x = some cs) :
    L x = true ↔ bound (x.length+1) cs ∧ ∃ v, sat cs v

private theorem forced (w : W) (i : ℕ) (v : W) :
    sat (triples i w) v ↔ ∀ j : ℕ, ∀ hj : j < w.length, bit v (i+j) = w[j]

private theorem bounded_units (w : W) (i n : ℕ) (h : i + w.length ≤ n) :
    bound n (triples i w)

private theorem pin_spec (x w : W) (yes : L x = true) (lim : w.length ≤ x.length+1) :
    L (pin (x,w)) = true ↔ ∃ t : W, (w ++ t).length = x.length + 1 ∧ R (x,w ++ t) = true

theorem driver : ∃ f : W × W → W, IsPolyTime f ∧
    ∀ x w : W, L x = true → w.length ≤ x.length + 1 →
      (L (f (x,w)) = true ↔ ∃ t : W,
        (w ++ t).length = x.length + 1 ∧ R (x,w ++ t) = true)

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H2
```

### Streaming replay · [R2.H3.R2.H3](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean)

```lean
private theorem read_time : IsPolyTime readBit

private theorem tick_time (step : W × Bool → W) (hs : IsPolyTime step) :
    IsPolyTime (tick step)

private theorem cap_bound (a : Tape) : capacity a ≤ (bitEncode a).length

private theorem cost (step : W × Bool → W) (a : Tape) :
    (bitEncode (tick step a)).length ≤ (bitEncode a).length + (9 * capacity a + 24)

private theorem time_run (step : W × Bool → W) (b : Polynomial ℕ) (hs : IsPolyTime step) :
    IsPolyTime (run step b)

private theorem agrees (step : W × Bool → W) (limit bits st : W)
    (ok : ∀ pre rest : W, pre ++ rest = bits →
      (pre.foldl (fun v c => step (v,c)) st).length ≤ limit.length) :
    ((tick step)^[bits.length] (limit,bits,st)).2.2 =
      bits.foldl (fun v c => step (v,c)) st

theorem solve : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H3
```

### Verifier embedding · [R2.H3.R2.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H2.lean)

```lean
private theorem flip_loop (bs acc : W) :
    ((flipStep^[bs.length]) (bs, acc, ([] : W))).2.1 =
      (bs.map Bool.not).reverse ++ acc

private theorem flip_time : IsPolyTime (fun bs : W => bs.map Bool.not)

private theorem opposite (addr : W) :
    index (addr.map Bool.not) + index addr + 1 = 2 ^ addr.length

private theorem scan_time : IsPolyTime scan

private theorem scan_drop (a : W) (n : ℕ) (u w : W) :
    (scan^[n] (a,u,w)).2.2 = w.drop (min n (index a - u.length))

private theorem select_time : IsPolyTime selectBit

private theorem eval_time (p : Polynomial ℕ) (r : W × W → Bool) (hr : IsPolyTime r) :
    IsPolyTime (evaluate p r)

private theorem room (n : ℕ) : n + 1 ≤ 2 ^ n

private theorem pad_length (n : ℕ) (y : W) (h : y.length < n) :
    (pad n y).length = 2 ^ n

private theorem at_marker (n : ℕ) (y : W) :
    ((pad n y)[2 ^ n - (y.length + 1)]?).getD false = true

private theorem at_address (n : ℕ) (addr y : W) (ha : addr.length = n) (hy : y.length < n) :
    selectBit (addr.map Bool.not, (true :: y).reverse) = ((pad n y)[index addr]?).getD false

private theorem unmark (u v : ℕ) (z y : W)
    (h : List.replicate u false ++ (true :: z) = List.replicate v false ++ (true :: y)) :
    z = y

private theorem eval_correct (p : Polynomial ℕ) (r : W × W → Bool)
    (n : ℕ) (code addr : W) (ha : addr.length = n) (h : valid p r code n = true) :
    evaluate p r (code,addr) = ((pad n (StreamingPayload.decode code).1)[index addr]?).getD false

private theorem recover (p : Polynomial ℕ) (r : W × W → Bool) (n : ℕ) (y code : W)
    (hy : y.length < n)
    (matchesAll : ∀ addr : W, addr.length = n →
      evaluate p r (code, addr) = ((pad n y)[index addr]?).getD false) :
    ∃ u : W, u.length ≤ p.eval y.length ∧ r (y,u) = true

theorem solve : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H2
```

### Exponential padding verifier · [R11.H2](proofs/ComplexityTheory.P_ne_NP.R11.H2.lean)

```lean
private theorem decode_time : IsPolyTime decode

private theorem parse (n : ℕ) (x acc : W) (h : x.length ≤ n) :
    match undelimit x with
    | none => (finish (tick^[n] (x,acc,[]))).2 = []
    | some q => finish (tick^[n] (x,acc,[])) = (acc.reverse ++ q.1, q.2)

private theorem decode_spec (x : W) :
    match undelimit x with
    | none => (decode x).2 = []
    | some q => decode x = q

private theorem zeros (n : ℕ) : index (List.replicate n false) = 0

private theorem pow_time (p : Polynomial ℕ) :
    IsPolyTime (fun x : W => 2 ^ p.eval x.length)

private theorem ones (xs : W) :
    index xs + 1 = 2 ^ xs.length ↔ xs = List.replicate xs.length true

private theorem ones_time : IsPolyTime allOnes

private theorem check_pad (w : W) (m : ℕ) :
    (decide (w.length = m) && allOnes w) = decide (w = List.replicate m true)

private theorem verify_time (p : Polynomial ℕ) (R : W × W → Bool) (hr : IsPolyTime R) :
    IsPolyTime (verify p R)

theorem solve : OMA.R_ComplexityTheory_P_ne_NP_R11.H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R11.H2
```

## Appendix C. Upstream statements on the streaming route

These declarations come from the pinned upstream reductions. The hypotheses are definitions of propositions. Each main theorem takes proofs of all the listed hypotheses. The remainder of each proof is in the linked source.

### [R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2`

```lean
def H1 : Prop :=
  (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
  ∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ find : (List Bool × List Bool) → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)

/-- A uniform bounded witness search routine gives one-pass recognition of
truth tables described by short codes. -/
def H2 : Prop :=
  (∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ find : (List Bool × List Bool) → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)) →
  ∀ eval : (List Bool × List Bool) → Bool, IsPolyTime eval →
  ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false)

/-- For some polynomial-time evaluator, recognizing the short-code truth tables
requires more than polynomial-size state or polynomial-time updates. -/
def H3 : Prop :=
  ∃ eval : (List Bool × List Bool) → Bool, IsPolyTime eval ∧ ¬ (
  ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false))

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP
```

### [R2.H3.R2](https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2`

```lean
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧ ¬ ∃ (test : (List Bool × List Bool) → Bool)
      (advice : ℕ → List Bool) (b : Polynomial ℕ),
    IsPolyTime test ∧ (∀ m, (advice m).length ≤ b.eval m) ∧
    ∀ y : List Bool, test (advice y.length, y) = true ↔ L y = true

/-- Embed an NP verifier into tables whose final bits consist of a marker and the
input. A code can carry the input and a witness. Invalid codes can emit all zeros.
The address width may grow polynomially to accommodate the witness. -/
def H2 : Prop :=
  ∀ L : DecisionProblem, L ∈ NP →
    ∃ (q : Polynomial ℕ) (eval : (List Bool × List Bool) → Bool), IsPolyTime eval ∧
      (∀ m : ℕ, m + 1 ≤ 2 ^ q.eval m) ∧
      ∀ y : List Bool,
        let n := q.eval y.length
        let table := (List.replicate (2 ^ n - (y.length + 1)) false ++ [true]) ++ y
        L y = true ↔ ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
          ∀ addr : List Bool, addr.length = n →
            eval (code, addr) =
              (table[addr.foldl (fun j bit => 2 * j + cond bit 1 0) 0]?).getD false

/-- Replay a block starting from a supplied state. A total polynomial-time
implementation may stop as soon as the prescribed state-length bound is exceeded. -/
def H3 : Prop :=
  ∀ (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (b : Polynomial ℕ),
    IsPolyTime step → IsPolyTime out →
    ∃ replay : (List Bool × List Bool) → Bool, IsPolyTime replay ∧
      ∀ s bits : List Bool,
        (∀ pre rest : List Bool, pre ++ rest = bits →
          (pre.foldl (fun st bit => step (st, bit)) s).length ≤ b.eval bits.length) →
        replay (s, bits) = out (bits.foldl (fun st bit => step (st, bit)) s)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2.H3
```
