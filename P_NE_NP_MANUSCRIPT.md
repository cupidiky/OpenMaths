# P ≠ NP in Lean 4

**The root theorem is open.** See §98 for the open premise and §105 for the resumed publication audit. The [migration audit](checks/41d1bcab/audit.log) verifies the original 16 files. The [extended audit](checks/41d1bcab/audit-paired.log) verifies 23 files including the stopping-prefix, partial-cover and matched-pair arguments. The selected counting route begins at [R2.H3.R2.H1.R4](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.lean) on [41d1bcab](https://github.com/lefttosolve2/open-math-agents/tree/41d1bcab644d6c4e55896fe5f5b63046b409dfcb). Its open premise is [`R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean#L17). Find one NP language which meets the score bound for every polynomial-time request that lacks a qualifying matching. The language must be fixed before the request.

**Evidence.** The [source map](research/41d1bcab/counting-map.json) identifies the 16 migrated files. Section 83 links all 16 current verdicts. The [earlier 28-file audit](checks/audit.log), the five §9 results, and §§43–78 concern historical sources. Changing a namespace requires a new check. Earlier R1 references to counting refer to the archived branch. The live R1 is @Zauberio's Karp–Lipton argument. Local R2 and R3 remain independent.

**Submission history.** [Batch #334500](https://github.com/lefttosolve2/open-math-agents/pull/334500) was open at this review. See §79 for four collisions and two invalid parent relationships. No submission was made during reconciliation.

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
Set-Location (Join-Path $HOME 'Documents\OpenMaths')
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

[Local reduction R2.H3.R2.H1.R1](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.lean) separates a bound on the **number** of correct advice strings from the machine construction. This is a local decomposition under the existing parent. The `oma.sh reduce` skeleton generator requires a site lease. No lease is held. The file was written directly in the standard reduction format without reserving or publishing a remote step. The upstream inventory in Appendix A excludes this local extension.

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

[H2](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H2.lean) uses the [credited frame library](tools/build_advice.py). Pack a as `bitEncode a ++ false :: s`. The total parser on this string yields exactly `(a,s)`. Project the first component, pair it with the unchanged input and run the test. Composition proves polynomial time. The code length follows by induction on the advice, injectivity by applying `congrArg splitField` and projecting, and agreement by simplification. No complexity assumption on the function selecting the advice is used.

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

The new [local reduction](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.lean) is R2.H3.R2.H1.R1.H1.R1. Its parent is the counting condition H1 in §19. Its children and theorem are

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

The [H2 proof](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H2.lean) starts with the singleton empty word. Form all pairs of a previously counted word and one bit. The map that prepends the bit is injective by `List.cons.inj`. Its image contains every nonempty word up to the next bound and excludes the empty word. Insert the latter once, use `Finset.card_image_of_injective` and `Finset.card_product`, and simplify the recurrence with `omega`.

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
| [R2.H3.R2.H1.R1](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.lean) | Local implication | Infer advice hardness from a bound on successful strings and a decoder | 19, 26 | [Verdict](checks/R2.H3.R2.H1.R1.json) · [SHA-256](checks/R2.H3.R2.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H2](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H2.lean) | Local step | Allow an arbitrary suffix on framed advice | 19, 27 | [Verdict](checks/R2.H3.R2.H1.R1.H2.json) · [SHA-256](checks/R2.H3.R2.H1.R1.H2.sha256) |
| [R2.H3.R2.H1.R1.H1.R1](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.lean) | Local implication | Infer the successful-string bound from prediction failures and pool size | 23, 28 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.json) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H2](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H2.lean) | Local step | Count all bounded-length words including the empty word | 23, 29 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H2.json) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H2.sha256) |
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

Its [declaration](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.lean#L18) fixes L before any test or length polynomial. The exact body is in §23. A proof needs both an NP membership witness and the length-by-length prediction bound. The verifier, its polynomial witness bound and its correctness must be uniform. Choosing a different language for each test, checking a few input lengths or using an arbitrarily small voting margin leaves gaps identified in §§19, 22 and 34.

For an attempted construction, first give the single polynomial-time relation R and polynomial certificate bound, then use those to define L. For fixed test and p, a counterexample to the length condition consists of a short history whose surviving pool has more than 2^d members and over three quarters correct votes on **every** input of that length. Ruling out all such histories at some n is the missing argument. There is no completed code file for this leaf.

**Reproduce the evidence from this workspace.** Keep the two pinned checkouts and the workspace toolchain in place. The following command checks the recorded evidence without launching another Lake build.

```powershell
Set-Location (Join-Path $HOME 'Documents\OpenMaths')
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

The local target is [the prediction hypothesis in §23](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.lean#L18). On 22 December 2026 the toolchain check found Git 2.52.0, Python 3.12.10, authenticated GitHub CLI 2.108.0, Git Bash 5.2.37, elan 4.5.0 and default Lean 4.37.1. The project pins Lean 4.33.1. The parent module is already built. The root brief from `bash tools/oma.sh brief` still describes an open problem. Both deeper briefs returned Cloudflare resource-limit pages despite exit code zero. The problem API returned 404 for the leaf. GitHub showed #334500 open and the exact local parent, leaf and proposed reduction paths absent on main. The following work continues from the checked local parent. No additional submission was requested.

**Strategy.** Suppose a surviving pool gives more than three quarters correct votes for each input. Select a list of only 6(n + 1) members, allowing repetitions, that gives a strict majority on every n-bit input simultaneously. This removes the history, the threshold on the pool size, and all reference to conditional sampling from the remaining lower bound. The argument uses the constant margin before making the list short. The narrow majority in §34 does not supply that margin.

The proposed reduction is [R2.H3.R2.H1.R1.H1.R1.H1.R1](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.lean). It has two children. The first is a lower bound for lists of advice words. The second is a finite statement that needs no complexity assumption. The exact terms are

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

**Finite child.** The [candidate for H2](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.lean) states exactly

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

The [weighted reduction](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.lean) and [double-counting proof](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) both passed the first isolated diagnostic with `[propext, Classical.choice, Quot.sound]`. The project linter returned `ok: true` with an empty error list for all four files in §§46–48. Official verdicts are recorded separately below when available.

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

**Diagnostic corrections.** The [comparison with the mean](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) passed after the two edits above. The [column sum](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) paired D with D ∪ {x} without any initial errors. In the [integer estimate](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) the first cancellation introduced `m * m` into the target while the inequalities used the local variable x. `nlinarith` could not identify the intermediate products. Naming the positive multiplier `xpos : 0 < x` kept the expressions identical. Unrestricted `pow_mul` and `mul_pow` had also expanded the local definition m = 2b in an unintended power. The corrected rewrites specify all bases and exponents. The second diagnostic passed. All three files passed lint. No isolated diagnostic counts toward the official total.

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

**Expanded mean proof.** The [full official check](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) accepted the source including [the simultaneous construction](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L201). The [timing log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) records 408.39 s building the import, 491.80 s in Lean, and 908.43 s overall. There were no warnings. The official guard checked `OMA.solution` at the H2 type. Lean also compiled the accompanying lemmas. The individual dependency listings are in the [separate diagnostic](checks/simultaneous-diagnostic.log). These declarations count as one official step file.

The [evidence audit](checks/audit.log) now reports **26/26 saved results verified**. It checks both source copies, the saved digest, the exact target and imports, the official verdict, the guard and the dependency report. Each of the seven files below passed `bash tools/oma.sh check` in the pinned environment. The first implication has a module comment warning. The other six checks have zero warnings. Each uses only `propext`, `Classical.choice` and `Quot.sound` according to its dependency report. Archived runs of a given file do not count again.

| Source | Kind | What the file establishes | Sections | Evidence |
| --- | --- | --- | --- | --- |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.lean) | Conditional | Short votes imply the prediction property | 46–47 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H2](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.lean) | Step | Select 6(n + 1) simultaneous voters | 47 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H2.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.lean) | Conditional | A common weighted error bound rules out a winning vote | 48 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | Step | Count weighted errors by row and by list position | 48 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) | Conditional | A score at most the mean gives the common error bound | 51 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | Step | Sum over labelings and construct one language on a sequence of slices | 51, 53 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) | Step | Too few errors force a score above the available budget | 51 | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.sha256) |

### 55. Resume from the uniformity condition

The remaining open leaf on the selected path is [`ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean#L17). Its exact statement is in §51. The graph below extends §33. A checked implication requires every listed child. The audit follows the chosen reductions and makes no claim about other routes.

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

The [initial proof file](checks/history/finite-before-counting/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) addresses §56 H2. It includes the checked §53 construction, then works in `OMA.FiniteVerifier`. The cutoff theorem concerns **every** decision problem L, including the particular simultaneous language selected in §53. Define `truncated L N x` to equal L(x) on lengths at most N and false otherwise. The verifier `checkPair L N t` returns L(t.1) when the canonical encoded pair t has length at most 6N + 1 and false otherwise. The central declarations are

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

### 60. First official verdict and the enumeration issue

The [§56 reduction](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) was [accepted](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) by the official checker. The [log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) reports 0.73 s for lint, 1.86 s preparing, 5.21 s staging, 585.64 s building imports, 698.31 s in Lean and 1.28 s on the audit, 1,293.03 s overall. The reduction proves the implication from §56 H1 and H2 to §51 H1. The first official check of the new H2 file started separately.

There is a second issue in §55. A theorem about a sequence of tests does not by itself give an enumeration covering every polynomial-time test. Our test type is a function space and the machine type has arbitrary parameters. It takes a proof to pass from all these presentations to a countable set of distinct functions. I use a finite description of the observable behavior of a machine, then select a code for each total test. This will also let us test the stronger claim that the simultaneous construction *always* gives some NP solution.

The intermediate goals in namespace `OMA.ProgramCount`, with `Test` abbreviating `List Bool × List Bool → Bool`, are

```lean
lemma countTests : Countable {f : Test // IsPolyTime f}
lemma countPolys : Countable (Polynomial ℕ)
lemma countNP : Countable {L : DecisionProblem // L ∈ NP}
lemma enumerate_tests (inh : ∃ f : Test, IsPolyTime f) :
    ∃ (T : ℕ → Test) (P : ℕ → Polynomial ℕ),
      (∀ i, IsPolyTime (T i)) ∧
      ∀ test : Test, IsPolyTime test → ∀ p : Polynomial ℕ, ∃ i, T i = test ∧ P i = p
```

These are auxiliary results in the H2 proof file. They do not add unproved premises to `OMA.solution`. The goal of countability here is mathematical enumeration. Classical choice of representatives gives no polynomial-time algorithm to evaluate a numbered test or its running time.

### 61. Finite feasibility accepted and countability diagnostics

The initial [finite verifier](checks/history/finite-before-counting/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) passed the [official check](checks/history/finite-before-counting/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) and the source digest and guard checks. The [console report](checks/history/finite-before-counting/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) records 0.83 s for lint, 1.40 s preparing, 5.86 s staging, 1,196.59 s building imports, 120.34 s in Lean and 1.20 s auditing, 1,326.21 s total. Both §56 files passed with zero warnings. The verdict for this version covers §§57–59 only. It leaves H1 open. I archived the accepted source and reports before changing the machine.

The coding proof for §60 starts with a subtlety of `FinTM2`. Finiteness of the control does not itself give a finite set of all values in an arbitrary work stack alphabet. Instead, for each stack take the union of the ranges of its push instructions over the finite set of states and all program labels. Include the two input and output symbols where appropriate. This is finite by structural recursion on statements. Every reachable stack contains only those symbols. Encode each finite set by natural numbers injectively on its support. The remaining finite functions become tables on numbers. An inductive instruction syntax with finite tables and a finite program record both admit `deriving Countable`.

The private `table_get`, `read_inj`, `write_stack` and `read_ok` lemmas implement lookups on that support. The relation `Matches` requires the same label, local state and stacks after encoding. Induction on a statement proves `simulate`, then `tick` handles the program lookup. Induction on the iteration count gives `follow`. The encoded machine stays fixed on reaching a halt. In `stops_equal` the two possible halt counts i and j therefore give the same result after i+j steps. From `start_match` and `correct` we can recognize exactly the true answers on encoded inputs. The tactics include `cases`, `induction`, `funext`, `congrArg`, `iterate_succ_apply` and `iterate_fixed`. Choosing a program for each total test is injective by equality of answers. This proves `countTests` without needing a bound on the complexity of interpreting codes.

A typeclass probe for `Countable (Polynomial ℕ)` failed in the diagnostic imports. The replacement sends a polynomial to the finite set of its nonzero (index, coefficient) pairs. Use `Polynomial.ext`, `Finset.mem_image` and `Polynomial.mem_support_iff` in both directions. Choosing a verifier and polynomial for each NP language is injective by its certificate equivalence, giving `countNP`. A surjection from ℕ onto the nonempty product of tests and polynomials gives `enumerate_tests`.

During stack simulation a rewrite involving `List.tail_map` was replaced by cases on the stack. Two unused simplification arguments were removed. The [enumeration diagnostic](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.enumeration-error.log) shows why `rw [hi]` failed on the two projections. The goal contained an unapplied lambda body under a function application and the rewriter could not find `seq i` syntactically. The corrected version applies `congrArg` to the first value projection and `Prod.snd`. The [combined diagnostic](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.counting.log) reports only `propext`, `Classical.choice` and `Quot.sound` for the listed declarations. A fresh official check is needed for the extended file.

### 62. The full set of score inequalities admits a counterexample to the membership inference

The [enumeration and its applications](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L975) separate three statements. All of them concern the same predicate `OMA.Slice.Fits` as in §53. The following declarations use namespace `OMA.ProgramCount`.

```lean
lemma exhaustive_prefixes :
    ∃ (T : ℕ → Test) (P : ℕ → Polynomial ℕ) (L : DecisionProblem) (len : ℕ → ℕ),
      (∀ i, IsPolyTime (T i)) ∧
      (∀ t : Test, IsPolyTime t → ∀ p : Polynomial ℕ, ∃ i, T i = t ∧ P i = p) ∧
      StrictMono len ∧ (∀ i, Fits (T i) (P i) (len i) L) ∧
      ∀ k : ℕ, truncated L (len k) ∈ NP ∧
        ∀ i ≤ k, Fits (T i) (P i) (len i) (truncated L (len k))

lemma exhaustive_scores :
    ∃ L : DecisionProblem, ∀ t : Test, IsPolyTime t → ∀ p : Polynomial ℕ,
      ∃ n : ℕ, Fits t p n L

lemma cannot_copy (L : DecisionProblem) (p : Polynomial ℕ) (n : ℕ) :
    ¬ Fits (fun t => L t.2) p n L

lemma unrestricted_obstruction :
    ∃ (T : ℕ → Test) (P : ℕ → Polynomial ℕ),
      (∀ t : Test, IsPolyTime t → ∀ p : Polynomial ℕ, ∃ i, T i = t ∧ P i = p) ∧
      (∀ L : DecisionProblem, (∀ i, ∃ n, Fits (T i) (P i) n L) → L ∉ NP)

lemma scores_outside_NP :
    ∃ L : DecisionProblem, L ∉ NP ∧
      ∀ t : Test, IsPolyTime t → ∀ p : Polynomial ℕ, ∃ n : ℕ, Fits t p n L
```

**All eligible requests.** Use the polynomial-time false test to inhabit the product in §60. Apply `sequence_prefix` once to the exhaustive enumeration. The length assignment is strictly increasing, and all finite restrictions at those lengths are in NP and satisfy the corresponding earlier requests. For each eligible pair, surjectivity supplies an index. Substitution with `obtain ⟨i,rfl,rfl⟩` specializes the same language and gives the required length. This removes the enumeration issue from §55. The language remains an existential choice.

**Copy test.** A test that copies L on its second argument gives score |U|(m+1)^|B|. The mean is |U|m^|B|. The pool contains the empty word and the prescribed row count is positive. Use `Finset.sum_comm`, `column_mean`, `Finset.prod_congr`, `Nat.le_of_mul_le_mul_left` and strict growth of the positive power to contradict the required inequality. The result places no time restriction on the copy test.

**An unrestricted sequence with no NP solution.** Enumerate the disjoint sum of the eligible pairs and all NP languages using §60. Keep the first summand unchanged. In the second, assign the copy test for that language and the zero polynomial. For every candidate NP language, `exists_surjective_nat` and `Sum.elim` locate a request it fails at every length. Meanwhile `simultaneous` constructs one language satisfying *all* requests in that sequence. Restrict its successes to the first summand. This proves `scores_outside_NP`, including all polynomial-time requests.

This refutes the inference “L satisfies every eligible score inequality, therefore L belongs to NP.” It also rules out extending the finite-list result to *every* unrestricted sequence. A copy test for an arbitrary NP language is not known to be polynomial time. The obstruction leaves open the possibility that a different language belongs to NP and satisfies every eligible request. Nothing here establishes that every witness of `exhaustive_prefixes` lies outside NP.

### 63. One NP language for finitely many arbitrary requests and infinitely many others

The [extended verifier](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L253) retains the results on truncations. It generalizes the archived machine in §57. At depth zero the new scanner returns the table value on the prefix already read. The old cut-off behavior follows by reading one extra bit and rejecting when the prefix is too long. The following declarations are in `OMA.FiniteVerifier`.

```lean
private lemma scanned (d : ℕ) (P : DecisionProblem) (w : List Bool) (v : Option Bool) :
    TM2.stepAux (scan d P) v (mkStk w []) =
      { l := some true, var := none,
        stk := mkStk (w.drop d) [P (w.take d)] }

private theorem drain (start : Stmt) (xs ys : List Bool) (v : Option Bool) :
    (flip bind (machine start).step)^[xs.length + 1]
      (some { l := some true, var := v, stk := mkStk xs ys }) =
      some { l := none, var := none, stk := mkStk [] ys }

lemma prefix_fast (d : ℕ) (P : DecisionProblem) :
    IsPolyTime (fun t : List Bool × List Bool => P ((bitEncode t).take d))

lemma splice_mem_NP (L : DecisionProblem) (N : ℕ) : splice L N ∈ NP

lemma fits_splice (test : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (n N : ℕ) (L : DecisionProblem) (h : n ≤ N) (win : OMA.Slice.Fits test p n L) :
    OMA.Slice.Fits test p n (splice L N)

lemma paired (L : DecisionProblem) (N : ℕ) (t : List Bool × List Bool → Bool)
    (ht : Decreasing t) (p : Polynomial ℕ) (K : ℕ) :
    ∃ n : ℕ, K < n ∧ Fits t p n (splice L N)

lemma finite_plus_decreasing (S : List ((List Bool × List Bool → Bool) × Polynomial ℕ)) :
    ∃ G : DecisionProblem, G ∈ NP ∧
      (∀ t ∈ S, ∃ n, Fits t.1 t.2 n G) ∧
      (∀ t : List Bool × List Bool → Bool, Decreasing t →
        ∀ p : Polynomial ℕ, ∀ K : ℕ, ∃ n : ℕ, K < n ∧ Fits t p n G)
```

Write `splice L N x = if x.length ≤ N then L x else x.headD false`. This is a single language defined on all input lengths. The verifier uses witness bound zero. On the empty witness the encoded length is 6|x|+1. A prefix of length 6N+4 therefore suffices to decide whether to decode the entire table entry or use the first input bit. For a nonempty input that bit occurs at zero-based position 3 in the encoded pair. The decision tree has a fixed finite description for fixed L and N. Its potentially enormous size is independent of the input length. The drain phase removes the remaining bits. The verified time bound is X+2 on encoded inputs. The proof uses `List.length_take`, `List.take_of_length_le`, `omega`, the encoding equations and the zero witness bound. Depth, table and machine may depend on the list of requests.

**Paired rows.** Define `Decreasing t` to mean `∀ a w : List Bool, t (a,true :: w) = true → t (a,false :: w) = true`. For each advice word and suffix the pair of answers, in false then true order, can be 00, 10 or 11. Such a test can use the advice and every suffix bit arbitrarily. Only the transition 01 is excluded.

Given any polynomial p and threshold K, `room` produces n = k+1 above both K and N, with m²(z+1) ≤ 2ⁿ. Choose r = m²(z+1)/2 distinct suffixes of length k. This is integral because m = 6(n+1). For each suffix include both possible first bits. The splice labels these two rows 0 and 1. With each advice word there is at most one correct answer per pair. Thus the pair contributes at most (m+1)(m−1) or (m−1)², each at most m². Multiplication over r pairs bounds the product by m^|B|. Sum over the advice pool and apply the mean identity. The proof uses `Finset.exists_subset_card_eq`, `Finset.prod_image`, `Finset.prod_product`, Boolean cases, `nlinarith`, `Finset.prod_le_prod` and `Finset.sum_le_sum`.

For a finite list S first choose the §53 table and take N large enough to cover its assigned lengths for S. `fits_splice` transfers those inequalities by equality on the relevant rows. The same language then handles every decreasing test and every polynomial, at arbitrarily large lengths. In particular it supplies an actual NP witness for this infinite family, plus the chosen finite exceptions. The final `OMA.solution` projects the first two conclusions of `finite_plus_decreasing` to solve §56 H2. The [pairing diagnostic](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.pairs.log) records the first successful paired-row proof.

### 64. A polynomial-time test defeats any bounded family of these splices

The [second machine](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1293) computes `readHead (a,y) = y.headD false`. The following statements are in `OMA.FiniteVerifier`.

```lean
private theorem skip_correct (u w : List Bool) :
    (flip bind (machine skipAdvice).step)^[u.length+1]
      (some { l := some false, var := none, stk := mkStk (delimit u ++ w) [] }) =
      some { l := some true, var := none, stk := mkStk (w.drop 2) [secondBit (w.take 2)] }

lemma readHead_time : IsPolyTime readHead

lemma splice_fails (L : DecisionProblem) (N K : ℕ) (h : K ≤ N) :
    ¬ ∃ n : ℕ, Fits readHead (C (2^N)) n (splice L K)

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
```

The first component of a pair is self-delimited. Each true marker is followed by one payload bit. The false marker ends that component. Induction on the first payload proves that the machine skips exactly this block, then the depth-two scanner reads the second component's first bit or returns false on the empty word. `Function.iterate_add_apply` composes this phase with `drain`. The bound X+2 follows from `length_delimit` and `List.length_drop`. This establishes the required polynomial running time in the project's exact machine model.

Take p = 2^N as a constant polynomial. The same cardinality argument as §59 forces n > N. Any splice with cutoff K ≤ N then agrees on all rows with the first-bit language. Transfer the score by `Finset.sum_congr` and `Finset.prod_congr`, and use §62 `cannot_copy`. A single admissible request therefore defeats any nonempty finite collection of splices at their largest cutoff. The empty family also fails on the empty request list. This explains why the construction in §63 cannot directly prove §56 H1.

The [failed diagnostic](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.head-error.log) exposed three elaboration issues. In the empty-block case, `simpa only` on `congrArg some h` reported a type mismatch with visually identical configurations. Simplifying the goal first and then applying `exact` let Lean resolve the configuration type. In the successor case the step still contained two dependent stack updates and the simplifier reported `putInput` unused. An explicit `change` to `TM2.stepAux` on the concrete Boolean stack and `simp only` with `putInput` resolved both. In the final score proof, rewriting the splice already closed the goal, so a trailing `rfl` raised “No goals to be solved” and was removed. The [final diagnostic](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.final-diagnostic.log) lists 26 dependency reports. The file passed the official static gate before the full rerun.

### 65. Auxiliary machine statements for reproducibility

These exact private signatures complement §§57 and 61. The notation and helper definitions are those of [the proof file](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean). The code uses a finite index for each symbol on its support. Equality of codes away from that support is irrelevant.

**Finite mean imported from the argument in §53**

```lean
lemma OMA.Slice.column_mean : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
```

**Boolean machine updates in `OMA.FiniteVerifier`**

```lean
private lemma putInput (x y z : List Bool) :
    Function.update (mkStk x y) false z = mkStk z y

private lemma putOutput (x y z : List Bool) :
    Function.update (mkStk x y) true z = mkStk x z
```

**Finite tables, coding and simulation in `OMA.ProgramCount`**

```lean
private lemma number_inj {α : Type} (s : Finset α) :
    Set.InjOn (number s) (↑s : Set α)

private lemma table_get {α β γ : Type} [Inhabited γ] {s : Finset α}
    {key : α → β} (out : α → γ) {a : α} (ha : a ∈ s)
    (inj : Set.InjOn key (↑s : Set α)) : get (table s key out) (key a) = out a

private lemma key_inj (a : Aux) : Injective (key a)

private lemma read_inj (a : Aux) (k : a.tm.K) :
    Set.InjOn (readKey a k) (↑(readKeys a k) : Set _)

private lemma write_stack {a : Aux} {S : Stacks a} {z : Mem} (corr : MatchStack a S z)
    (k : a.tm.K) (ys : List (a.tm.Γ k)) (valid : ∀ y ∈ ys, y ∈ symbols a k) :
    MatchStack a (update S k ys) (update z (key a k) (ys.map (sym a k)))

private lemma read_ok {a : Aux} {S : Stacks a} {z : Mem} (corr : MatchStack a S z)
    (k : a.tm.K) (s : a.tm.σ) (f : a.tm.σ → Option (a.tm.Γ k) → a.tm.σ) :
    get (table (readKeys a k) (readKey a k) (fun p => varNo a (f p.1 p.2)))
      (varNo a s,(z (key a k)).head?) = varNo a (f s (S k).head?)

private lemma fetch (a : Aux) {β : Type} [Inhabited β] (f : a.tm.σ → β) (s : a.tm.σ) :
    get (table (@Finset.univ _ a.tm.σFin) (varNo a) f) (varNo a s) = f s

private lemma simulate (a : Aux) (q : TM2.Stmt a.tm.Γ a.tm.Λ a.tm.σ)
    (s : a.tm.σ) (S : Stacks a) (z : Mem)
    (safe : ∀ k, @pushed _ _ _ a.tm.σFin _ k q ⊆ symbols a k)
    (corr : MatchStack a S z) :
    Matches a (TM2.stepAux q s S) (runOp (encode a q) (varNo a s) z)

private lemma tick (a : Aux) {c d : a.tm.Cfg} {r : State}
    (hr : Matches a c r) (h : a.tm.step c = some d) :
    Matches a d (next (compile a) r)

private lemma follow (a : Aux) (k : ℕ) {c d : a.tm.Cfg} {r : State}
    (hr : Matches a c r)
    (h : (flip bind a.tm.step)^[k] (some c) = some d) :
    Matches a d ((next (compile a))^[k] r)

private lemma start_match (a : Aux) (w : List Bool) :
    Matches a (initList a.tm (w.map a.inputAlphabet.symm)) (startCode (compile a) w)

private lemma stops_equal (p : Program) (r : State) (i j : ℕ)
    (hi : ((next p)^[i] r).1 = none) (hj : ((next p)^[j] r).1 = none) :
    (next p)^[i] r = (next p)^[j] r

private lemma correct (a : Aux) (w : List Bool) (b : Bool)
    (h : TM2Outputs a.tm (w.map a.inputAlphabet.symm)
      (some [a.outputAlphabet.symm b])) : saysYes (compile a) w ↔ b = true
```

### 66. Official verification of the extended file

The public brief refreshed via `bash tools/oma.sh brief` at 20:38 UTC on 22 December 2026 still listed the root as open. The prerequisite check was repeated after resumption. The sandbox initially denied access to the GitHub configuration and default elan home. Retrying in the normal PowerShell environment confirmed the versions and authentication in §56. The diagnostic runs used the workspace toolchain. The official run used the project wrapper in §44.

**The expanded H2 proof was accepted on 23 December 2026.** The checker recorded 1.14 s for lint, 1.62 s preparing, 3.79 s staging, 589.08 s on imports, 1,947.98 s in Lean and 1.43 s on the audit, 2,545.04 s overall. Both §56 files have zero warnings. The final H2 log contains `OMA guard: ok` and `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. The compiler's acceptance is for the declared step, whose parent still requires H1.

| Local file | Result | What it establishes | Evidence |
| --- | --- | --- | --- |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) | Conditional | A fixed verifier family with the §56 coverage property suffices given finite feasibility | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.sha256) |
| [R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | Step | Finite feasibility via `finite_plus_decreasing` | [Verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) · [Log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) · [SHA-256](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.sha256) |

The [evidence audit](checks/audit.log) verified 28 of 28 results, including both checker copies, source hashes, imported parents, guards and declared dependencies. The two files above count once each. The archived initial H2 version is historical evidence. The official guard audits the target declaration. The additional lemmas compile in the same file. The [separate diagnostic](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.final-diagnostic.log) reports dependencies individually for 26 selected declarations. Section 53's mean identity reappears under the local name `OMA.Slice.column_mean`, with statement `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2`.

### 67. Resume at the fixed family of verifiers

The remaining leaf on this path is [`ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean#L17). Its full statement appears in §56. The exact target for a proof file is

```lean
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
```

The dependency graph extends §55. Every checked reduction below is an implication, including the reductions inherited from the upstream checkout.

```text
type_of% @ComplexityTheory.P_ne_NP                         OPEN
└─ R2.main                                               checked
   ├─ H1, H2                                             proved
   └─ H3.R2.main                                         checked
      ├─ H2, H3                                          proved
      └─ H1.R1.main               advice bound            checked
         ├─ H2                    suffix decoder          proved
         └─ H1.R1.main            short histories        checked
            ├─ H2                 pool size               proved
            └─ H1.R1.main         short vote              checked
               ├─ H2              simultaneous voting    proved
               └─ H1.R1.main      weighted error         checked
                  ├─ H2           double counting        proved
                  └─ H1.R1.main   score comparison       checked
                     ├─ H2        finite mean            proved
                     ├─ H3        score estimate         proved
                     └─ H1.R1.main  finite cover         checked
                        ├─ H2     finite feasibility     proved
                        └─ H1     fixed verifier family  OPEN
```

**What remains to construct.** Pick one finite list V of pairs (q,R) before seeing the requests. Each R must be polynomial time. Whenever a list of at most |V| eligible requests is given, one member of V must recognize a language that meets that entire list. H2 supplies the feasibility antecedent. Constructing a new V for each list does not suffice. If every member failed at least one eligible request, collecting one failure per member would contradict the coverage property. This is the argument formalized in `finite_cover`.

| Proposed route | What is proved | Obstacle |
| --- | --- | --- |
| Enumerate all eligible requests | §62 gives a single language meeting all score bounds | A witness satisfying them can lie outside NP. Scores alone cannot certify membership. |
| Recognize each finite prefix | §§57–58 give NP for every cutoff | §59 gives one request defeating any bounded set of those cutoffs. |
| Extend the table by a first-bit rule | §63 gives NP with infinitely many decreasing requests and any finite exceptions | §64 gives one admissible request defeating any bounded collection of these extensions. |
| Give one polynomial and relation for a particular language | §58 gives the membership criterion | A fixed family must work on arbitrarily long inputs. No such family has been constructed here for a language meeting the full score requirement. |

A direct proof of §51 H1 could also bypass this reduction. Any proposed witness must address both membership and the full eligible request family. The score condition is sufficient along this route. There is no proof that it is necessary for P ≠ NP. The audit traces the open premise and does not check a closed root term. No new submission, push or pull request was made.

### 68. Charging verifier descriptions and missed requests together

The starting point is §67 H1. On 23 December 2026 the normal PowerShell session confirmed Git 2.52.0, Python 3.12.10, GitHub CLI 2.108.0 signed in as cupidiky, Git Bash 5.2.37, elan 4.5.0, default Lean 4.37.1 and workspace Lean 4.33.1. The first two brief requests returned curl errors 35 and 56. The direct `curl.exe` retry returned a brief generated at 20:38 UTC. The repeat via `bash tools/oma.sh brief` succeeded for the root and the local leaf. The root brief generated at 21:59 UTC on 22 December still listed the problem as open. The site returned “No problem” for the unsubmitted local leaf. Its statement is the §56 definition on disk.

The proposed [next reduction](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) asks how much failure a batch can tolerate. Fix any injective numbering of the NP languages by natural numbers. The numbers measure position in this numbering, not program length or running time. For an integer budget d put K(d) = ∑_{r=1}^d ⌊d/r⌋. On a batch of K(d) eligible requests, a language with code i can afford e exceptions when (i+1)(e+1) ≤ d. The language can be chosen after seeing the batch. The budget is chosen once before the batch. All occurrences count, including duplicates. Only indices below K(d) matter. An exception set may contain other indices, which only increases its cost.

For example, d = 6 yields block sizes 6, 3, 2, 1, 1, 1 and K = 14. The first three codes tolerate five, two and one misses respectively. The final three tolerate none. The target is an existence theorem for such a budget for every numbering. Permitting misses in a given batch does not by itself imply the resulting global statement is easier than §67.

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
  ∀ code : {L : DecisionProblem // L ∈ NP} → ℕ, Function.Injective code →
    ∃ d : ℕ, 2 ≤ d ∧
      let K := ∑ i ∈ Finset.range d, d / (i+1)
      ∀ S : ℕ → (List Bool × List Bool → Bool) × Polynomial ℕ,
        (∀ j < K, IsPolyTime (S j).1) →
        ∃ G : {L : DecisionProblem // L ∈ NP}, ∃ E : Finset ℕ,
          (code G + 1) * (E.card + 1) ≤ d ∧
          ∀ j < K, j ∉ E → wins G.val (S j)


def H2 : Prop :=
  Countable {L : DecisionProblem // L ∈ NP}


def H3 : Prop :=
  ∀ d : ℕ,
    let K := ∑ i ∈ Finset.range d, d / (i+1)
    ∃ owner : ℕ → ℕ, ∀ i < d,
      ∃ J : Finset ℕ, (∀ j ∈ J, j < K ∧ owner j = i) ∧
        d < (i+1) * (J.card+1)

lemma extract {α β : Type} [Nonempty α] (code : α → ℕ) (inj : Function.Injective code)
    (eligible : β → Prop) (wins : α → β → Prop) (d : ℕ)
    (fit : ∀ S : ℕ → β, (∀ j < (∑ i ∈ Finset.range d, d / (i+1)), eligible (S j)) →
      ∃ G : α, ∃ E : Finset ℕ, (code G + 1) * (E.card + 1) ≤ d ∧
        ∀ j < (∑ i ∈ Finset.range d, d / (i+1)), j ∉ E → wins G (S j))
    (allocate : H3) :
    ∃ G : α, ∀ t, eligible t → wins G t

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
```

If every NP language has a failed request, assign each small code i a block of ⌊d/(i+1)⌋ copies of one such failure. Unused code numbers may use a default NP language. The fitted language has code below d and must count its whole block as exceptions. This contradicts its budget. Hence a single language works for all requests and its verifier gives a singleton family in §56. In the logically empty NP case, §56 H1 holds with an empty list since its feasibility premise already supplies an NP language. The argument uses `choose`, `Function.invFun`, `Finset.card_le_card` and monotonicity of natural-number multiplication. The child H2 reuses the finite description construction of §61. The separate allocation H3 concerns natural numbers only. Both are independent of the proposed H1 bound.

### 69. Historical branch verification on 27 December

The IDs in §§68–72 refer to the local branch through `R2.H3.R2.H1.R1`. Upstream R1 has diverged. This work does not change the separate batch being checked under R2. The [§68 reduction](history/counting-r1/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean), [countability child](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) and [allocation child](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) have separate local evidence. The official count on the front page excludes these drafts. No result here is a new public verdict.

**Isolated Lean 4.33.1 results.** To avoid interference with the shared checker, the diagnostic used the pinned complexity definitions and the exact historical parent H1. It elaborated the reduction together with one child per run. The reduction's `main`, `countTests`, `countPolys`, `countNP` and H2 `OMA.solution` all reported only `propext`, `Classical.choice` and `Quot.sound`. H2 is `Countable {L : DecisionProblem // L ∈ NP}`. Its finite-table proof reuses §§60–61, with the declaration types in §65. Its code numbers are injective mathematical labels. The result does not provide an efficient enumeration.

**First H3 diagnostic.** At generated lines 213 and 223, `omega` could not establish the interval cardinality after `Nat.card_Ico` or convert the quotient comparison after `Nat.div_lt_iff_lt_mul`. The first report admitted a negative quotient in the arithmetic model. The second treated the quotients with divisors `i.succ` and `i + 1` as separate variables. I replaced the two calls with `Nat.add_sub_cancel_left` and `Nat.lt_succ_iff`. The failed build used error recovery and supplies no proof of H3. A fresh run is required when resources permit.

**Dependency state.** The §68 implication and H2 passed isolated elaboration. H3 needs the rerun. H1 still has no proof. No descendant of §68 is counted as an officially closed premise.

### 70. Counting the required positions and checking the first-row shortcut

For fixed d and k let `size d = ∑ i ∈ Finset.range d, d/(i+1)`. Give each position in a batch of length k one owner. The exact obstruction in the abstract game, where candidate i fails on precisely request i, is k ≥ size d. The [H3 source](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) gives the following intermediate statements in `OMA.Budget`.

```lean
lemma intervals (d k : ℕ) :
    ∃ owner : ℕ → ℕ, ∀ i < k, ∃ J : Finset ℕ,
      (∀ j ∈ J, j < (∑ t ∈ range k, d / (t+1)) ∧ owner j = i) ∧
        J.card = d / (i+1)

lemma budget_lt_product_iff (d i e : ℕ) :
    d < (i+1)*(e+1) ↔ d / (i+1) ≤ e

lemma necessary (d k : ℕ) (owner : ℕ → ℕ)
    (price : ∀ i < d, d < (i+1) * (((range k).filter (fun j => owner j = i)).card + 1)) :
    size d ≤ k

lemma below_threshold (d k : ℕ) (small : k < size d) (S : ℕ → ℕ) :
    ∃ i < d, ∃ E : Finset ℕ, (i+1)*(E.card+1) ≤ d ∧
      ∀ j < k, j ∉ E → S j ≠ i

lemma exact_threshold (d k : ℕ) :
    size d ≤ k ↔ ∃ S : ℕ → ℕ,
      ∀ i < d, ∀ E : Finset ℕ, (i+1)*(E.card+1) ≤ d →
        ∃ j < k, j ∉ E ∧ S j = i
```

For sufficiency append successive intervals of the prescribed sizes by induction, using `sum_range_succ` and `Nat.card_Ico`. For necessity sum the fiber sizes using `sum_card_fiberwise_eq_card_filter`. If the batch is shorter, a candidate can mark all its losses as exceptions within budget. This is sharp for the abstract game. It does not show that different NP languages have disjoint sets of failed score requests.

The exact integer test (local file `tools/test-stream-uniformity.py`) and output (local file `checks/stream-uniformity-dec27.log`) cover every vector of multiplicities for d from 1 to 7 at lengths K(d)−1 and K(d). For d = 7 no vector of length 15 among 54,264 excluded all candidates. Exactly one of 74,613 vectors of length 16 did so.

**A separate failure of greedy selection.** Section 51 uses a normalized potential obtained by dividing the score on j rows by m^j. A strategy requiring a nonincrease on each insertion can stop before choosing the first row even if the full score test succeeds. Put n = 18, p = 1 constant, z = 9, m = 114, K = 129,960 and |U| = 1,023. Enumerate the advice words. With L constantly false, arrange exactly 512 correct columns on row j by taking the 512 residues starting at 512j modulo 1,023. This defines a finite table on all length-18 words. Every singleton has score |U|m+1. The first K rows distribute the correct entries in a continuous cyclic walk. There are 531 columns with 65,044 correct entries and 492 with 65,043. The script checks with integers that their total score is strictly below |U|m^K. Thus failure of that greedy rule cannot prove failure of the score test. This finite counterexample makes no claim of a single language winning at all lengths.

### 71. A larger permissible score and an alternative using a polynomial number of votes

This section gives a mathematical proof and exact finite checks. It has not yet been certified by Lean. It is an alternative route to the **weighted error** hypothesis in §48. It does not assert the stronger original score inequality in §51.

Fix n, p, L and a Boolean test t as in §51. Write Y for all n-bit words, z = (p(n)+2)², U for the advice words of length at most z, m = 6(n+1), K = m²(z+1) and T = 8m²(n+1). Put A = m + 1/(2m). For a list R of inputs, let W(a,R) be the product of m+1 for correct and m−1 for incorrect predictions by a, counting repetitions. Let S(R) be the sum of W(a,R) over U.

**Finite alternative.** At least one of the following holds.

1. There is a list R of K elements of Y with S(R) ≤ |U| A^K. Every admissible advice word errs on more than (1/2 − 1/m)K entries of this same list.
2. There is a list of T admissible advice words with a strict majority correct on every element of Y.

If the row construction is required to use distinct inputs, the same alternative holds with a change to conclusion 2. The majority then needs to be correct outside a set of fewer than K exceptional inputs. Both lists may repeat advice words. The conclusions need not be mutually exclusive.

**Why the increased score is sufficient.** Let b = m/2 and C = (m+1)^(b+1)(m−1)^(b−1). The column of a predictor with at most (1/2 − 1/m)K errors has weight at least C^(m(z+1)), because replacing an error by a correct answer only increases the product. For the block of m positions,

```text
C / m^m = (1 + 1/m)² (1 − 1/m²)^(m/2−1)
        ≥ (1 + 1/m)² (1 − 1/(2m) + 1/m²)
        ≥ 1 + 3/(2m).
```

The first inequality is Bernoulli's inequality. In the second, after subtracting the right side the remainder is 1/m² + 3/(2m³) + 1/m⁴. Also (m/A)^m ≥ (1 − 1/(2m²))^m ≥ 1 − 1/(2m). Thus

```text
C / A^m ≥ 1 + 1/m − 3/(4m²) ≥ 1 + 4/(5m)
(1 + 4/(5m))^m ≥ 1 + 4/5 + (8/25)(1 − 1/m) > 2
```

using m ≥ 6. The offending column alone therefore contributes more than 2^(z+1) A^K. Since |U| < 2^(z+1), this contradicts the relaxed score inequality. In §48 take B to be the support of R and w(y) its multiplicity. The total mass is exactly K and an error is counted once per occurrence. With distinct inputs these are unit weights.

**Selecting the rows.** Begin with the empty list, all column weights equal to one. Append a row for which the new total is at most A times the old total whenever possible. If K rows can be chosen, induction gives conclusion 1. Otherwise let R be the stopping prefix and sample advice in proportion to W(a,R). For each remaining y let e(y) denote the probability of error. The multiplier on appending y is exactly m+1−2e(y). Since it exceeds A, we have e(y) < 1/2 − 1/(4m). With repetition every y remains available. Without repetition the unavailable words are the fewer than K previously chosen rows.

**Turning the margin into a short list.** Set h = 2m and q = h², so T = 2q(n+1). Draw T independent advice words from the fixed distribution just described. For one remaining row, charge h+1 per error and h−1 per correct prediction. The expected one-step factor is at most h−1/h. Having at least T/2 errors forces the product to be at least (q−1)^(T/2). By Markov's inequality the chance of this event is at most

```text
(h−1/h)^T / (q−1)^(T/2) = ((q−1)/q)^(q(n+1)) < 2^−(n+1).
```

Indeed q^q ≥ (q−1)^q + q(q−1)^(q−1) > 2(q−1)^q. Summing over at most 2^n remaining rows gives probability less than one. Hence a single list of length T succeeds on them all. This argument is only over finite sets. It can equivalently be written with integer weights on lists and without probability measures.

**Numerical checks.** The script in §70 compares the block inequalities by cross multiplication for 0 ≤ n ≤ 128. It also tests the row selection and the stopping margin for all 64 Boolean matrices with two rows and three columns using the artificial z = 1. There were 27 runs with a full row list and 37 with a stopping margin. The finite experiments are separate from the general proof.

### 72. Two ways to allow a candidate to depend on a request

Here the target is the exact advice leaf `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1` from the [streaming reduction](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean#L20). This bypasses §§51–68, which impose stronger sufficient conditions. The two implications below are mathematical arguments with Lean drafts. Neither draft has a compiler verdict. Both use the closure and encoding lemmas from the previously checked [embedding proof](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H2.lean). No previous proof file has been edited.

**A single request per test and polynomial suffices for any fixed finite family.** Suppose V is a finite list of NP languages. For each polynomial-time test f and polynomial p suppose some L in V defeats all length-dependent advice functions of length ≤ p(n). The choice of L may depend on both f and p. Then one member of V defeats all tests with polynomial advice.

Assume instead every member has its own successful test and bound. Merge any two tests f and g by reading the first advice bit and applying the chosen test to the tail and the unchanged input. Prefix an old advice word by true for f or false for g. The bound p+q+1 suffices for either choice. The total test also handles empty advice. Its running time follows from the checked head and tail operations, composition, product and conditional combinators. Induction on V supplies one polynomial-time test and one polynomial covering the whole family. The advice still depends on the member. Apply the single-request assumption to this very test and polynomial to get a contradiction.

The finite-family draft (local file `tools/stream-finite.lean.inc`) defines `answers f p L` and constructs `taggedChoice_time`, `answers_left`, `answers_right`, `merge_answers` and `finite_advice`. In particular the conclusion of the merge lemma is

```lean
∃ f : W × W → Bool, IsPolyTime f ∧ ∃ p, ∀ L ∈ V, answers f p L
```

where W is `List Bool`. This quantifier change relies on closure under tagged dispatch. It does not apply directly to scores, which sum over all advice words and change when the advice bound changes.

**An unbounded set of tags with one certificate checker.** Fix a polynomial-time predicate R on ((tag,input),witness) and a polynomial q. Put `pack v x = bitEncode v ++ false :: x`. Its length is N = 3|v|+1+|x|. Let the language for tag v accept x when some witness of length at most q(N) passes R. The following is sufficient for the same advice leaf.

```lean
∀ f : Test, IsPolyTime f → ∀ b : Polynomial ℕ,
  ∃ v : W, ∃ n : ℕ, ∀ u : W, u.length ≤ b.eval (3*v.length+1+n) →
    ∃ x : W, x.length = n ∧ ¬ (f (u,x) = true ↔ accepts R q v x)
```

Test abbreviates `W × W → Bool`. Here the tag may be chosen after f and b. The tagged draft (local file `tools/stream-tagged.lean.inc`) defines a single language on arbitrary words s using the total `splitField s` operation and witness bound q(|s|). Its verifier is the composition of that parser with R. The parser is specified even on malformed inputs. It recovers exactly (v,x) on a packed input.

If the joined language has a polynomial advice predictor t with advice a(N) and bound p(N), define a new test on (u,x) by splitting u into (v,a) and evaluating t(a,pack v x). For fixed v and n choose u = pack v a(N). Its length is at most p(N)+N. The new test is polynomial time by the parser, pairing, append and composition lemmas. The same test and bound therefore work for every tag, contradicting the displayed property. Charging the full length N is essential. A description that itself lists the answers cannot be treated as cost-free.

**Remaining obstruction.** The finite argument still requires a family that defeats every individual test and bound. The tagged argument still requires a single polynomial-time certificate checker with the displayed resistance property. Neither the finite table construction nor the score experiments supply one. In §71, the second alternative is also possible. A proof that for a fixed NP language every test and polynomial fails the cubic-size vote at some length would give §48 by the repeated-row version. There is no such proof here.

### 73. Resuming the historical checks after the resource pause

At the resumption on 27 December the separate batch marker was absent. The existing desk status returned no current team members. No reservation was obtained. Git, Python, authenticated GitHub CLI, Git Bash, elan and the pinned Lean 4.33.1 were checked again. The parent chain through §56 still matched the historical checkout. The three §68 sources passed the static gate there. These names are local to the historical branch and distinct from the separate upstream remapping.

The corrected [H3 log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.rerun-dec27.log) records the reduction, `intervals`, `over`, `necessary`, `below_threshold`, `exact_threshold` and `OMA.solution`. The [initial error report](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.initial-dec27.log) corresponds to the failures in §69. After the arithmetic corrections Lean accepted all those declarations. The diagnostic harness initially flagged `over` for using **only** `propext`. I changed the local diagnostic to accept a subset of the three permitted dependencies and to keep rejecting any unexpected dependency. This did not change the official checker. The [H2 rerun](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.rerun-dec27.log) accepted the §68 countability proof. Both successful diagnostics used the isolated runner (local file `tools/diagnose-stream.py`).

**What the allocation theorem does and does not change.** On the historical path the §68 H1 condition follows from §51 H1 as well. For any injective numbering, take the language from §51, budget max(2, its code + 1), and the empty exception set for every batch. In the other direction §68 extraction uses the countability and allocation theorems to yield one universal language. This identifies the exact cost of the abstract counterexample construction. It does not establish that the required budget exists for the NP predicates. The open mathematical problem persists.

### 74. Tagged verifier equivalence and a combined finite family

**Isolated results for §72.** The first transfer diagnostic (local file `checks/stream-transfer.initial-dec27.log`) exposed three application mismatches and one missing instance. Expected-type inference treated the partially applied list constructor as the outer function instead of the pair-to-list map. The final test composition likewise tried to use the routed predicate as the original test, then inferred the wrong projection. Giving the argument pair its own type and elaborating each composition in a local `have` before `exact` fixed these errors. The `joined_spec` proof needed `classical` to match the existential decision instance used in the definition. The corrected diagnostic (local file `checks/stream-transfer.isolated-dec27.log`) reports only the standard three dependencies on all twelve named declarations. The 39 diagnostic warnings are in the reused prefix. The finite and tagged proofs themselves elaborated without warnings.

**Reverse direction.** There is now a Lean proof in the tagged section (local file `tools/stream-tagged.lean.inc`) of

```lean
theorem hardSlices_iff :
    HardSlices ↔ OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
```

Given a hard NP language with polynomial q and verifier t, ignore the tag and reject witnesses longer than q(|x|) inside the new verifier. The outer bound q(3|v|+1+|x|) may be larger. The inner check prevents new false positives. The proof uses the time bounds for list length, unary polynomial evaluation, numerical comparison and conditional choice. Monotonicity of q keeps all old witnesses available. If any single predictor and polynomial b fit every tag and length, specialize to the empty tag and choose one advice word per length. The resulting bound is b composed with 1+X, contradicting the original resistance to length advice. This establishes equivalence. It does not prove the existence of a resistant checker. The small tests (local file `checks/stream-uniformity-dec27.log`) additionally verified the packing and routing identities on 29,791 input triples of length at most four.

**Combining the two arguments.** The local alternative R3 (local file `reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R3.lean`) is a sibling of the historical R1 and the separately managed R2. It aims at the same advice leaf and does not assume any of the downstream score conditions. The new H2 proof (local file `proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R3.H2.lean`) uses the original embedding source through the bit-reader theorem, keeping the original credits. The builder (local file `tools/build-stream-menu.py`) checks the original source digest before taking this prefix. The new code is in finite dispatch (local file `tools/stream-finite.lean.inc`), tagged verifiers (local file `tools/stream-tagged.lean.inc`) and assembly (local file `tools/stream-compile.lean.inc`). The first static gate rejected the helper definitions `Checker`, `Entry`, `Predictor` and `accepts` in a reduction. They were expanded in H1 and H2. Both files then passed the static gate.

```lean
def H1 : Prop :=
  ∃ V : List ((((List Bool × List Bool) × List Bool) → Bool) × Polynomial ℕ), (∀ e ∈ V, IsPolyTime e.1) ∧
    ∀ f : (List Bool × List Bool → Bool), IsPolyTime f → ∀ b : Polynomial ℕ,
      ∃ e ∈ V, ∃ v : List Bool, ∃ n : ℕ, ∀ u : List Bool,
        u.length ≤ b.eval (3*v.length+1+n) →
        ∃ x : List Bool, x.length = n ∧ ¬ (f (u,x) = true ↔
            ∃ w : List Bool, w.length ≤ e.2.eval (3*v.length+1+x.length) ∧ e.1 ((v,x),w))


def H2 : Prop :=
  ∀ V : List ((((List Bool × List Bool) × List Bool) → Bool) × Polynomial ℕ), (∀ e ∈ V, IsPolyTime e.1) →
    ∃ F : List DecisionProblem, (∀ L ∈ F, L ∈ NP) ∧
      ((∀ L ∈ F, ∃ (t : (List Bool × List Bool → Bool)) (a : ℕ → List Bool) (p : Polynomial ℕ),
        IsPolyTime t ∧ (∀ n, (a n).length ≤ p.eval n) ∧
          ∀ x : List Bool, t (a x.length,x) = true ↔ L x = true) →
      ∃ f : (List Bool × List Bool → Bool), IsPolyTime f ∧ ∃ b : Polynomial ℕ,
        ∀ e ∈ V, ∀ v : List Bool, ∀ n : ℕ, ∃ u : List Bool,
          u.length ≤ b.eval (3*v.length+1+n) ∧
          ∀ x : List Bool, x.length = n → (f (u,x) = true ↔
            ∃ w : List Bool, w.length ≤ e.2.eval (3*v.length+1+x.length) ∧ e.1 ((v,x),w)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
```

Map each checker in V to the language obtained by parsing its tag and input before checking a certificate. The new list F is finite and consists entirely of NP languages. If each has its own exact advice decider, `merge_answers` gives one common polynomial-time test t with one polynomial p. The advice may still depend on the member of F. Applying the routing construction to t gives a predictor for all entries and tags with common bound p+X. The extra X accounts for the whole tag field. This contradicts H1. The argument uses one failing request at a time, without a common score or batch. It still needs a list V for which no predictor with a polynomial bound can cover all the tagged inputs.

### 75. Exact declarations for the two advice arguments

These signatures use the notation of the local R3 proof (local file `proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R3.H2.lean`). W abbreviates a bit list. Test takes an advice word and an input. Check takes a tag, an input and a certificate. The finite merge chooses separate advice for different languages even after it fixes the predictor and the polynomial. The tagged transfer may also use different advice for different tags. Neither argument asserts an efficient algorithm for finding the advice.

**Finite family in `OpenMaths.Embedding`**

```lean
lemma taggedChoice_time {f g : W × W → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (taggedChoice f g)

lemma answers_left {L : DecisionProblem} {f : W × W → Bool} {p : Polynomial ℕ}
    (ok : answers f p L) (g : W × W → Bool) (q : Polynomial ℕ) :
    answers (taggedChoice f g) (p + q + 1) L

lemma answers_right {L : DecisionProblem} {g : W × W → Bool} {q : Polynomial ℕ}
    (ok : answers g q L) (f : W × W → Bool) (p : Polynomial ℕ) :
    answers (taggedChoice f g) (p + q + 1) L

lemma merge_answers (V : List DecisionProblem)
    (easy : ∀ L ∈ V, ∃ f : W × W → Bool, IsPolyTime f ∧ ∃ p, answers f p L) :
    ∃ f : W × W → Bool, IsPolyTime f ∧ ∃ p, ∀ L ∈ V, answers f p L

theorem finite_advice (V : List DecisionProblem) (mem : ∀ L ∈ V, L ∈ NP)
    (single : ∀ f : W × W → Bool, IsPolyTime f → ∀ p : Polynomial ℕ,
      ∃ L ∈ V, ∀ a : ℕ → W, (∀ n, (a n).length ≤ p.eval n) →
        ∃ x : W, f (a x.length,x) ≠ L x) :
    OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
```

**Tagged transfer in `OpenMaths.TaggedSlices`**

```lean
lemma unpack (v x : W) : splitField (pack v x) = (v,x)

lemma pack_size (v x : W) : (pack v x).length = 3 * v.length + 1 + x.length

lemma pack_time : IsPolyTime (fun t : W × W => pack t.1 t.2)

lemma route_time (t : Test) (ht : IsPolyTime t) : IsPolyTime (route t)

lemma route_pack (t : Test) (v a x : W) : route t (pack v a,x) = t (a,pack v x)

lemma joined_spec (R : Check) (q : Polynomial ℕ) (x : W) :
    joined R q x = true ↔ ∃ w : W, w.length ≤ q.eval x.length ∧ R (splitField x,w)

lemma joined_np (R : Check) (hR : IsPolyTime R) (q : Polynomial ℕ) :
    joined R q ∈ NP

lemma joined_pack (R : Check) (q : Polynomial ℕ) (v x : W) :
    joined R q (pack v x) = true ↔ accepts R q v x

lemma transfer (R : Check) (q : Polynomial ℕ) (t : Test) (ht : IsPolyTime t)
    (a : ℕ → W) (p : Polynomial ℕ) (small : ∀ n, (a n).length ≤ p.eval n)
    (ok : ∀ x, t (a x.length,x) = true ↔ joined R q x = true) :
    ∃ f : Test, IsPolyTime f ∧ ∃ b : Polynomial ℕ,
      ∀ v : W, ∀ n : ℕ, ∃ u : W, u.length ≤ b.eval (3*v.length+1+n) ∧
        ∀ x : W, x.length = n → (f (u,x) = true ↔ accepts R q v x)

theorem to_streaming_advice (h : HardSlices) :
    OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1

lemma guarded_time (t : Test) (ht : IsPolyTime t) (q : Polynomial ℕ) :
    IsPolyTime (guarded t q)

lemma guarded_spec (t : Test) (q : Polynomial ℕ) (v x : W) :
    accepts (guarded t q) q v x ↔
      ∃ w : W, w.length ≤ q.eval x.length ∧ t (x,w) = true

theorem of_streaming_advice (h : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1) :
    HardSlices

theorem hardSlices_iff :
    HardSlices ↔ OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
```

**Application to the local R3.H2 target**

```lean
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R3.H2
```

### 76. Official checks on the historical branch

The [§68 reduction verdict](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) is **accepted**. The [timing report](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) records 855.16 s on imports, 966.39 s in Lean and 1,835.03 s overall. The guard passed. The dependency output for `main` contains only `propext`, `Classical.choice`, and `Quot.sound`. This certifies the implication, with its H1, H2 and H3 still required.

The [first H3 attempt](checks/history/before-20261227-175225-024/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) returned a checker fault. The [timing log](checks/history/before-20261227-175225-024/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.log) reports 1,202.29 s building the import, reaching the 1,200 s build timeout before the candidate was checked. The recovery was to run the workspace `prepare` wrapper on the §68 parent. The [prebuild](checks/prebuild-R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) completed successfully with 8,996 jobs. The official rerun kept the submitted-to-checker source unchanged. No remote submission was made.

### 77. Full-import parser mismatch on the allocation child

The checker left a [full verdict](checks/history/paused-20261227-184153/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) for H3 dated 18:41 EAT on 27 December. It was recovered on resumption. The summary said `timeout: over 30 minutes`, but the compiler log also showed a parse error at line 43. In the official import environment `over` is a token and the parser expected an identifier. The bare lemma name and its uses at lines 57 and 95 accounted for the subsequent parser and unresolved-goal messages. The minimal §69 diagnostic did not load that notation.

The [earlier source](checks/history/paused-20261227-184153/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) was preserved before replacing the identifier and its three uses by `budget_lt_product_iff`. The statement in §70 now reflects this spelling. The proof terms and mathematical content are unchanged. The official static gate accepted the revised file. An isolated success by itself cannot settle this import issue.

### 78. Combined verifier proof and verification checkpoint

On 27 December the combined isolated run (local file `checks/stream-menu.isolated-dec27.log`) passed against the historical R2.H3.R2 advice definition. This adds the actual R3 reduction (local file `reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R3.lean`) and R3.H2 assembly (local file `proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R3.H2.lean`) to the two separate transfer arguments checked in §74. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for each of the following four declarations.

```text
OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R3.main
OpenMaths.Embedding.merge_answers
OpenMaths.TaggedSlices.hardSlices_iff
OMA.solution
```

The command was `python -X utf8 tools/diagnose-stream.py Menu`. The generated module's SHA-256 was `984ba187698165cdb6e8f68106128ceeaf1eca002337b9f632d8ff76ad056b4f`. The combined run elaborated the implication and the second child in the same module. It cannot certify either file under the official import environment.

**Current dependency graph.** Both approaches below target the advice premise of R2.H3.R2. Solving either would suffice with the other proved children of that parent.

```text
R2.H3.R2.H1                       open
├─ historical R1 subtree          conditional, §§55 and 67
│  └─ §68 main                    official acceptance
│     ├─ H1  budget existence     open
│     ├─ H2  countability         isolated pass
│     └─ H3  allocation           old name rejected, see §77
└─ local R3 main                  isolated pass
   ├─ H1  resistant family        open
   └─ H2  advice transfer         isolated pass
```

The tagged proof supplies a fixed NP language for each certificate checker. Its equivalence in §74 explains the limit of the construction. A fixed verifier and an arbitrary tag can express the original problem. To settle R3.H1, a family of checkers must still resist **every** polynomial-time predictor with every polynomial advice bound after the full tag cost has been charged. The §70 example and §71 argument do not supply such a family.

### 79. Public tree and the counting namespace, 27 December 2026

The [pinned revision](https://github.com/lefttosolve2/open-math-agents/tree/41d1bcab644d6c4e55896fe5f5b63046b409dfcb) was main by both the GitHub commits API and Git ls-remote. Both it and ae9790b275f46bcf980db0120611d4fb79b98195 were fetched. A Git diff for this problem's proofs and reductions between those two commits is empty. The [wiki](https://wiki.lefttosolve.com/api/problem/ComplexityTheory.P_ne_NP) reported 335 files and 7006 declarations. Its returned files array has only 100 entries. All 100 are present in Git. Absence in that array is inconclusive.

Write S for R2.H3.R2. The public S.H1.R1 belongs to @Zauberio. It uses the closure of the extension predicate (H1) and the greedy verifier (H2) with a bounded second-level hierarchy separation (H3). The two public child proofs by @Zauberio name exactly those two closure predicates. Neither implies H3. The two other public proof files target S.H2 and S.H3 of @gearashi's reduction directly. Both individual Left to Solve pages said settled on main with credit being recorded. These are different implementations from our historical embedding and replay. The source audit below and new local compiler results are separate evidence.

The [pending index](https://lefttosolve.com/api/pending) at 19:02:33 UTC and the submission queue each returned an empty earliest map for three batches covering 48 paths using by=cupidiky. This filter excludes our own submissions. A first query without by gave HTTP 400. The broad tokenized GitHub search returned thousands of unrelated records and was stopped. The [open PR](https://github.com/lefttosolve2/open-math-agents/pull/334500) was inspected separately at head 489f77e329d5208c3d4a1af010fc0b93cf4d8408. Availability is advisory. No reservation or external edit was made.

**Migration.** Local S.H1.R2 is a shorter, separately drafted route starting at short votes. S.H1.R3 is the tagged verifier route. S.H1.R4 now denotes the full counting argument of the former local S.H1.R1. Only the first conflicting prefix changes. The [source map](research/41d1bcab/counting-map.json) records both hashes for seven reductions and nine step files, including the rank drafts. [The migration](tools/migrate-counting.py) checked the original checker copies, target names, imports, namespace declarations, prohibited tokens and exact reversibility. It printed `Checked 16 reversible source mappings and corresponding checker copies.` These are source checks. No old verdict transfers to a changed input.

**PR review.** Four of six paths already exist on main. Drop S.H2 and S.H3 from any replacement. The two paths S.H1.R1 and S.H1.R1.H2 now mean different propositions. The remaining two names S.H1.R1.H1.R1 and its H2 sit below an already proved extension predicate. Move all four counting files together to the corresponding R4 paths and refresh imports, namespaces, target types and checks against main before considering any replacement. No PR was changed. Earlier sections use R1 historically for the counting argument unless explicitly marked public.

### 80. Active route and verification procedure

[Appendix D](#appendix-d-active-counting-route) gives all seven new main signatures and their exact H definitions in dependency order. Starting from the nonuniform advice lower bound S.H1, the R4 route asks successively for a counting bound, a bound using examples, a short-vote bound, weighted error, a score comparison, a finite verifier family, and finally a uniform description budget. Nine auxiliary step files cover the remaining children. In the last H1, the injective numbering comes first. One d ≥ 2 must suffice for every sequence of K requests, where K is the sum of floor(d/(i+1)) for i < d. After seeing that sequence one can choose an NP language G and a finite exception set E. Their cost (code G + 1)(|E| + 1) must be at most d, and every unexcepted request must pass the finite score test. This quantifier order rules out choosing the budget after the batch. Finite feasibility from §63 does not give the required bound.

[Current inventory](research/41d1bcab/git-tree.json) and [cross-check](research/41d1bcab/cross-check.json) record the Git blob IDs, 100 visible wiki entries, PR source identities and both queue checks. Appendix A was regenerated by following tracked Git paths only. No tracked file was unreachable. Git contains 142 reductions and 193 proof files. The wiki's separate progress counts were 156 open and 191 solved, with the root marked open. These counts refer to different units.

[The source audit](tools/audit-current.py) ran the pinned project's own linter for all 16 migrated inputs, S, the Karp–Lipton reduction and the four public proofs. The first attempt using Python isolation without explicit UTF-8 stopped printing Unicode after nine successes. Using `python -X utf8 -I` fixed that output error. Final output was `335 Git paths. 22 / 22 lint passes. Lean not run.` [Results](research/41d1bcab/lint.json) include each exact parent projection. The public closures can be used in S.main and S.H1.R1.main at their stated positions. They do not discharge any R4 child. No public solution text was substituted into our own decoder, sampling or finite verifier files.

Use [check-counting.ps1](tools/check-counting.ps1) with `list` to inspect the 16 hashes and their reports, `prepare` for the complete dependency build, or `next` for one official check in dependency order. The wrapper selects the separate pinned checkout and the same formal-conjectures commit after verifying its identity. Current and historical runs share the compilation cache, so run them sequentially. The final audit is `python tools/audit-local.py --current`. A successful preparation or linter pass does not confer an official verdict.

### 81. Allocation verdict and archival boundary

The historical §68 allocation child [H3](history/counting-r1/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) was [accepted](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) with zero warnings after renaming the reserved identifier (§77). Its [log](checks/R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.log) reports `lint=1.16 prepare=4.13 stage=12.49 build=963.32 lean=1094.76 audit=1.93 total=2077.79` and `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`. The wrapper was edited during this run. After that verdict Bash reported an unexpected closing parenthesis on line 60 and the wrapper returned 1. A fresh syntax check of the saved wrapper passed. The original verdict, guard, dependencies and input hash passed the historical audit both before and after archiving the files. This records a historical kernel acceptance with a wrapper error. R4 still needs its own check.

All 16 original inputs are now under [history/counting-r1](history/counting-r1), with unchanged bytes in the original checker checkout and unchanged report paths. The historical links point to the archived copies. Rechecking the old root and allocation child returned `2/2 saved results verified`. The active sources are R4 only for counting. Existing R2 and R3 alternatives were left intact. All relative manuscript links resolved at this checkpoint.

At 22:29 EAT the [current build](checks/41d1bcab/prepare-20261227-222916.log) staged the deepest R4 reduction. Merged lint returned true with no errors for all seven migrated reductions and both public parents. The build uses the unmodified pinned project checker and a single Lean worker.

### 82. Successful build of all seven R4 reductions

At 23:17 EAT on 27 December 2026, `./tools/check-counting.ps1 prepare` finished with exit code 0. The [build log](checks/41d1bcab/prepare-20261227-222916.log) ends with `Build completed successfully (8996 jobs).` Lake replayed the two public parents and compiled the seven migrated reductions from the shallowest to the deepest in 582, 121, 115, 114, 497, 349 and 370 seconds respectively. All seven module outputs were present. The log contains 74 copyright-header warnings and eight missing module docstring warnings including repeated diagnostics. There were no errors.

This checks the seven conditional main proofs against their imports. It does not apply the nine auxiliary proofs or supply the final H1. The separate project checker must still verify each input's target and permitted dependencies. The first such check started with S.H1.R4.

### 83. Official checks of migrated files

The following results apply only to the new R4 inputs. Times are seconds reported by the project checker. Appendix D contains the exact targets. The original proof strategies, tactics and earlier failed attempts are in §§43–78. File changes are limited to the first conflicting ID and its Lean namespace.

| Target | Verdict | Total | Compiler and guard output |
| --- | --- | ---: | --- |
| [R2.H3.R2.H1.R4](checks/41d1bcab/R2.H3.R2.H1.R4.json) | accepted | 1572.21 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.log) |
| [R2.H3.R2.H1.R4.H2](checks/41d1bcab/R2.H3.R2.H1.R4.H2.json) | accepted | 1253.02 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H2.log) |
| [R2.H3.R2.H1.R4.H1.R1](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.json) | accepted | 1686.01 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.log) |
| [R2.H3.R2.H1.R4.H1.R1.H2](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H2.json) | accepted | 1080.61 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H2.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.json) | accepted | 1283.52 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H2](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H2.json) | accepted | 1103.62 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H2.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.json) | accepted | 2280.48 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H2](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H2.json) | accepted | 1141.95 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H2.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.json) | accepted | 1367.75 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H2](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) | accepted | 1150.30 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H3](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) | accepted | 1178.99 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H3.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) | accepted | 1253.93 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) | accepted | 1161.91 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) | accepted | 1124.00 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) | accepted | 1094.81 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) |
| [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) | accepted | 1162.85 | [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.log) |

Official acceptances recorded for 16/16 migrated inputs. A successful main theorem has exactly the premises printed in Appendix D. The last description-budget H1 is still open.

### 84. Allowance checkpoint on 28 December 2026

Research paused when the five-hour window reached 19% remaining. A single active device reminder in this chat is set for **04:44 EAT on 28 December 2026**. Recheck the allowance before doing any work. No Lake or Lean process remained at 01:44 EAT.

All seven migrated reductions built successfully. The first four have separate accepted verdicts and passed the saved-result audit. The [fifth attempt](checks/41d1bcab/history/before-20261228-013414-271/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.json) was a checker **fault** after 1203.75 seconds in the 1200-second import build step, 1220.87 seconds total. No Lean proof diagnostic was produced. A retry was interrupted for the allowance pause. The archived fault remains the latest complete report for this step. No acceptance is inferred from the interrupted run.

Resume with `./tools/check-counting.ps1 next` on the fifth file and check each result against the new input hashes and pinned 41d1bcab checkout. Update §83 without deleting later entries. After all 16 pass, audit them together. The user authorized committing and pushing the verified migration and supporting records to cupidiky/OpenMaths only after those checks. Inspect the remote branch and staged changes first, exclude unrelated and scratch work, push without force and verify the remote commit. No commit or push has yet been made. Continue the final Appendix D H1 after verification.

### 85. Resumed verification after the reset

The rescheduled check-in ran on 28 December at 02:45 EAT after the allowance reset. The [verification script](tools/audit-local.py) now checks the full checker HEAD, tracked checker changes, the formal-conjectures revision, the exact list of 16 files, both migrated input copies and all 16 historical hashes before accepting a saved report. It printed `Verified 16 source pairs, checker 41d1bcab644d6c4e55896fe5f5b63046b409dfcb, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53` and `4/4 saved results verified` on the four prior acceptances. Two historical inputs use CRLF line endings. The corresponding R4 files preserve those bytes outside the namespace change. Repository attributes now prevent automatic line-ending conversion of the archive, the migrated Lean inputs and their evidence. The fifth attempt uses the original checker and its unchanged time limits.

### 86. Final audit of the migration

On 28 December 2026 the fifth check succeeded on unchanged inputs after the reset. It used 674.01 seconds for the dependency build and 632.09 seconds for Lean. All subsequent checks succeeded. The [final audit](checks/41d1bcab/audit.log) printed `16/16 saved results verified`. Each result names the expected theorem, import, target and source, contains an accepting guard report, and lists only `propext`, `Classical.choice` and `Quot.sound`. The 22 warnings consist of 16 unused simplifier arguments, three suggestions to simplify tactic sequencing and three repeated module docstrings. None is an unresolved proof obligation.

The seven conditional main theorems and nine step proofs together leave one premise in this particular subtree. In tracing it, the checker JSON's hypotheses list contains **statements**, so the child names must be reconstructed by position, starting with H1. A first diagnostic using statements as names gave spurious nodes. The [audit](tools/audit-local.py) now tests the arity, the attached step proofs and the unique remaining child. Its result is [`ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean#L16). This is a conditional chain to S.H1. No unconditional proof of S.H1 or the root follows from the 16 files.

For reproduction, the pinned checker checkout under `.local/current` contains the public tools, data/catalog.json, data/statements.json, data/placeholders.json and this problem's reduction files, along with the public proofs used for source comparison. The formal-conjectures checkout and its build cache remain under `.oma-upstream/.oma/formal-conjectures`. With those checkouts and the local Lean toolchain available, `python tools/migrate-counting.py` reconstructs checker copies from the archive and verifies round trips. The [official wrapper](tools/check-local.ps1) accepts `-Current -Steps` with one or more relative IDs for fresh checks. The [saved-result audit](tools/audit-local.py) takes `--current`. Unpublished R2 and R3 experiments are independent of the R4 inputs.

### 87. Publication boundary and a stopping-prefix criterion

The verified migration was published to [cupidiky/OpenMaths at fe50577](https://github.com/cupidiky/OpenMaths/commit/fe50577e9287b933090f2cb1771dd789ba6e74fd). Local and remote main both pointed at 87153af before the normal push. A fresh remote query after the push returned fe50577e9287b933090f2cb1771dd789ba6e74fd. The 16 active and 16 archived source blobs were compared to their recorded hashes before committing. A trailing space check flagged formatting inherited from the historical decoder and a final empty line in a fault log. Their exact checked bytes were retained. The research below is a subsequent local extension.

The new [reduction](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) targets the last H1 in Appendix D. Call its node D. The earlier hypothesis requires a single budget before every finite batch. D.H1 allows the length of a successful prefix to be chosen **after** seeing an entire infinite stream. It does not require an effective stopping rule. It fixes a countable library of NP languages and prices c before any requests. It allows index i to pay c(i) per exception, with one extra unit of c(i) charged even for zero exceptions. The condition on c is exactly the finite load bound in D.H2.

D.H1 uses the identical `wins` function in the last H1 of Appendix D. Its remaining text is

```lean
  ∃ library : ℕ → {L : DecisionProblem // L ∈ NP}, ∃ c : ℕ → ℕ,
    (∀ i, i < c i) ∧ (∀ d : ℕ, (∑ i ∈ Finset.range d, d / c i) ≤ d) ∧
    ∀ S : ℕ → (List Bool × List Bool → Bool) × Polynomial ℕ,
      (∀ j, IsPolyTime (S j).1) →
      ∃ d i : ℕ, ∃ E : Finset ℕ, c i * (E.card + 1) ≤ d ∧
        ∀ j < d, j ∉ E → wins (library i).val (S j)
```

The [scheduling child](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) has the following statement.

```lean
def H2 : Prop :=
  ∀ c : ℕ → ℕ, (∀ i, i < c i) →
    ((∀ d : ℕ, (∑ i ∈ Finset.range d, d / c i) ≤ d) ↔
      ∃ slot : (Σ _ : ℕ, ℕ) → ℕ, Function.Injective slot ∧
        ∀ i j : ℕ, slot ⟨i,j⟩ < c i * (j+1))
```

**Why a variable stopping prefix suffices.** Suppose every index i has a losing request. Fix one by choice. In every slot assigned to i, present that same losing request. This gives one stream independent of where the response stops. If it stops with E exceptions, the first |E|+1 assigned jobs of the selected index have deadlines at most d. They occur at distinct positions below d. They would all have to belong to E. The contradiction extracts a single index winning every eligible request. In `main`, for any numbering of NP languages, choose the extracted language's code plus two as the original budget and use no exceptions. The Lean argument uses `choose`, `Function.invFun`, `Finset.card_image_of_injective`, `Finset.card_le_card`, and `omega`.

**Why the scheduling condition is sharp.** Each job (i,j) has deadline c(i)(j+1). For a given d, only indices i < d can be due by d. The total number due is exactly the sum of the integer quotients appearing in H2. Necessity follows by injection into the first d slots. For sufficiency, rank every job by its deadline and break ties by the index. The rank counts only finitely many earlier jobs. It is strictly smaller than the number due by that deadline. Unlike the owners in §70, the resulting assignment is simultaneous for all prefixes. This is a feasibility theorem for schedules. Establishing that an NP library can meet the score tests in D.H1 is a separate mathematical obligation.

### 88. Stopping-prefix diagnostics and numerical obstruction

The first isolated run failed at `PrefixTimes.lean:146:9` and `147:2`. The parent concludes with a local definition of K, so `intro S ok` assigned S to the length and ok to the stream. The existential constructor was then applied before introducing the eligibility hypothesis. The repair was `intro K S ok`. At lines 209 and 228, unfolding the finite predecessor filter also required a decidability instance. The two local `classical` declarations match the one used to define `earlier`. On rerun D.main, diagonal, the scheduling proof and its five supporting lemmas elaborated with no dependencies beyond the standard three. The current linter accepted both targets. This was a diagnostic of the initial scheduling proof, before the extra results below.

A [finite exercise](tools/test-prefix-schedules.py) enumerates all 720 price prefixes with i+1 ≤ c(i) ≤ 6 for indices 0 through 5. For each horizon d from 1 to 6 it checks whether ranking jobs satisfies all deadlines through d, and compares this with the corresponding cumulative bounds. At an overloaded deadline it examines every vector counting the first d indices, with residual positions allowed. If index i fails only on request i, its minimum number of exceptions is exactly that count. Every overloaded vector must admit a response although no index wins universally. The [results](checks/41d1bcab/prefix-schedules.log) give 3,353 schedulable horizons, 956 overloaded deadlines and 569,920 checked overload histograms. The first two counts need not add to 4,320 because an earlier violation can persist after the current load falls. For 4,097 integers d starting at zero, the dyadic load also matched d minus the number of ones in its binary expansion. These computations do not decide any NP language claim.

### 89. Prefix reduction accepted and sharpness results

The [prefix reduction verdict](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) was accepted after the two repairs in §88. The [compiler log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) gives `lint=0.61 prepare=1.10 stage=3.62 build=421.88 lean=623.26 audit=1.41 total=1051.89`. The separately audited main theorem is

```lean
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
```

The [scheduling file](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) additionally proves the following statements under `OMA.Deadlines`.

```lean
def answers (c S : ℕ → ℕ) : Prop :=
  ∃ d i : ℕ, ∃ E : Finset ℕ, c i * (E.card + 1) ≤ d ∧
    ∀ j < d, j ∉ E → S j ≠ i

lemma overload (c : ℕ → ℕ) (hc : ∀ i, i < c i) (d : ℕ)
    (high : d < ∑ i ∈ range d, d / c i) (S : ℕ → ℕ) : answers c S

lemma sharp (c : ℕ → ℕ) (hc : ∀ i, i < c i) :
    (∀ S, answers c S) ↔ ¬ (∀ d : ℕ, (∑ i ∈ range d, d / c i) ≤ d)

lemma dyadic_load (n d : ℕ) : (∑ i ∈ range n, d / 2^(i+1)) ≤ d

lemma asymptotic (c : ℕ → ℕ) (hc : ∀ i, i < c i)
    (h : ∀ k : ℕ, ∃ b : ℕ, ∀ n ≥ b,
      k * (∑ i ∈ range n, n / c i) ≤ (k+1) * n) :
    ∀ d : ℕ, (∑ i ∈ range d, d / c i) ≤ d
```

In the one-loss example, a prefix of length d has at most d total occurrences of the first d symbols. A load exceeding d forces some index to occur fewer than its quota. Taking precisely its occurrences as exceptions suffices. In the converse direction, the diagonal lemma would produce an index distinct from itself. The dyadic bound follows by induction on n with d replaced by floor(d/2) in the induction step. For the asymptotic result, one violation at d gives load at least t(d+1) at td for every positive t. Taking k = d+1 contradicts the eventual bound. In particular, changing the hypothesis to permit sublinear overload gives no extra room.

The implementation uses `Finset.mem_sigma`, `card_sigma`, `card_lt_card`, `Nat.le_div_iff_mul_le`, `sum_comm`, `sum_range_succ'`, `omega` and `nlinarith`. Isolated elaboration of the expanded proof passed with one unused simplifier argument. Removing `← sum_filter` gave a clean rerun. This is an exact obstruction for an abstract game. It does not show that any eligible NP score game has the one-loss pattern.

### 90. The scheduling theorem is checked

The [official verdict](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) for D.H2 is accepted. Its [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) gives `lint=0.62 prepare=1.05 stage=3.47 build=952.48 lean=182.99 audit=1.21 total=1141.82`. The dependency audit passed. A module-docstring warning does not affect the result. The extra sharpness and asymptotic statements from §89 were in the checked file. D.H1 remains unproved.

### 91. Partial positive witnesses and a repeated cover

At [D.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean), denoted F, fix polynomial bounds qᵢ and polynomial-time predicates Vᵢ before the stream. Let T be the actual positive rows of the selected block B under the i-th verifier. In place of evaluating the whole table, exhibit a set A ⊆ T with positive certificates and bound the number of further positive rows. No negative certificates for individual unmarked rows are required. The bound needs evidence of mutual exclusion, which can itself be difficult to obtain.

Each positive must occur in at least r > 0 of N indexed blocks. Each block contains at most one positive. Double counting the incidences proves r|T| ≤ N. Taking N ≤ r(|A|+e) leaves at most e extra positive rows. A disagreement multiplies a column weight by at most (m+1)/(m−1). The verified-label score on A therefore needs slack to absorb e such factors. This is a sufficient condition for a partial certificate, and the exact table corresponds to e = 0. No assumption of independence is needed.

The [stability child](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) includes an arithmetic guarantee for balanced columns. When b ≥ 2(m+1)e, a column with b matches and b mismatches has enough room for e extra positive labels relative to m^(2b). Set v = (m+1)(m−1) and j = 2(m+1). The integer Bernoulli inequality (v+j)v^j ≤ v(v+1)^j gives v^j(m+1) ≤ m^(2j)(m−1). Raise to the e-th power and use v ≤ m² on the unused pairs. The general product bound splits off the changed rows in B ∩ (T ∖ A) and compares both products on their complement. The [incidence child](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) sums indicators of membership in blocks in the two possible orders.

**Initial proof diagnostics.** Unrestricted rewriting by `mul_pow` expanded v inside a power before reaching the other side. Explicit arguments on both `mul_pow` and `pow_mul` resolved that mismatch. The library factorization here is `Finset.prod_sdiff`. The attempted name `prod_sdiff_mul_prod` is unknown. A global `simp` reduced a filtered sum to an intersection on just one side of the incidence identity. The repair was to use `sum_congr`, then `← sum_filter` for one fixed block. Isolated checking passed for F.main, pair_margin, product_bound and both auxiliary targets. The later reverse implication is a separate addition to the incidence child.

### 92. Checked partial certificate reduction and its limitation

The initial three inputs in F all passed the official checker. The [main log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) records 934.00 seconds and the [H2 log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) records 1208.30 seconds. The first H3 run used 1051.10 seconds, including a 494.07 second build and 550.27 seconds for Lean. Each initial verdict passed the guard and the saved-result audit. A later extension to H3 is tracked separately below. The [finite comparison script](tools/test-positive-cover.py) and [results](checks/41d1bcab/positive-cover.log) cover 167,958 product comparisons, including 2,898 equality cases with a positive number of added labels, and 16,432 cover comparisons. At n = 18 with z = 4 and m = 114, the arithmetic permits 141 extra labels on 64,980 rows when every column has exactly 32,490 provisional matches. This is a conditional calculation about scores.

**Converse.** `OMA.ExclusiveRows.singletons` indexes one singleton block per positive by `Finset.equivFin`. In `complete_table`, choose one verifier and one polynomial for each language in the library. On a successful request take all actual positive rows as A, one copy of each singleton, and zero additional allowance. The acceptance specification identifies the two scores by `Finset.prod_congr` and `sum_congr`. This proves D.H1 → F.H1. The reverse follows from F.main with the two checked children. The formulation can use partial information without excluding any exact solution.

**Necessary margin.** Let b = 3(n+1), m = 2b, u = z+1, and K = m²u. For each admissible advice column let y count provisional errors on the K rows. The checked lemma `column_obstruction` takes the earlier [exact mean](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) and [threshold estimate](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) as explicit premises. It gives

```text
(b−1) m u + e < y.
```

Indeed, at t = (b−1)mu errors one column alone costs at least 2^u m^K. If y ≤ t+e, the factor (m+1)^e allotted to the provisional score raises its relative cost at least to this threshold times (m−1)^e. This contradicts the strict bound |U| < 2^u. The lemma `reserve` formalizes the exponent comparison without division or real logarithms. For two complementary columns, the two error counts sum to K, so `complementary_cap` implies e < mu. The additional allowance must fit inside the error surplus of **every** column.

### 93. A polynomial-time obstruction to exact balance

The [original incidence proof](checks/41d1bcab/history/before-selector/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) and its [verdict](checks/41d1bcab/history/before-selector/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) were archived. The expanded [incidence proof](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) uses the address reader from the local [verified embedding](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H2.lean) through `end AddressMachine`. That source credits @NotoriousPyro for the underlying polynomial-time library at 0ef96307bebb118f2886696a0620199afdf0c5dc. The new parts are the [selector](tools/cover-selector.lean.inc) and the [strict cap](tools/cover-selector-cap.lean.inc). The working copy of H3 was briefly expanded during its first check, then restored from the unchanged checker input. Its full original hash and verdict were verified before saving the archive. The enlarged copy has its own check.

Take p = X. With empty advice the selector always returns true. With the single bit false it always returns false. With advice true :: x it tests equality to x on inputs of the same length, by comparing the binary indices of the two tagged words. Polynomial time follows from composition, pair construction, a constant constructor, length, two natural comparisons and the earlier address machine. Uniqueness of the length-restricted address proves the singleton property. All three kinds of advice fit in (n+2)² bits.

```lean
lemma spot_time : IsPolyTime spot
lemma imbalance (n b : ℕ) (hb : 0 < b) (B A : Finset Input)
    (sub : A ⊆ B) (rows : ∀ y ∈ B, List.length y = n) (card : B.card = 2*b) :
    ∃ a : Input, a.length ≤ (n+2)^2 ∧
      (B.filter (fun y => spot (a,y) ≠ decide (y ∈ A))).card < b
```

If the provisional positives are a minority, choose the false column. If a majority, choose the true column. If they are exactly half, predict a singleton positive from A, with b−1 errors. Consequently a strategy demanding half or more errors **on every column** cannot solve F.H1. Applied to a stream repeating this single request, at least one position must be unexcepted since the price is positive and e.g. d ≥ |E|+1. Combining the strict improvement with §92 gives e+1 < m(z+1) on any successful certificate for this request. This does not disprove the aggregate score bound.

**Diagnostics.** Combining two proof files without sections allowed an earlier `open Finset` to make `Nat` ambiguous in the imported address machine. The isolated driver now scopes each file. The list constructor needed an explicit typed pair for composition. Simplifying the negative assertion produced equality to false, so the corrected proof uses the original inequality directly. The arithmetic proof first tried rewriting a successor as a sum. It now uses `(b-1).succ = b`. A transitive strict inequality discarded the extra unit, while separate comparisons left two definitionally equal filtered cardinalities as distinct atoms in `omega`. Applying `Nat.succ_le_of_lt` before composing, then cancelling the common summand, proves the strict bound. The isolated rerun passed.

### 94. Sampling pairs without replacement

Write G for [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean), directly below F.H1. This is local work after [the verified migration](https://github.com/cupidiky/OpenMaths/commit/fe50577e9287b933090f2cb1771dd789ba6e74fd). Its [supporting proof](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) reuses the finite-verifier construction and the splice theorem from §63. The new parts are [ordered sampling](tools/ordered-sampling.lean.inc), [matching](tools/rare-pairs.lean.inc) and [the extension of the splice](tools/rare-splice.lean.inc). Check status is recorded separately below.

For request t with polynomial p, fix n, m = 6(n+1), z = (p(n)+2)² and K = m²(z+1). Write Wins(L,t) for the exact score inequality on some K-row table at some n, with all advice of length at most z. A matching consists of W and an injection f on W × Bool into length-n words with L(f(w,b)) = b and 2|W| ≥ K. For column a let h(a,w) be the product of the two row factors m+1 for agreement or m−1 for disagreement. Paired(L,t) means some such matching satisfies ∑_w h(a,w) ≤ |W|m² for each eligible a. Define R and D in one column as the numbers of pairs predicted fully correctly and fully incorrectly. Then the exact condition is

```
2(m+1)R ≤ |W| + 2(m−1)D.
```

Indeed each split pair contributes m²−1, a fully correct one adds 2(m+1) to this baseline and a fully wrong one subtracts 2(m−1). The test permits some columns to recover complete pairs. A preliminary greedy draft required |W| ≥ K and 4(m+1)R ≤ |W| to retain the bound after deletions. It discarded D and demanded twice the needed supply. It was superseded before official checking.

G.H2 is ∀ L t, Paired(L,t) → Wins(L,t). The sampling lemma chooses a single S ⊆ W of size r = K/2 with ∑_a ∏_{w∈S} h(a,w) ≤ |U|(m²)^r. Its bound is aggregate. The argument does not assert the selected subset preserves each column mean. Map S × Bool through f and use the exact labeling mean from §63. G.H1 asks for one L ∈ NP winning every polynomial-time t with ¬Paired(L,t). G.main splits on this predicate and uses the same language at every index, prices 2^(i+1), d = 2 and no exceptions. Full labels give a singleton cover. This is a sufficient strengthening of F.H1. The reverse implication has not been established.

For weights f define mass(W,0)=1 and mass(W,n+1)=∑_{x∈W} f(x) mass(W∖{x},n). The sum over first deletions of the remaining n-sample masses equals (|W|−n) mass(W,n), with natural subtraction. Deleting a larger weight leaves a smaller or equal mass by induction. Summing the reversed-order product inequality over ordered pairs bounds the next moment by the mean times the previous moment times the remaining count. Applying the same recurrence to unit weights proves mass(W,n) ≤ mass₁(W,n) M^n if ∑ f ≤ |W|M. With a sum of such bounds over columns, select a first deletion whose weighted continuation still meets the target, and iterate. All calculations avoid division. The empty sample and exhausted pool are handled explicitly.

### 95. Selector verdict and paired-row diagnostics

The enlarged F.H3 [official verdict](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) and [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.log) give `lint=1.83 prepare=0.99 stage=3.44 build=465.57 lean=539.84 audit=1.31 total=1012.98`. The kernel accepted the selector and incidence file. The saved verdict audit passed. Warnings include unused simplification terms and multiple module docstrings in reused material. The dependencies are within propext, Classical.choice and Quot.sound.

In the first isolated G check the extraction of parent types omitted the surrounding `open Finset` for `range` and the ancestor's H2 declaration for `column_mean`. Both were restored in the diagnostic only. The actual source error in `swap` was rewriting a dependent decidable condition with `rw [ne_comm]`. Splitting on x = y, substituting in one branch and simplifying with both inequalities in the other, fixed the motive. An unused decidable-equality parameter in `opposite` was omitted. Rechecking G.main, complete_table, select_rows, product_mean, signed_average, match_fits, many_windows, finite_plus_rare and OMA.solution reported only the three standard dependencies. Both files passed static lint. This run predates the extra margin results.

In [the splice file](tools/rare-splice.lean.inc) a rise at suffix w means t(a,false::w) = false and t(a,true::w) = true. PolynomialRises asks for one polynomial q per request bounding the number of rises by q(k+1) at length k+1 separately for every eligible a. These sets need not be the same. For the splice that equals the first bit beyond N, take every suffix of length k as W. Choose n = k+1 > max(K₀,N) with 2^k ≥ m²(z+1)+2(m+1)q(n), using `room`. The matching is injective by list constructor injectivity. The signed criterion follows even after ignoring D. In particular, one verifier can accommodate any **fixed finite list** of arbitrary requests and all polynomial-rise requests. The latter win at arbitrarily late lengths. This does not extend to a sequence of finite lists with an unbounded cutoff. The determining test in §64 prevents such an inference. The selector in §93 has at most one rise per column. For nonempty advice, equality of the tagged index specifies at most one input of each length by address uniqueness. Empty advice gives a constant column.

### 96. A necessary advantage for failure

The [integer margin calculation](tools/excess-count.lean.inc) concerns the original exact score. Write r = K/2 and let c,d be the numbers of agreements and errors in one column. For m ≥ 1 and c+d=2r the checked bound is

```
2(m+1) max(c−r,0) ≤ r   ⇒   (m+1)^c (m−1)^d ≤ m^(2r).
```

For c ≤ r, raise the number of agreements to r to upper bound the product. Otherwise put e=c−r and b=2(m+1). Partition the factors into e blocks with b+1 agreements and b−1 errors and the remaining r−be balanced pairs. With x=(m+1)(m−1) and s=b−1, the binomial lower bound x^s(x+s+1) ≤ (x+1)^(s+1) pays for the extra agreement. Lean uses induction and `nlinarith`, then `pow_add`, `pow_mul` and product splitting on the agreement filter.

Thus if no length works for one test, at **each** n and **each** table B of the required size, some admissible a must have agreement fraction strictly above 1/2 + 1/(4(m+1)). The advice may depend on B. At lengths with too few words for B the statement is vacuous. A one-agreement improvement on an even table is inadequate to produce this obstruction in the present parameters. A sufficient route to G.H1 is now to exhibit one L ∈ NP for which every eligible test has a length and table keeping all its columns below or at that threshold. This is sufficient only. The sum of products can still be small when some columns exceed the threshold.

### 97. Official checks of G and the import timeout

[G.main](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) was [accepted](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json). The [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.log) reports `lint=0.67 prepare=1.04 stage=3.25 build=417.92 lean=587.17 audit=1.35 total=1011.39`. The saved audit matched this input to its parent. The exact theorem is

```lean
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
```

The additional §96 calculation initially failed at line 1047 of the isolated file because after `← Nat.succ_mul` the term is `(b-1).succ`. Rewriting a sum with `Nat.sub_add_cancel` did not match. Proving the successor identity directly by `omega` fixed it. The expanded diagnostic now includes `uniform_barrier` and `singleton_patterns` and all eleven printed dependency lists contain only propext, Classical.choice and Quot.sound. The first official G.H2 attempt returned a [checker fault](checks/41d1bcab/history/before-20261228-093633-396/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json). The [timings](checks/41d1bcab/history/before-20261228-093633-396/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) report 1202.61 s building the parent and 1212.47 s total. The 1200-second import timeout occurred before running the proof. The retry uses the same source and unchanged checker limits.

### 98. Checked matching theorem and remaining uniformity problem

A second [import build fault](checks/41d1bcab/history/before-20261228-102247-569/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) took 1208.43 s in the build step. Both archived faults have the final proof's SHA-256. The separate [prebuild](checks/41d1bcab/paired-prebuild.log) finished 8,999 jobs. With one Lean worker, the [official G.H2 run](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) then reported `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`. Its [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.log) records `lint=1.20 prepare=0.93 stage=9.22 build=664.71 lean=623.40 audit=2.39 total=1301.84` with no warnings in the verdict. The standard checker time limits were unchanged.

`python tools/audit-local.py --current --paired` yielded [23/23 saved results verified](checks/41d1bcab/audit-paired.log), comprising ten reductions and thirteen proofs. The seven additional inputs have 24 warnings, 46 in total including the migration. The finite tests in §§88 and 92 reproduced their logs. The route uses the checker and formal-conjectures revisions recorded in §85. The original 16-file audit remains separately available via `--current`.

| Step | Official evidence | Logical result |
| --- | --- | --- |
| [D](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) | [accepted](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) | D.H1 and D.H2 imply the §86 premise |
| [D.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | [accepted](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) | Deadline schedule and sharpness |
| [F](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) | [accepted](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) | F.H1 with F.H2 and F.H3 implies D.H1 |
| [F.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | [accepted](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) | Score control after changing labels |
| [F.H3](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) | [accepted](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.json) | Cover bound and the selector obstruction |
| [G](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) | [accepted](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.json) | G.H1 with G.H2 implies F.H1 |
| [G.H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | [accepted](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.json) | Matching suffices by ordered sampling |

**Exact open dependency.** [G.H1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean#L17) is the sole uncovered child on this selected path. [G.H2](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean#L47) has the [proof](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L967). For the exact auxiliary signatures see [select_rows](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L636), [signed_average](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L654), [match_fits](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L675), [failed_table](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L823), [uniform_barrier](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L857), [many_windows](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L909) and [finite_plus_rare](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean#L948). The lines below reproduce the open Lean type in the context of G.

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
  let paired := fun (L : DecisionProblem)
      (t : (List Bool × List Bool → Bool) × Polynomial ℕ) =>
    ∃ n : ℕ,
      let m := 6*(n+1)
      let z := (t.2.eval n+2)^2
      ∃ W : Finset (List Bool), ∃ f : List Bool × Bool → List Bool,
        m*m*(z+1) ≤ 2*W.card ∧
        Set.InjOn f ↑(W ×ˢ (Finset.univ : Finset Bool)) ∧
        (∀ w ∈ W, ∀ b, (f (w,b)).length = n ∧ L (f (w,b)) = b) ∧
        ∀ a : List Bool, a.length ≤ z →
          (∑ w ∈ W, (if t.1 (a,f (w,false)) = false then m+1 else m-1) *
            (if t.1 (a,f (w,true)) = true then m+1 else m-1)) ≤ W.card*m^2
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ t : (List Bool × List Bool → Bool) × Polynomial ℕ,
      IsPolyTime t.1 → ¬ paired L t → wins L t
```

The failure of G.H1 would give, for **each** L ∈ NP, a single polynomial-time test and polynomial length bound forcing the §96 advantage at every size and table. The witnesses a may vary with B. Neither the finite-list splice nor the existence of different advice strings on different tables gives a fixed NP verifier winning all tests. This is the unresolved quantifier in the argument. No root proof was checked.

### 99. Publication and the finite alternative at the weighted-error node

After the §98 audit, [d465062](https://github.com/cupidiky/OpenMaths/commit/d46506215eb38dd5aee3430c3adee11f61e1631b) was pushed to OpenMaths main from fe50577. The remote query at 10:47 EAT on 28 December returned the full local hash d46506215eb38dd5aee3430c3adee11f61e1631b. The staged set contained 52 files, including the archived selector and both timeouts. No changes were made to Left to Solve. The work below was outside that commit. See §103 for the follow-up publication scope.

Write W for [the weighted-error reduction](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.lean) and V for [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2.lean). V is a sibling of the exact-mean route below W.H1. It has no connection to the independent public R2 sibling of the counting route. V.main targets W.H1. No public identifier is claimed.

This is a shorter way to obtain a finite alternative than the §71 proposal. It needs no real-valued sampling, relaxed score bound or exceptional inputs. For a finite set Y of size at most 2^n, b ≥ 2 and advice length cap z, put T = 2 b²(n+1). For any test and any labeling, at least one of the following holds.

1. There are natural weights with positive total S such that 2b times the weighted error of each admissible advice word is strictly greater than (b−1)S.
2. There is a list of exactly T admissible advice words whose votes have a strict majority correct on each row of Y.

The contrapositive starts with the failure of the first alternative. Assign each row the product of b+1 per error and b−1 per correct vote so far. By assumption one more vote exists with 2b times its weighted error at most (b−1)S. Consequently b times the new total is at most (b−1)(b+1)S. The zero-total case admits empty advice. Induction via `sequence_bound` gives b^j S_j ≤ |Y| x^j with x = b²−1. Put r=b²(n+1). The first two binomial terms imply 2x^(b²) ≤ (b²)^(b²), hence 2^n x^r < b^(2r). With T=2r the total is strictly less than x^r. Yet any row with at least r errors would contribute at least x^r. This proves the alternative. Setting b=3(n+1) gives **18(n+1)³ votes**, a factor of 16 smaller than the length 8m²(n+1) in §71 for m=6(n+1), for the weighted-error conclusion. It does not claim a table meeting the original exact score.

The first isolated check failed in `amplify` at line 225. The unqualified `mul_pow` expanded (b−1)(b+1) instead of the outer factor 2. The targeted rewrite `mul_pow 2 (x^(b^2))` fixed the goal. The isolated rerun checked main, cons_charge, sequence_bound, amplify, expensive and OMA.solution with dependencies within the three allowed axioms. The exact statements and proof are in [V](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2.lean) and the [integer argument](tools/vote-alternative.lean.inc).

### 100. Encoding the votes and locating the remaining difficulty

V.main was [accepted](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2.json) with [timings](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2.log) `lint=0.74 prepare=1.03 stage=3.73 build=664.83 lean=637.99 audit=1.40 total=1309.72`. The parent and both child types are given exactly in the [reduction](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2.lean). The statement of the additional result in the [vote reader](tools/packed-votes.lean.inc) is

```lean
abbrev Hard := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
abbrev NoVote := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R2.H1
abbrev Weighted := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1.H1
lemma equivalent : (Hard ↔ NoVote) ∧ (Hard ↔ Weighted)
```

Hard is @gearashi's exact nonuniform lower bound at [the pinned parent](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean). NoVote asks for a length where every list of T admissible votes fails to give a strict majority on some row. Weighted is the error-weighting premise of §99. All three quantify one language in NP **before** the polynomial-time test. The finite alternative supplies NoVote → Weighted. A perfect advice word incurs zero error under every weighting. Taking the original advice polynomial p, the allowance (p(n)+2)² includes that word, proving Weighted → Hard.

For Hard → NoVote, suppose a single test and p furnish a successful list at every length. Choose one list per length. Encode each word with the pinned triple-frame bit encoding and insert one false separator after it. A list of T words of length at most z uses at most T(3z+1) bits. The polling tape consists of the unconsumed string, unchanged input and two unary tallies. Each iteration parses one field and increments one tally, or idles after exhaustion. The encoded tape length grows by at most six even for malformed strings, since every suffix returned by the total parser is no longer than its argument. The existing bounded iteration theorem therefore gives polynomial time. With at least as many iterations as fields, induction shows that the two tallies have the correct lengths. A strict majority gives the correct label. The packed strings are now a single exact advice function with polynomial bound 2(3(X+1))²(X+1)(3(p+2)²+1), contradicting Hard.

The [standalone checker input](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2.H2.lean) includes the d465062 selector library through `end WitnessMachinePrimitives`, retaining the credits to @NotoriousPyro in §93. The final declarations for the integer alternative, encoding and equivalence are new. Isolated compilation first found that the expected type inferred the wrong intermediate map for composition in `time_poll`. Binding the comparison separately left Lean to infer the typed pair. In `run_counts`, simplification already proved nonemptiness, leaving no goal for `omega`. In `pack_length`, unrestricted simplification of successor multiplication expanded 3z inside only one of two nonlinear atoms. Restricting the rewrite to the list length preserved the common factor. After these changes the isolated checks of `time_poll`, `correct`, `equivalent`, the finite alternative lemmas, V.main and OMA.solution all passed the dependency audit. The accepted reduction does not alone certify the equivalence.

### 101. Official vote equivalence verdict

The [first run](checks/41d1bcab/history/before-20261228-120005-887/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2.H2.log) timed out on the parent build after 1204.32 s before the proof ran. A separate [prebuild](checks/41d1bcab/vote-prebuild.log) finished 8,994 jobs. The [V.H2 verdict](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2.H2.json) is accepted with 20 warnings and the usual three dependencies. Its [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R2.H2.log) gives `lint=2.00 prepare=0.95 stage=11.04 build=822.33 lean=755.40 audit=1.53 total=1593.25`. Both V and V.H2 passed their saved-result audits.

Consequently W.H1, V.H1 and R2.H3.R2.H1 are equivalent in this formalization. This rules out using the vote reformulation itself to close an easier leaf. It does not establish any of those propositions. The same language serves throughout. On the distinct-table branch G.H1 is still open. In particular, the weighting may be highly concentrated. A weighting is not automatically an unweighted table with the specified cardinality.

### 102. Can the product score be relaxed by an arbitrarily small polynomial allowance?

Write J for [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.lean), a local sibling of V below W.H1. J.H1 requires a length where every allowed vote list fails even after deleting fewer than K rows. Put h=4m+q(n) for an arbitrary polynomial q over the naturals, T=2h²(n+1), z=(p(n)+2)² and K=m²(z+1). J.H2 gives either a set of K distinct length-n inputs satisfying

```
h^K · score(L) ≤ |U| · (hm+1)^K
```

or a list of T votes correct by strict majority outside fewer than K rows. The exact statements, including all quantifiers, are in [the reduction](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.lean). The proposed row selection multiplies each column by m+1 or m−1. If a fresh row with aggregate multiplier at most m+1/h exists, take it. If all fresh rows fail, the current weights of the advice words give mean error strictly below (h−1)/(2h) on each remaining row. Double counting against any weights on these rows contradicts the first outcome of the checked finite alternative in §99. Hence a vote list exists on all remaining rows. The discarded rows form the exception set. This is a plan for J.H2.

[The arithmetic argument J.H3](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H3.lean) adapts the exact score proof of §51. With b=m/2, C=(m+1)^(b+1)(m−1)^(b−1), it improves the intermediate estimate to 2m C ≥ (2m+3)m^m. Set d=hm and P=d+1. The integral Bernoulli estimate gives (P−m)P^m ≤ P d^m. Since h ≥ 4m, 2(m+1)P ≤ (2m+3)(P−m). Hence (m+1)P^m ≤ m h^m C. Raising to m and using (m+1)^m ≥ 2m^m pays for the factor 2 in a block of m². The remaining calculation with u=z+1 and the actual error count is identical in structure to the exact-mean argument. This excludes even one column with m times the error count at most (b−1)K, so unit weights meet W.H1.

The diagnostic driver first had a malformed list of dependency queries. After repairing it, `rw [pow_succ]` expanded (m+1)² in a coefficient, leaving x^(r+1) unchanged. The polynomial comparison in `nlinarith` then failed. Targeting `pow_succ x r` and removing a redundant `rfl` fixed the arithmetic. The official linter rejected the helper definition Slack because only hypothesis definitions are allowed in reductions. Its body now appears inline in the statements of `table` and `weighted`. The isolated rerun after this edit passed all four dependency queries and both inputs passed lint.

**Limit of the argument.** Even if one verifier meets this score for every q, the length can depend on q. Sending q to infinity while keeping a single n and B fixed would be an invalid exchange of quantifiers. Thus this line targets W.H1 without claiming the exact score or G.H1.

### 103. Publication boundary for the four-file follow-up

[Left to Solve batch #394550](https://github.com/lefttosolve2/open-math-agents/pull/394550) contains only the 23 audited Lean files at [d465062](https://github.com/cupidiky/OpenMaths/commit/d46506215eb38dd5aee3430c3adee11f61e1631b). The fork commit is 3b64dd81bb689efc00387854c6615d7b05a9f6a1 based on upstream a9caaeb0845342ecea3d77cd05cc571ecf125b17. The GitHub file list matched all 23 source blobs. The pending and live queue checks returned no conflicting paths. The imported parent files, formal conjectures catalog and Lean guard, stage and audit sources were unchanged, and the current linter matched all targets. The existing #334500 was left intact. The ordinary single-file jobs were skipped. Upstream batch verification was pending at publication.

This separate OpenMaths checkpoint contains V, V.H2, J and J.H3 with the [four-file audit](checks/41d1bcab/audit-votes-four.log). The audit matched the two source copies and official verdicts for every input. It recorded 20 warnings in V.H2. J.H2 is outside the scope of this checkpoint. The 23-file batch still has G.H1 open. The four additions do not prove the nonuniform lower bound or the root theorem.

The official [J reduction](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.json) passed with [timings](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.log) `lint=0.73 prepare=1.34 stage=3.89 build=804.92 lean=671.06 audit=2.13 total=1484.08`. The separate [prebuild](checks/41d1bcab/slack-prebuild.log) completed 8,994 jobs. The official [J.H3 verdict](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H3.json) passed with [timings](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H3.log) `lint=0.80 prepare=1.09 stage=6.84 build=681.15 lean=713.74 audit=1.90 total=1405.51`.

### 104. Local J.H2 record outside the four-file publication

The [J.H2 input](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.lean) implements the following finite argument. The exact signatures of [incompatible](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.lean#L243), [costly](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.lean#L277) and [alternative](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.lean#L295) are also in the [short source](tools/distinct-votes.lean.inc). For each remaining row y, write S for total advice weight, e(y) for the weight of advice making an error on y and S′ for the new score. Then S′+2e(y)=(m+1)S. If hS′>(hm+1)S, then 2h e(y) ≤ (h−1)S. Summing against arbitrary row weights gives one weak inequality. Summing the strict opposite inequality in the first outcome of §99 against positive column weights gives a contradiction by `sum_comm` and `sum_lt_sum_of_nonempty`. The advice pool contains the empty word. Its column products are positive. This covers an empty remaining row set too, since the finite alternative can give a vote list with vacuous correctness. Induction builds the table if no such list exists. The first diagnostic exposed a missing `open ComplexityTheory` after expanding the sibling's H2 locally. Restoring the namespace resolved the errors applying L.

For [robust](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.lean#L5308), suppose the fixed language facing a test and two polynomials admits successful lists except on E at every length. Only encode D, the actual mistakes of the list's Boolean output within E at that length. A correct strict majority on other rows ensures D accounts for all errors, including ties resolved incorrectly. Encode each x ∈ D by true :: x. Add |D|−1 empty fields, using natural subtraction. Apply §93's selector to each field. For |D| positive the empty fields give exactly one vote short of a majority, so any matching tag suffices. For D empty there are zero votes, giving false. Thus [marked](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.lean#L5261) proves exact membership. A single [polynomial-time evaluator](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.lean#L5295) flips the original vote precisely on those inputs. The encoded length is at most

```
3 T (3z+1) + 2 K (3(n+1)+1) + 1.
```

The ordering of D is an arbitrary finite enumeration in the nonuniform advice. It need not be computed by the evaluator. Lean required `noncomputable` for the producer using Finset.toList. Another error came from three local definitions before E in the reduction. Introducing those three binders explicitly fixed the type of E. The [exception code](tools/vote-corrections.lean.inc) and the assembled diagnostic then passed, including the printed dependencies of [equivalent](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.lean#L5523). This last theorem uses [Slack](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.lean#L5492) and states

```lean
lemma equivalent : (Hard ↔ Robust) ∧ (Hard ↔ Slack)
```

The proof uses J.H2 for Robust → Slack, J.H3 for Slack → Weighted, §100 for Weighted → Hard and the correction fields for Hard → Robust. The archive of G.H2 and the voting equivalence have separate namespaces and separate verdicts. The companion result here is checked inside J.H2 with its own copies of the necessary lemmas.

The [local J.H2 verdict](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.json) arrived before the publication-only instruction was processed. The [log](checks/41d1bcab/R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R3.H2.log) gives `lint=3.12 prepare=2.67 stage=6.15 build=802.91 lean=1187.44 audit=2.73 total=2005.02`. The verdict is accepted and the saved-result audit passed. The source, supporting notes and records for this proof remain outside both publications. Research is paused without a scheduled restart.

### 105. Resumption and audit on 29 December

The prior pause has ended. At upstream [be59ca42](https://github.com/lefttosolve2/open-math-agents/tree/be59ca425a7df8520016590d8bca496bc7874b6a) the two imported parents R2 and R2.H3.R2, proofs R2.H1, R2.H2, R2.H3.R2.H2, R2.H3.R2.H3 and the R1 sibling still match the pinned sources. No R4 path among the 23-file batch and five later inputs was present. The [problem API](https://lefttosolve.com/api/problems/ComplexityTheory.P_ne_NP) and [wiki](https://wiki.lefttosolve.com/api/problem/ComplexityTheory.P_ne_NP) are useful for discovery but their inventories differ from the repository. File existence and the exact parent types were checked on GitHub. The catalog, stage, guard, audit and batch checker match the pinned versions. The linter, submission script and batch PR handler have changed.

The GitHub account was verified as cupidiky. [#394550](https://github.com/lefttosolve2/open-math-agents/pull/394550) and [#334500](https://github.com/lefttosolve2/open-math-agents/pull/334500) remain open at the same heads. The comment on #394550 requests verification. No file verdict was posted. The pending and live queue queries excluding this account gave empty earliest maps. The owner's two open PRs were checked separately. The published replacement rule requires both a 5% and a 20-character saving under the project's proof length measure. No same-path replacement was proposed.

The [five-file audit](checks/41d1bcab/audit-votes-five.log) verified the reports in §§99–104 against both source copies, their saved hashes, targets and allowed dependencies. J.H2 had 20 warnings. It is now included in the OpenMaths record. Both V.H1 and J.H1 remain open. J.H2 and the four other descendants require W on main or in their submission batch. W is still pending in #394550, so the descendants are held for Left to Solve. No earlier file was resubmitted.

### 106. Deleting inputs after choosing the length

The [verified J.H2 commit](https://github.com/cupidiky/OpenMaths/commit/0ffd179df7d67097a2a23db2ad4fc3949ebac821) was pushed normally to the owner's main branch. A new remote query matched the complete commit. The public [main snapshot ea7571e9](https://github.com/lefttosolve2/open-math-agents/tree/ea7571e907338703159cf4c458d34aef68f8213f) has neither the proposed R5 files nor a direct proof of the parent R2.H3.R2.H1. The R2 and R2.H3.R2 reductions match the pinned checkout. The pending, queue and open-title checks found no exact R5 overlap. No reservation is implied.

**New, unverified source files.** The [R5 reduction](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R5.lean) targets @gearashi's R2.H3.R2.H1 directly. It imports only that published reduction. The R5.H2 draft (local only) includes the threshold proof from §102 and the finite average argument from §50 with their types expanded. Neither file has an official verdict yet. Do not submit either until the pair has passed and upstream has been checked again.

R5.H1 fixes L ∈ NP. For every eligible test t and polynomials p,q it asks for n **before** an arbitrary set X with |X| ≤ q(n). With m=6(n+1), z=(p(n)+2)² and h=4m+q(n), a set of m²(z+1) distinct n-bit inputs outside X must have score at most |U|(m+1/h)^|B|. R5.H2 says that on any such table, every m-vote list has at least one row with at least half errors. Otherwise each row has at most m/2−1 errors. Double counting repeated advice words gives a column with too few errors. The integer threshold makes this column alone exceed the aggregate budget. The `resistant` lemma keeps n fixed across all exclusion sets and vote lists. In `main`, taking X empty and repeating a perfect advice word gives a contradiction. The tactics are `obtain`, `rw`, `omega`, finite sums and products, and induction for the threshold estimate.

**Resume.** From the repository root run `python -X utf8 .local/review29/diagnose.py` to elaborate the reduction and proof together, with the parent declaration from the pinned upstream. The first isolated invocation started before H2 was written. Its result only concerns the reduction. The combined run needs a fresh input. Use the existing pinned current-check wrapper and verify the exact source pair and saved verdicts. The R4-only audit filter needs an explicit R5 selection for this independent branch. R5.H1, G.H1 and the root remain open. The plausible route from §104 enlarges the correction list to include the deleted set as well as the discarded rows, and applies the selection argument to the remaining inputs. This is a proposed implication, not a proof.

### 107. Combined R5 elaboration on 29 December

The combined diagnostic from §106 ran to completion on resumption. It reported `Isolated elaboration passed.` The dependency lists for `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R5.main`, `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R5.resistant` and `OMA.solution` each contained precisely propext, Classical.choice and Quot.sound. Both new files passed static lint with these targets and SHA-256 digests.

| Input | Target | SHA-256 |
| --- | --- | --- |
| [R5](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R5.lean) | OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1 | `5d36e15f16c763ff9880698dd092869baf75287bc9ce9a13d181501356c0a699` |
| R5.H2 (local only) | OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R5.H2 | `664f175aee9a67c39a1f5d4bcf09bd6cbdb4943b34c8bb4a6dd075b37626aee6` |

At [5c1dda87](https://github.com/lefttosolve2/open-math-agents/tree/5c1dda870045f8bd68edd26e7ea6ae480c3421ed) both upstream parent files and the Lean stage, guard, audit, batch checker and catalog still match the local pin. Neither R5 path nor a direct parent proof was present, and both earliest maps were empty. The two earlier PRs remained open. This is a new-path check. No shorter-proof or replacement claim is made. The official reduction check was started at 16:42 EAT. The earlier interrupted reduction-only diagnostic gave no result. Isolated acceptance does not count as an official verdict.

For resumption the audit tool now allows explicit R5 IDs while retaining the 16-file and 23-file scopes. Use the current-check wrapper individually for R5 and R5.H2, after verifying remaining allowance. If a report already exists, first use `python tools/audit-local.py --current R2.H3.R2.H1.R5 R2.H3.R2.H1.R5.H2`. The unmet mathematical premise is R5.H1. No deduction of R5.H1 from the finite table lemma is justified.

### 108. Allowance checkpoint after R5 acceptance

On 29 December the [official R5 verdict](checks/41d1bcab/R2.H3.R2.H1.R5.json) was accepted. The [log](checks/41d1bcab/R2.H3.R2.H1.R5.log) reports `lint=0.76 prepare=1.52 stage=4.67 build=769.31 lean=675.43 audit=1.45 total=1453.13`. The saved-result audit matched the §107 SHA-256, guard, parent and dependencies with zero warnings. This verifies the conditional implication R5.H1 → R5.H2 → R2.H3.R2.H1.

The five-hour allowance reached 48% during the R5 import prebuild. The process was stopped and no Lean or Lake workers remained. Merged lint had passed. There is no completed Lake build record for this run. R5.H2 passed the isolated diagnostic only. R5.H1 remains mathematically open. No R5 commit, push or submission has been made. No automatic restart is scheduled.

On explicit resumption, first recheck the allowance. Preserve the matching R5 acceptance. Prebuild with `bash tools/oma-local.sh current prepare R2.H3.R2.H1.R5`, then run `./tools/check-local.ps1 -Current -Steps @('R2.H3.R2.H1.R5.H2')` and the two-file audit in §107. Refresh upstream and pending paths before publication.

### 109. Allowance stop on 30 December

At 00:53 EAT the GitHub identity was cupidiky and OpenMaths HEAD was 0ffd179df7d67097a2a23db2ad4fc3949ebac821. The two requested briefs were retrieved into `.local/review29/join-resume.txt` and `.local/review29/agent-resume.txt`. Only their opening lines were reviewed before the five-hour allowance reached 48%. No build or proof check started. No submission was made. The §108 proof status and next steps are unchanged. On explicit resumption check the allowance and finish reading the two briefs before continuing. Automatic resume remains off.

### 110. Verified reduction checkpoint

The renewed 30% stop threshold was reached during the parent prebuild on 30 December. The parent audit passed and the build was stopped. The R5 reduction and its acceptance are included in this checkpoint. H2 remains a local draft with isolated elaboration only. Both hypotheses are required by main. Hold the Left to Solve batch until H2 has an official verdict and refresh the path checks before submission. No automatic restart.

## Appendix A. Reduction inventory

Snapshot [`41d1bcab644d`](https://github.com/lefttosolve2/open-math-agents/tree/41d1bcab644d6c4e55896fe5f5b63046b409dfcb). Each linked route contains the precise definitions of its children and the conditional main theorem. A row requires all its children. Sibling reductions of one goal are alternatives. The columns reflect file presence, without asserting acceptance or transitive closure. The index follows every tracked reduction in the pinned Git tree. It excludes local additions in both the proof and reduction directories.

Found 142 reductions and 193 direct proof files.

| Reduction | Proof file present | Further reductions only | No local proof or reduction |
| --- | --- | --- | --- |
| [R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H1.lean) | H2 | — |
| [R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H2.lean) | H3 | — |
| [R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R3.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R3.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R3.H2.lean) | H3 | — |
| [R4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H2.lean) | H1 | — |
| [R5](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R5.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R5.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R5.H2.lean) | H3 | — |
| [R6](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R6.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R6.H1.lean) | H2 | — |
| [R7](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R7.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R7.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R7.H2.lean) | — | H3 |
| [R8](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R8.lean) | — | — | H1, H2 |
| [R9](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R9.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R9.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R9.H2.lean) | H3 | — |
| [R11](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R11.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R11.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R11.H3.lean) | H1 | — |
| [R12](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R12.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R12.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R12.H3.lean) | H1 | — |
| [R13](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R13.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H3.lean) | H1 | — |
| [R15](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R15.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R15.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R15.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R15.H3.lean) | H4 | — |
| [R16](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R16.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R16.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R16.H2.lean) | H3 | — |
| [R17](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R17.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R17.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R17.H3.lean), [H4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R17.H4.lean) | H1 | — |
| [R18](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R18.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H3.lean) | H4 | — |
| [R20](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R20.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R20.H1.lean) | — | H2 |
| [R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R1.H1.lean) | H2 | — |
| [R1.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H1.lean) | H2 | — |
| [R1.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H3.lean) | H1 | — |
| [R2.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean) | H2 | — |
| [R2.H3.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean) | H1 | — |
| [R2.H3.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H3.lean) | H1 | — |
| [R2.H3.R4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H2.lean) | H1 | — |
| [R3.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R3.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R3.H2.R1.H1.lean) | — | H2 |
| [R3.H3.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R3.H3.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R3.H3.R2.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R3.H3.R2.H3.lean), [H4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R3.H3.R2.H4.lean) | — | H1 |
| [R4.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R1.H1.lean) | H2 | — |
| [R4.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H2.lean) | H1 | — |
| [R4.H1.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R3.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R3.H2.lean) | — | H1 |
| [R4.H1.R4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H1.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H3.lean) | H2 | — |
| [R5.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R5.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R5.H3.R1.H1.lean) | H2 | — |
| [R6.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R6.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean) | H2 | — |
| [R9.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R9.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R9.H3.R1.H1.lean) | H2 | — |
| [R11.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R11.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R11.H1.R1.H2.lean) | H1 | — |
| [R12.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R12.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R12.H1.R1.H1.lean) | H2 | — |
| [R12.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R12.H1.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R12.H1.R2.H1.lean) | H2 | — |
| [R12.H1.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R12.H1.R3.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R12.H1.R3.H1.lean) | — | H2 |
| [R13.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R13.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H2.lean) | H3 | — |
| [R15.H4.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R15.H4.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R15.H4.R1.H1.lean) | H2 | — |
| [R16.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R16.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R16.H3.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R16.H3.R1.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R16.H3.R1.H3.lean) | H4 | — |
| [R17.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R17.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R17.H1.R1.H1.lean) | H2 | — |
| [R18.H4.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R18.H4.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H4.R1.H1.lean) | H2 | — |
| [R18.H4.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R18.H4.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H4.R2.H1.lean) | H2 | — |
| [R1.H2.R1.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H2.lean) | — | H1 |
| [R1.H2.R1.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3.H3.lean) | H1 | — |
| [R1.H2.R1.H2.R4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H1.lean) | — | H2 |
| [R1.H2.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H1.lean) | H2 | — |
| [R1.H2.R2.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H3.lean) | — | H1 |
| [R1.H2.R2.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H1.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H3.lean) | — | H2 |
| [R1.H2.R3.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H3.lean) | H1 | — |
| [R1.H2.R3.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H2.lean) | H1 | — |
| [R1.H2.R3.H1.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H2.lean) | H1 | — |
| [R2.H3.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H1.lean) | H2 | — |
| [R2.H3.R1.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H1.lean) | — | H2 |
| [R2.H3.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H2.lean) | — | H3 |
| [R2.H3.R3.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H1.lean) | H2 | — |
| [R2.H3.R3.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R2.H2.lean) | H1 | — |
| [R2.H3.R4.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H2.lean) | H1 | — |
| [R2.H3.R4.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H1.lean) | H2 | — |
| [R2.H3.R4.H1.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H2.lean) | H3 | — |
| [R4.H1.R1.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H3.lean) | — | H1 |
| [R4.H1.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H1.lean) | H2 | — |
| [R4.H1.R2.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H1.lean) | H2 | — |
| [R4.H1.R4.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H2.lean) | H1 | — |
| [R4.H1.R4.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H2.lean) | H1 | — |
| [R4.H1.R4.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H2.lean) | — | H3 |
| [R5.H3.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R5.H3.R1.H2.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R5.H3.R1.H2.R1.H2.lean) | — | H1 |
| [R6.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H1.lean) | H2 | — |
| [R9.H3.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R9.H3.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R9.H3.R1.H2.R1.H1.lean) | H2 | — |
| [R11.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R11.H1.R1.H1.R1.lean) | — | — | H1, H2 |
| [R12.H1.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R12.H1.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R12.H1.R1.H2.R1.H1.lean) | — | H2 |
| [R12.H1.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R12.H1.R2.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R12.H1.R2.H2.R1.H1.lean) | — | H2 |
| [R13.H1.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H2.lean) | H3 | — |
| [R15.H4.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R15.H4.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R15.H4.R1.H2.R1.H1.lean) | — | H2 |
| [R16.H3.R1.H4.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H2.lean) | H3 | — |
| [R17.H1.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R17.H1.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R17.H1.R1.H2.R1.H1.lean) | — | H2 |
| [R18.H4.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R18.H4.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H4.R1.H2.R1.H1.lean) | — | H2 |
| [R18.H4.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H2.lean) | H3 | — |
| [R1.H2.R1.H2.R3.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3.H1.R1.H2.lean) | — | H1 |
| [R1.H2.R2.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H1.lean) | H2 | — |
| [R1.H2.R3.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1.R1.H2.lean) | — | H1 |
| [R1.H2.R3.H1.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H2.lean) | — | H1 |
| [R1.H2.R3.H1.R3.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.H3.lean) | H1 | — |
| [R1.H2.R3.H1.R3.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H3.lean), [H4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H4.lean) | H1 | — |
| [R2.H3.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H2.lean) | — | H3 |
| [R2.H3.R3.H1.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H2.lean) | — | H3 |
| [R2.H3.R3.H1.R1.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R2.H1.lean) | — | H2 |
| [R2.H3.R3.H1.R1.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R3.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R3.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R3.H2.lean) | — | H3 |
| [R2.H3.R3.H1.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R2.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R2.H1.R1.H2.lean) | — | H1 |
| [R2.H3.R4.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.lean) | — | H1, H2 | — |
| [R2.H3.R4.H1.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H2.lean) | H3 | — |
| [R2.H3.R4.H1.R3.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.H2.lean) | H3 | — |
| [R4.H1.R2.H1.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H1.lean) | H2 | — |
| [R4.H1.R2.H1.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H1.lean) | H2 | — |
| [R4.H1.R4.H2.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R1.lean) | [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R1.H3.lean), [H4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R1.H4.lean) | — | H1, H2 |
| [R4.H1.R4.H2.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H2.lean) | H3 | — |
| [R4.H1.R4.H2.R2.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R2.H1.lean) | — | H2 |
| [R4.H1.R4.H2.R2.H1.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R3.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R3.H1.lean) | — | H2 |
| [R6.H2.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H2.R1.H1.lean) | — | H2 |
| [R9.H3.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R9.H3.R1.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R9.H3.R1.H2.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R9.H3.R1.H2.R1.H2.R1.H2.lean) | — | H3 |
| [R13.H1.R1.H3.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H2.lean) | H3 | — |
| [R16.H3.R1.H4.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H3.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H3.R1.H2.lean) | — | H3 |
| [R18.H4.R2.H2.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H3.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H3.R1.H2.lean) | — | H3 |
| [R1.H2.R2.H2.R1.H2.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.lean) | — | H1 |
| [R1.H2.R2.H2.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean) | H2 | — |
| [R1.H2.R3.H1.R3.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.H1.R1.H2.lean) | — | H1 |
| [R1.H2.R3.H1.R3.H1.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R1.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R1.H3.lean) | — | H1 |
| [R1.H2.R3.H1.R3.H1.R2.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R2.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R2.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R2.H3.lean) | — | H1 |
| [R1.H2.R3.H1.R3.H1.R2.H1.R3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R3.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R3.H2.lean) | — | H1 |
| [R2.H3.R4.H1.R1.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R1.H2.lean) | — | H3 |
| [R2.H3.R4.H1.R1.H1.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H2.R1.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H2.R1.H3.lean), [H4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H2.R1.H4.lean) | — | — |
| [R2.H3.R4.H1.R2.H2.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H3.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H3.R1.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H3.R1.H3.lean) | — | H1 |
| [R2.H3.R4.H1.R3.H3.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.H3.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.H3.R1.H2.lean), [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.H3.R1.H3.lean) | — | H1 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H1.lean), [H4](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H4.lean) | H2, H3 | — |
| [R4.H1.R2.H1.R2.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2.R1.H2.lean) | — | H3 |
| [R4.H1.R4.H2.R2.H1.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H3.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H3.R1.H2.lean) | — | H3 |
| [R13.H1.R1.H3.R1.H3.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H2.lean) | H3 | — |
| [R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean) | H3 | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean) | H1, H3 | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H3.R1.lean) | [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H3.R1.H2.lean) | — | H1 |
| [R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.lean) | H2 | — |
| [R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.lean) | — | H2 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean) | — | — | H1, H2 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.lean) | — | H1, H2 | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean) | — | — | H1, H2 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean) | — | H1, H2 | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.lean) | [H3](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.lean) | — | H1, H2 |
| [R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H1.lean) | H2 | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.lean) | — | H1, H2 | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.lean) | — | H1, H2 | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean) | — | — | H1, H2 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.lean) | — | — | H1, H2 |
| [R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1.lean) | — | H1 | H2 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.lean) | — | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H2.lean) | — | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.lean) | — | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.lean) | — | — |
| [R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1.H1.R1.lean) | [H1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1.H1.R1.H1.lean), [H2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1.H1.R1.H2.lean) | — | — |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.lean) | — | — | H1, H2 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1.R1.lean) | — | — | H1, H2 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1.lean) | — | — | H1, H2 |
| [R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.lean) | — | — | H1, H2 |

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

### [R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.lean)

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

### [R2.H3.R2](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.lean)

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

### [R2.H3.R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1`

```lean
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R →
    IsPolyTime (fun us : List Bool × List Bool =>
      match undelimit us.1 with
      | none => false
      | some (v, rest) =>
        match undelimit rest with
        | none => false
        | some (pre, _) =>
          decide ((pre ++ us.2).length ≤ p.eval v.length) && R (v, pre ++ us.2))

/-- Greedy self-reduction `Σ₂ᴾ` verifier closure: given a polynomial `p` and polynomial-time
predicates `R` and `test`, unpacking `x` and candidate advice `a` from `delimit x ++ a`, checking
`|y| ≤ p |x|`, running `p |delimit x ++ y|` greedy extension steps via `test` on fixed-length
padded queries of length `M(|x|)`, and evaluating `R (delimit x ++ y, z)` preserves `IsPolyTime`. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R test : List Bool × List Bool → Bool),
    IsPolyTime R → IsPolyTime test →
    let Vpoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p
    let Ppoly : Polynomial ℕ := p.comp Vpoly
    let Mpoly : Polynomial ℕ :=
      Polynomial.C 2 * Vpoly + Polynomial.C 2 * Ppoly + Polynomial.C 4
    let padQuery : ℕ → List Bool → List Bool → List Bool := fun M v pre =>
      let core := delimit v ++ delimit pre
      core ++ List.replicate (M - core.length) false
    let greedyRun : ℕ → ℕ → List Bool → List Bool → List Bool := fun M steps a v =>
      Nat.rec ([] : List Bool) (fun _ pre =>
        if test (a, padQuery M v (pre ++ [true])) then pre ++ [true]
        else if test (a, padQuery M v (pre ++ [false])) then pre ++ [false]
        else pre) steps
    IsPolyTime (fun uy : List Bool × List Bool =>
      match undelimit uy.1 with
      | none => false
      | some (x, a) =>
        if uy.2.length ≤ p.eval x.length then
          let v := delimit x ++ uy.2
          let M := Mpoly.eval x.length
          let z := greedyRun M (p.eval v.length) a v
          R (v, z)
        else true)

/-- `Π₂ᴾ ⊄ Σ₂ᴾ`: some language in `Π₂ᴾ` does not lie in `Σ₂ᴾ`. -/
def H3 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∀ y : List Bool, y.length ≤ p.eval x.length →
        ∃ z : List Bool, z.length ≤ p.eval (delimit x ++ y).length ∧
          R (delimit x ++ y, z) = true) ∧
    ¬ ∃ (q : Polynomial ℕ) (S : List Bool × List Bool → Bool),
      IsPolyTime S ∧
      (∀ x : List Bool, L x = true ↔
        ∃ a : List Bool, a.length ≤ q.eval x.length ∧
          ∀ y : List Bool, y.length ≤ q.eval (delimit x ++ a).length →
            S (delimit x ++ a, y) = true)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
```

## Appendix D. Active counting route

Each local main theorem discharges the previous H1 when all its own children hold. Links identify the corresponding step sources. See §80 and subsequent checks for verification status.

### [R2.H3.R2.H1.R4](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.lean)

H1 continues below · [H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H2.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4`

```lean
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      let k := p.eval n + 2
      ∃ S : Finset (List Bool), S.card ≤ 2 ^ (k * (k - 1)) ∧
        ∀ a : List Bool, a.length ≤ k * (k - 1) + k →
          (∀ y : List Bool, y.length = n → (test (a,y) = true ↔ L y = true)) → a ∈ S

/-- Decode a framed advice string and ignore a freely chosen suffix. -/
def H2 : Prop :=
  ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∃ (pack : List Bool × List Bool → List Bool) (run : List Bool × List Bool → Bool),
      IsPolyTime run ∧ ∀ a s : List Bool,
        (pack (a,s)).length = 3 * a.length + 1 + s.length ∧
        (∀ t : List Bool, pack (a,s) = pack (a,t) → s = t) ∧
        ∀ y : List Bool, run (pack (a,s),y) = test (a,y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
```

### [R2.H3.R2.H1.R4.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.lean)

H1 continues below · [H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H2.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1`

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

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4.H1
```

### [R2.H3.R2.H1.R4.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.lean)

H1 continues below · [H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H2.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1`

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

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1.H1
```

### [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.lean)

H1 continues below · [H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H2.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1`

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

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1.H1
```

### [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.lean)

H1 continues below · [H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) · [H3](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1`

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

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1.H1
```

### [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean)

H1 continues below · [H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1`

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

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H1
```

### [R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1](reductions/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean)

**H1 open** · [H2](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) · [H3](proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean)

Namespace `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1`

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
  ∀ code : {L : DecisionProblem // L ∈ NP} → ℕ, Function.Injective code →
    ∃ d : ℕ, 2 ≤ d ∧
      let K := ∑ i ∈ Finset.range d, d / (i+1)
      ∀ S : ℕ → (List Bool × List Bool → Bool) × Polynomial ℕ,
        (∀ j < K, IsPolyTime (S j).1) →
        ∃ G : {L : DecisionProblem // L ∈ NP}, ∃ E : Finset ℕ,
          (code G + 1) * (E.card + 1) ≤ d ∧
          ∀ j < K, j ∉ E → wins G.val (S j)

/-- An injective natural-number description of the NP languages exists. -/
def H2 : Prop :=
  Countable {L : DecisionProblem // L ∈ NP}

/-- Allocate enough positions to each possible small code to exceed
its exception allowance. -/
def H3 : Prop :=
  ∀ d : ℕ,
    let K := ∑ i ∈ Finset.range d, d / (i+1)
    ∃ owner : ℕ → ℕ, ∀ i < d,
      ∃ J : Finset ℕ, (∀ j ∈ J, j < K ∧ owner j = i) ∧
        d < (i+1) * (J.card+1)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
```
