import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# A prefix selected after observing the entire request stream

A fixed countable list of NP languages can price its own exceptions.
No uniform bound on how far one must read is requested. A single
schedule of failed requests handles every possible stopping prefix.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

/-- Choose the languages and costs before the stream. Choose a stopping
prefix, an index and the allowed errors only after seeing the stream. -/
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
  ∃ library : ℕ → {L : DecisionProblem // L ∈ NP}, ∃ c : ℕ → ℕ,
    (∀ i, i < c i) ∧ (∀ d : ℕ, (∑ i ∈ Finset.range d, d / c i) ≤ d) ∧
    ∀ S : ℕ → (List Bool × List Bool → Bool) × Polynomial ℕ,
      (∀ j, IsPolyTime (S j).1) →
      ∃ d i : ℕ, ∃ E : Finset ℕ, c i * (E.card + 1) ≤ d ∧
        ∀ j < d, j ∉ E → wins (library i).val (S j)

/-- Exact feasibility of an infinite assignment of distinct slots.
Job (i,j) must occur within the first c i * (j+1) positions. -/
def H2 : Prop :=
  ∀ c : ℕ → ℕ, (∀ i, i < c i) →
    ((∀ d : ℕ, (∑ i ∈ Finset.range d, d / c i) ≤ d) ↔
      ∃ slot : (Σ _ : ℕ, ℕ) → ℕ, Function.Injective slot ∧
        ∀ i j : ℕ, slot ⟨i,j⟩ < c i * (j+1))

lemma diagonal {β : Type} (eligible : β → Prop) (fits : ℕ → β → Prop)
    (c : ℕ → ℕ) (pos : ∀ i, i < c i)
    (load : ∀ d : ℕ, (∑ i ∈ Finset.range d, d / c i) ≤ d)
    (stop : ∀ S : ℕ → β, (∀ j, eligible (S j)) →
      ∃ d i : ℕ, ∃ E : Finset ℕ, c i * (E.card + 1) ≤ d ∧
        ∀ j < d, j ∉ E → fits i (S j))
    (schedule : H2) :
    ∃ i, ∀ t, eligible t → fits i t := by
  classical
  by_contra no
  have loss (i : ℕ) : ∃ t, eligible t ∧ ¬ fits i t := by
    by_contra h
    exact no ⟨i,fun t ht => Classical.byContradiction (fun hn => h ⟨t,ht,hn⟩)⟩
  choose bad ok fails using loss
  obtain ⟨slot,inj,due⟩ := (schedule c pos).mp load
  let S := fun k => bad (Function.invFun slot k).1
  obtain ⟨d,i,E,price,good⟩ := stop S (fun _ => ok _)
  let f : ℕ → ℕ := fun j => slot ⟨i,j⟩
  have fi : Function.Injective f := by
    intro j k h
    exact congrArg (fun z : Σ _ : ℕ, ℕ => z.2) (inj h)
  have sub : (Finset.range (E.card+1)).image f ⊆ E := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have early : f j < d := lt_of_lt_of_le (due i j)
      (le_trans (Nat.mul_le_mul_left _ (Finset.mem_range.mp hj)) price)
    by_contra free
    have yes := good (f j) early free
    unfold S f at yes
    rw [Function.leftInverse_invFun inj] at yes
    exact fails i yes
  have impossible := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ fi, Finset.card_range] at impossible
  exact Nat.not_succ_le_self _ impossible

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨library,c,pos,load,stop⟩ schedule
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
  obtain ⟨i,all⟩ := diagonal
    (fun t : (List Bool × List Bool → Bool) × Polynomial ℕ => IsPolyTime t.1)
    (fun i t => wins (library i).val t) c pos load stop schedule
  intro code _
  refine ⟨code (library i) + 2, by omega, ?_⟩
  intro K S ok
  refine ⟨library i, ∅, ?_, fun j hj _ => all (S j) (ok j hj)⟩
  simp

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
