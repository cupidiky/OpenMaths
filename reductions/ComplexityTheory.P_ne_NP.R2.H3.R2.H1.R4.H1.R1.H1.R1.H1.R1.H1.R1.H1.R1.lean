import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1

/-
# From finite NP realizations to one verifier

For each finite list of requests, different machines may recognize the
required finite tables. If one fixed finite family of verifiers suffices
for lists no longer than that family, a single verifier works globally.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

/-- Uniformity of the verifier family on feasible finite lists. The pair
consists of a witness bound and a polynomial-time verification algorithm. -/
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

/-- One failed request per member suffices to exclude a finite family. -/
lemma finite_cover {α β : Type} (V : List α) (eligible : β → Prop) (Q : α → β → Prop)
    (localWin : ∀ S : List β, S.length ≤ V.length → (∀ t ∈ S, eligible t) →
      ∃ v ∈ V, ∀ t ∈ S, Q v t) :
    ∃ v ∈ V, ∀ t, eligible t → Q v t := by
  by_contra missing
  have lose (v : α) (hv : v ∈ V) : ∃ t, eligible t ∧ ¬ Q v t := by
    by_contra none
    apply missing
    refine ⟨v,hv,?_⟩
    intro t ht
    exact Classical.byContradiction (fun h => none ⟨t,ht,h⟩)
  have collect (W : List α) (sub : ∀ v ∈ W, v ∈ V) :
      ∃ S : List β, S.length = W.length ∧ (∀ t ∈ S, eligible t) ∧
        ∀ v ∈ W, ∃ t ∈ S, ¬ Q v t := by
    induction W with
    | nil => exact ⟨[],rfl,by simp,by simp⟩
    | cons v W ih =>
      obtain ⟨t,ht,fail⟩ := lose v (sub v List.mem_cons_self)
      obtain ⟨S,len,valid,all⟩ := ih (fun w hw => sub w (List.mem_cons_of_mem v hw))
      refine ⟨t :: S,by simp [len],List.forall_mem_cons.mpr ⟨ht,valid⟩,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨t,List.mem_cons_self,fail⟩
      obtain ⟨r,hr,no⟩ := all w hw
      exact ⟨r,List.mem_cons_of_mem t hr,no⟩
  obtain ⟨S,len,valid,all⟩ := collect V (fun _ h => h)
  obtain ⟨v,hv,good⟩ := localWin S len.le valid
  obtain ⟨t,ht,bad⟩ := all v hv
  exact bad (good t ht)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨V,poly,replace⟩ finite
  let L := fun (v : Polynomial ℕ × (List Bool × List Bool → Bool)) (x : List Bool) =>
    decide (∃ w : List Bool, w.length ≤ v.1.eval x.length ∧ v.2 (x,w))
  have spec (v : Polynomial ℕ × (List Bool × List Bool → Bool)) (x : List Bool) :
      L v x ↔ ∃ w : List Bool, w.length ≤ v.1.eval x.length ∧ v.2 (x,w) :=
    decide_eq_true_iff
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
  have cover (S : List ((List Bool × List Bool → Bool) × Polynomial ℕ))
      (len : S.length ≤ V.length) (ok : ∀ t ∈ S, IsPolyTime t.1) :
      ∃ v ∈ V, ∀ t ∈ S, wins (L v) t := by
    obtain ⟨v,hv,G,cert,good⟩ := replace S len ok (finite S)
    have eq : L v = G := by
      funext x
      exact Bool.eq_iff_iff.mpr ((spec v x).trans (cert x).symm)
    exact ⟨v,hv,by rw [eq]; exact good⟩
  obtain ⟨v,hv,good⟩ := finite_cover V
    (fun t : (List Bool × List Bool → Bool) × Polynomial ℕ => IsPolyTime t.1)
    (fun v => wins (L v)) cover
  refine ⟨L v,⟨v.1,v.2,poly v hv,spec v⟩,?_⟩
  intro test ht p
  exact good (test,p) ht

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
