import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Ranking all jobs by deadline

To rank a job with deadline d it suffices to inspect the finite set of jobs
due by d. Within a deadline, smaller indices precede larger ones.
-/

namespace OMA.Deadlines

open Finset

abbrev Job := Σ _ : ℕ, ℕ

def due (c : ℕ → ℕ) (z : Job) : ℕ := c z.1 * (z.2 + 1)

def jobs (c : ℕ → ℕ) (d : ℕ) : Finset Job :=
  (range d).sigma (fun i => range (d / c i))

lemma jobs_card (c : ℕ → ℕ) (d : ℕ) :
    (jobs c d).card = ∑ i ∈ range d, d / c i := by
  simp [jobs, card_sigma]

lemma jobs_iff (c : ℕ → ℕ) (hc : ∀ i, i < c i) (d : ℕ) (z : Job) :
    z ∈ jobs c d ↔ due c z ≤ d := by
  have hpos : 0 < c z.1 := lt_of_le_of_lt (Nat.zero_le _) (hc _)
  rw [jobs, mem_sigma, mem_range, mem_range, Nat.lt_iff_add_one_le,
    Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hpos, Nat.mul_comm (z.2+1)]
  change (_ ∧ due c z ≤ d) ↔ due c z ≤ d
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact le_trans (hc z.1) (le_trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos z.2)) h)

def beforeJob (c : ℕ → ℕ) (v w : Job) : Prop :=
  due c v < due c w ∨ (due c v = due c w ∧ v.1 < w.1)

lemma total (c : ℕ → ℕ) (hc : ∀ i, i < c i) (v w : Job) :
    beforeJob c v w ∨ v = w ∨ beforeJob c w v := by
  obtain ⟨i,j⟩ := v
  obtain ⟨k,l⟩ := w
  rcases lt_trichotomy (due c ⟨i,j⟩) (due c ⟨k,l⟩) with a|a|a
  · exact Or.inl (Or.inl a)
  · rcases lt_trichotomy i k with b|b|b
    · exact Or.inl (Or.inr ⟨a,b⟩)
    · subst k
      have eq : j+1 = l+1 := Nat.eq_of_mul_eq_mul_left
        (lt_of_le_of_lt (Nat.zero_le _) (hc i)) a
      have : j = l := Nat.succ.inj eq
      subst l
      exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨a.symm,b⟩))
  · exact Or.inr (Or.inr (Or.inl a))

open Classical in
noncomputable def earlier (c : ℕ → ℕ) (w : Job) : Finset Job :=
  (jobs c (due c w)).filter (fun v => beforeJob c v w)

lemma earlier_iff (c : ℕ → ℕ) (hc : ∀ i, i < c i) (v w : Job) :
    v ∈ earlier c w ↔ beforeJob c v w := by
  classical
  rw [earlier, mem_filter, jobs_iff c hc]
  exact ⟨And.right,fun h => ⟨h.elim Nat.le_of_lt (fun e => e.1.le), h⟩⟩

lemma rank_lt (c : ℕ → ℕ) (hc : ∀ i, i < c i) (v w : Job)
    (h : beforeJob c v w) : (earlier c v).card < (earlier c w).card := by
  apply card_lt_card
  constructor
  · intro x hx
    rw [earlier_iff c hc] at hx ⊢
    unfold beforeJob at hx h ⊢
    omega
  · intro back
    have bad := (earlier_iff c hc v v).mp (back ((earlier_iff c hc v w).mpr h))
    simp [beforeJob] at bad

lemma fits (c : ℕ → ℕ) (hc : ∀ i, i < c i)
    (load : ∀ d : ℕ, (∑ i ∈ range d, d / c i) ≤ d) (w : Job) :
    (earlier c w).card < due c w := by
  classical
  have strict : earlier c w ⊂ jobs c (due c w) := by
    refine ⟨filter_subset _ _, ?_⟩
    intro back
    have bad := (earlier_iff c hc w w).mp (back ((jobs_iff c hc _ w).mpr le_rfl))
    simp [beforeJob] at bad
  exact lt_of_lt_of_le (card_lt_card strict) (by rw [jobs_card]; apply load)

lemma schedule : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c hc
  constructor
  · intro load
    refine ⟨fun z => (earlier c z).card, ?_, fun i j => fits c hc load ⟨i,j⟩⟩
    intro v w eq
    rcases OMA.Deadlines.total c hc v w with h|h|h
    · exact False.elim ((rank_lt c hc v w h).ne eq)
    · exact h
    · exact False.elim ((rank_lt c hc w v h).ne eq.symm)
  · rintro ⟨slot,inj,early⟩ d
    have sub : (jobs c d).image slot ⊆ range d := by
      intro k hk
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (lt_of_lt_of_le (early z.1 z.2) ((jobs_iff c hc d z).mp hz))
    have h := card_le_card sub
    rw [card_image_of_injective _ inj, jobs_card, card_range] at h
    exact h

/-- In this test case each candidate loses on just its own index. -/
def answers (c S : ℕ → ℕ) : Prop :=
  ∃ d i : ℕ, ∃ E : Finset ℕ, c i * (E.card + 1) ≤ d ∧
    ∀ j < d, j ∉ E → S j ≠ i

lemma overload (c : ℕ → ℕ) (hc : ∀ i, i < c i) (d : ℕ)
    (high : d < ∑ i ∈ range d, d / c i) (S : ℕ → ℕ) : answers c S := by
  by_contra none
  let misses := fun i => (range d).filter (fun j => S j = i)
  have lower (i : ℕ) : d / c i ≤ (misses i).card := by
    by_contra bad
    apply none
    refine ⟨d,i,misses i,?_,?_⟩
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (lt_of_le_of_lt (Nat.zero_le _) (hc i))).mp
        (Nat.lt_of_not_ge bad)
    · intro j hj free same
      exact free (mem_filter.mpr ⟨mem_range.mpr hj,same⟩)
  have cap : (∑ i ∈ range d, (misses i).card) ≤ d := by
    calc
      _ = ∑ i ∈ range d, ∑ j ∈ range d, if S j = i then 1 else 0 := by
        simp [misses]
      _ = ∑ j ∈ range d, ∑ i ∈ range d, if S j = i then 1 else 0 := sum_comm
      _ ≤ ∑ _j ∈ range d, 1 := by
        apply sum_le_sum
        intro j _
        simp only [sum_ite_eq]
        split <;> simp
      _ = d := by simp
  exact (Nat.not_lt_of_le ((sum_le_sum (fun i _ => lower i)).trans cap)) high

/-- The load bound cannot be relaxed in a general extraction theorem. -/
lemma sharp (c : ℕ → ℕ) (hc : ∀ i, i < c i) :
    (∀ S, answers c S) ↔ ¬ (∀ d : ℕ, (∑ i ∈ range d, d / c i) ≤ d) := by
  constructor
  · intro h bound
    obtain ⟨i,hi⟩ := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.diagonal
      (fun _ : ℕ => True) (fun i t => t ≠ i) c hc bound (fun S _ => h S) schedule
    exact hi i True.intro rfl
  · intro bad S
    by_contra no
    exact bad fun d => Nat.le_of_not_gt (fun h => no (overload c hc d h S))

lemma dyadic_load (n d : ℕ) : (∑ i ∈ range n, d / 2^(i+1)) ≤ d := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have small := ih (d / 2)
    simp only [Nat.div_div_eq_div_mul, ← pow_succ'] at small
    simp only [zero_add, pow_one]
    exact le_trans (Nat.add_le_add_right small _) (by omega)

/-- Passing a proportional load test asymptotically already gives every
finite inequality, because scaling a failed deadline amplifies the excess. -/
lemma asymptotic (c : ℕ → ℕ) (hc : ∀ i, i < c i)
    (h : ∀ k : ℕ, ∃ b : ℕ, ∀ n ≥ b,
      k * (∑ i ∈ range n, n / c i) ≤ (k+1) * n) :
    ∀ d : ℕ, (∑ i ∈ range d, d / c i) ≤ d := by
  intro d
  by_contra high
  have more : d + 1 ≤ ∑ i ∈ range d, d / c i := Nat.lt_of_not_ge high
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro e; subst d; simp at more)
  obtain ⟨b,hb⟩ := h (d+1)
  let t := b + 1
  have ht : 0 < t := Nat.succ_pos _
  have big : b ≤ t*d := le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_right _ hd)
  have scale : t * (d+1) ≤ ∑ i ∈ range (t*d), (t*d) / c i := by
    calc
      _ ≤ t * (∑ i ∈ range d, d / c i) := Nat.mul_le_mul_left _ more
      _ = ∑ i ∈ range d, t * (d / c i) := mul_sum _ _ _
      _ ≤ ∑ i ∈ range d, (t*d) / c i := by
        apply sum_le_sum
        intro i _
        apply (Nat.le_div_iff_mul_le (lt_of_le_of_lt (Nat.zero_le _) (hc i))).mpr
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ _ := sum_le_sum_of_subset (range_mono (Nat.le_mul_of_pos_left _ ht))
  have bad := le_trans (Nat.mul_le_mul_left (d+1) scale) (hb (t*d) big)
  nlinarith

end OMA.Deadlines

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.Deadlines.schedule
