import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
# Exact mean of a column over all Boolean tables
-/

open ComplexityTheory

lemma OMA.Slice.column_mean : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m hm B f
  let point := fun (D : Finset (List Bool)) (y : List Bool) =>
    if f y = decide (y ∈ D) then m + 1 else m - 1
  let cost := fun (S D : Finset (List Bool)) => ∏ y ∈ S, point D y
  change (∑ D ∈ B.powerset, cost B D) = (2 * m) ^ B.card
  induction B using Finset.induction_on with
  | empty => simp [cost]
  | @insert x S hx ih =>
    have out (D : Finset (List Bool)) (hD : D ∈ S.powerset) : x ∉ D :=
      fun h => hx (Finset.mem_powerset.mp hD h)
    have separate : Disjoint S.powerset (S.powerset.image (insert x)) := by
      refine Finset.disjoint_left.mpr ?_
      intro D hD hin
      obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp hin
      exact out _ hD (Finset.mem_insert_self _ _)
    have inj : Set.InjOn (insert x) (↑S.powerset : Set (Finset (List Bool))) := by
      intro D hD E hE heq
      have same := congrArg (fun t : Finset (List Bool) => t.erase x) heq
      simpa only [Finset.erase_insert (out D hD), Finset.erase_insert (out E hE)] using same
    have pair (D : Finset (List Bool)) (hD : D ∈ S.powerset) :
        cost (insert x S) D + cost (insert x S) (insert x D) = 2 * m * cost S D := by
      have old : cost S (insert x D) = cost S D := by
        refine Finset.prod_congr rfl ?_
        intro y hy
        have ne : y ≠ x := by
          rintro rfl
          exact hx hy
        simp [point,ne]
      have weight : point D x + point (insert x D) x = 2 * m := by
        cases h : f x <;> simp [point,h,out D hD] <;> omega
      have split (E : Finset (List Bool)) : cost (insert x S) E = point E x * cost S E :=
        Finset.prod_insert hx
      rw [split,split,old,← Nat.add_mul,weight]
    rw [Finset.powerset_insert,Finset.sum_union separate,Finset.sum_image inj,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ D ∈ S.powerset, 2 * m * cost S D := Finset.sum_congr rfl pair
      _ = _ := by
        rw [← Finset.mul_sum,ih,Finset.card_insert_of_notMem hx,pow_succ,Nat.mul_comm]

/- The remaining issue in H1 is uniform verification. For a prescribed
sequence of tests the simultaneous conclusion without NP membership follows
from the finite mean, using a strictly increasing sequence of lengths. -/

namespace OMA.Slice

open Polynomial

lemma room (q : Polynomial ℕ) (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ q.eval n ≤ 2 ^ n := by
  have expBound (p : Polynomial ℕ) :
      ∃ c : ℕ, ∀ t : ℕ, p.eval (2^t) ≤ 2^((t+1)*c) := by
    induction p using Polynomial.induction_on' with
    | monomial i a =>
      refine ⟨a+i,?_⟩
      intro t
      rw [Polynomial.eval_monomial,← pow_mul]
      calc
        _ ≤ 2^a * 2^(t*i) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := a)).le
        _ = 2^(a+t*i) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
    | add f g hf hg =>
      obtain ⟨c,hc⟩ := hf
      obtain ⟨d,hd⟩ := hg
      refine ⟨c+d+1,?_⟩
      intro t
      rw [Polynomial.eval_add]
      let j := (t+1)*(c+d)
      have l : f.eval (2^t) ≤ 2^j :=
        le_trans (hc t) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
      have r : g.eval (2^t) ≤ 2^j :=
        le_trans (hd t) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
      calc
        _ ≤ 2^j + 2^j := Nat.add_le_add l r
        _ = 2^(j+1) := by rw [pow_succ]; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold j; nlinarith)
  obtain ⟨c,hc⟩ := expBound q
  have square (t : ℕ) (ht : 4 ≤ t) : t*t ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ]
      nlinarith
  let t := 2*c+4+N
  have ht : 4 ≤ t := by unfold t; omega
  have limit : (t+1)*c ≤ 2^t := by
    apply le_trans _ (square t ht)
    have h : 2*c ≤ t := by unfold t; omega
    nlinarith
  refine ⟨2^t,?_,le_trans (hc t) (Nat.pow_le_pow_right (by decide) limit)⟩
  exact le_trans (show N ≤ t by unfold t; omega) (Nat.lt_two_pow_self (n := t)).le

lemma words (n : ℕ) : ∃ Y : Finset (List Bool),
    (∀ y, y ∈ Y ↔ y.length = n) ∧ Y.card = 2^n := by
  induction n with
  | zero =>
    refine ⟨{[]}, ?_,by simp⟩
    intro y
    simp
  | succ n ih =>
    obtain ⟨B,mem,size⟩ := ih
    let bit : List Bool × Bool → List Bool := fun t => t.2 :: t.1
    have inject : Function.Injective bit := by
      rintro ⟨u,a⟩ ⟨v,b⟩ h
      have eq : a = b ∧ u = v := List.cons.inj h
      exact Prod.ext eq.2 eq.1
    refine ⟨(B ×ˢ (Finset.univ : Finset Bool)).image bit,?_,?_⟩
    · intro y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨⟨w,b⟩,hw,rfl⟩
        have len := (mem w).mp (Finset.mem_product.mp hw).1
        simp [bit,len]
      · intro len
        cases y with
        | nil => simp at len
        | cons b w =>
          refine ⟨(w,b), Finset.mem_product.mpr ⟨(mem w).mpr ?_,Finset.mem_univ _⟩, rfl⟩
          exact Nat.succ.inj len
    · rw [Finset.card_image_of_injective _ inject,Finset.card_product,
        Finset.card_univ,Fintype.card_bool,size,pow_succ]

lemma pool (z : ℕ) : ∃ U : Finset (List Bool),
    (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) := by
  induction z with
  | zero =>
    refine ⟨{[]},?_,by decide⟩
    intro a
    simp
  | succ z ih =>
    obtain ⟨U,hu,su⟩ := ih
    obtain ⟨Y,hy,sy⟩ := words (z+1)
    refine ⟨U ∪ Y,?_,?_⟩
    · intro a
      rw [Finset.mem_union,hu,hy]
      omega
    · have h := Finset.card_union_le U Y
      rw [pow_succ 2 (z+1)]
      omega

def score (test : List Bool × List Bool → Bool) (m : ℕ)
    (U B : Finset (List Bool)) (L : DecisionProblem) : ℕ :=
  ∑ a ∈ U, ∏ y ∈ B, if test (a,y) = L y then m+1 else m-1

def Fits (test : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (n : ℕ) (L : DecisionProblem) : Prop :=
  let m := 6 * (n+1)
  let z := (p.eval n + 2)^2
  ∃ U B : Finset (List Bool), (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
    (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
    B.powerset.card * score test m U B L ≤
      ∑ D ∈ B.powerset, score test m U B (fun y => decide (y ∈ D))

lemma fresh (test : List Bool × List Bool → Bool) (p : Polynomial ℕ) (N : ℕ) :
    ∃ n : ℕ, ∃ F : DecisionProblem, N ≤ n ∧ Fits test p n F := by
  let M : Polynomial ℕ := 6 * (X+1)
  obtain ⟨n,hn,hroom⟩ := room (M*M*((p+2)^2+1)) N
  let m := 6 * (n+1)
  let z := (p.eval n + 2)^2
  have cap : m*m*(z+1) ≤ 2^n := by
    simpa only [M,m,z,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_ofNat] using hroom
  obtain ⟨U,mem,size⟩ := pool z
  obtain ⟨Y,hy,sy⟩ := words n
  obtain ⟨B,sub,count⟩ := Finset.exists_subset_card_eq (le_trans cap sy.ge)
  let cost := fun (D : Finset (List Bool)) => score test m U B (fun y => decide (y ∈ D))
  have exactMean : (∑ D ∈ B.powerset, cost D) =
      B.powerset.card * (U.card * m^B.card) := by
    dsimp only [cost,score]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ U, (2*m)^B.card := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact OMA.Slice.column_mean m (by unfold m; omega) B (fun y => test (a,y))
      _ = _ := by
        rw [Finset.sum_const,smul_eq_mul,Finset.card_powerset,mul_pow,Nat.mul_left_comm U.card]
  have existsTable : ∃ D ∈ B.powerset, cost D ≤ U.card * m^B.card := by
    by_contra none
    have h (D : Finset (List Bool)) (hD : D ∈ B.powerset) : U.card*m^B.card < cost D :=
      Nat.lt_of_not_ge (fun e => none ⟨D,hD,e⟩)
    have more : (∑ _D ∈ B.powerset, U.card * m^B.card) < ∑ D ∈ B.powerset, cost D :=
      Finset.sum_lt_sum (fun D hD => (h D hD).le)
        ⟨∅,Finset.empty_mem_powerset B,h _ (Finset.empty_mem_powerset B)⟩
    rw [Finset.sum_const,smul_eq_mul,exactMean] at more
    exact (Nat.lt_irrefl _) more
  obtain ⟨D,_,low⟩ := existsTable
  refine ⟨n,fun y => decide (y ∈ D),hn,U,B,mem,size,fun y hy' => (hy y).mp (sub hy'),count,?_⟩
  exact le_trans (Nat.mul_le_mul_left _ low) exactMean.ge

/-- A simultaneous diagonal table for an arbitrary sequence. No assertion
of computability or polynomial certification is made for this language. -/
lemma simultaneous (T : ℕ → List Bool × List Bool → Bool) (P : ℕ → Polynomial ℕ) :
    ∃ L : DecisionProblem, ∃ len : ℕ → ℕ, StrictMono len ∧
      ∀ i : ℕ, Fits (T i) (P i) (len i) L := by
  choose n F hn works using fun i N => fresh (T i) (P i) N
  let start : ℕ → ℕ := Nat.rec 0 (fun i k => n i k + 1)
  let len := fun i => n i (start i)
  have inc : StrictMono len := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact lt_of_lt_of_le (Nat.lt_succ_self (len i)) (hn (i+1) (start (i+1)))
  classical
  let L : DecisionProblem := fun y =>
    if h : ∃ i, len i = y.length then F h.choose (start h.choose) y else false
  have agree (i : ℕ) (y : List Bool) (hy : y.length = len i) : L y = F i (start i) y := by
    have h : ∃ j, len j = y.length := ⟨i,hy.symm⟩
    have eq : h.choose = i := inc.injective (h.choose_spec.trans hy)
    dsimp only [L]
    rw [dif_pos h,eq]
  refine ⟨L,len,inc,?_⟩
  intro i
  obtain ⟨U,B,words',size,rows,count,low⟩ := works i (start i)
  refine ⟨U,B,words',size,rows,count,?_⟩
  have eq : score (T i) (6*(len i+1)) U B L =
      score (T i) (6*(len i+1)) U B (F i (start i)) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.prod_congr rfl ?_
    intro y hy
    rw [agree i y (rows y hy)]
  exact le_trans (Nat.mul_le_mul_left _ eq.le) low

end OMA.Slice

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact OMA.Slice.column_mean
