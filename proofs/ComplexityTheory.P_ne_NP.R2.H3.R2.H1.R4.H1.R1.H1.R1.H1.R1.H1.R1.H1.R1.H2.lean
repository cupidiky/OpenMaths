import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- The finite mean and fresh-length construction below are reused
-- from the locally checked R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.
-- They are followed by a finite verifier, a uniformity criterion
-- and a proof for finitely many arbitrary requests together with
-- all first-bit decreasing tests. We also prove the countability
-- and score obstructions discussed in the manuscript.

/-
# Exact mean of a column over all Boolean tables
-/

open ComplexityTheory

lemma OMA.Slice.column_mean : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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

/-
A finite decision tree reads at most d bits of the encoded input pair.
The initial transition pushes one answer and the remaining transitions
empty the input stack. The size of the tree is allowed to depend on d.

The stack convention and drain induction adapt OpenMaths.EmptyInput in
R13.H2, based on @TunaTuskW's R17.H4 from lefttosolve2/open-math-agents,
commit 0ef96307bebb118f2886696a0620199afdf0c5dc (Apache-2.0).
-/

open Computability Turing ComplexityTheory BitstringEncoding Function Polynomial

namespace OMA.FiniteVerifier

private abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)

private def mkStk (input output : List Bool) : ∀ _ : Bool, List Bool
  | false => input
  | true => output

private lemma putInput (x y z : List Bool) :
    Function.update (mkStk x y) false z = mkStk z y := by
  funext k
  cases k <;> simp [mkStk,Function.update]

private lemma putOutput (x y z : List Bool) :
    Function.update (mkStk x y) true z = mkStk x z := by
  funext k
  cases k <;> simp [mkStk,Function.update]

private def answer (b : Bool) : Stmt :=
  .push true (fun _ => b) (.load (fun _ => none) (.goto (fun _ => true)))

private def scan : ℕ → DecisionProblem → Stmt
  | 0, P => answer (P [])
  | d+1, P => .pop false (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false)
          (scan d (fun w => P (true :: w)))
          (scan d (fun w => P (false :: w))))
        (answer (P [])))

private lemma scanned (d : ℕ) (P : DecisionProblem) (w : List Bool) (v : Option Bool) :
    TM2.stepAux (scan d P) v (mkStk w []) =
      { l := some true, var := none,
        stk := mkStk (w.drop d) [P (w.take d)] } := by
  induction d generalizing P w v with
  | zero =>
    cases w <;> simp [scan,TM2.stepAux,answer,mkStk,putOutput]
  | succ d ih =>
    cases w with
    | nil => simp [scan,TM2.stepAux,answer,mkStk,putInput,putOutput]
    | cons b w =>
      cases b <;> simp [scan,TM2.stepAux,mkStk,putInput,ih]

private def machine (start : Stmt) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := true
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := fun label => if label then
      .pop false (fun _ o => o) (.branch (fun v => v.isSome) (.goto (fun _ => true)) .halt)
      else start }

private abbrev M (d : ℕ) (P : DecisionProblem) : FinTM2 := machine (scan d P)

private theorem drain (start : Stmt) (xs ys : List Bool) (v : Option Bool) :
    (flip bind (machine start).step)^[xs.length + 1]
      (some { l := some true, var := v, stk := mkStk xs ys }) =
      some { l := none, var := none, stk := mkStk [] ys } := by
  induction xs generalizing v with
  | nil =>
    simp [flip,Bind.bind,Option.bind,machine,FinTM2.step,TM2.step,TM2.stepAux,mkStk]
    congr 1
    congr 1
    funext k
    cases k <;> simp [mkStk,Function.update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h : flip bind (machine start).step
        (some { l := some true, var := v, stk := mkStk (b :: bs) ys }) =
        some { l := some true, var := some b, stk := mkStk bs ys } := by
      simp [flip,Bind.bind,Option.bind,machine,FinTM2.step,TM2.step,TM2.stepAux,mkStk]
      congr 1
      congr 1
      funext k
      cases k <;> simp [mkStk,Function.update]
    rw [h]
    exact ih (some b)

private noncomputable def run (d : ℕ) (P : DecisionProblem) (w : List Bool) :
    TM2OutputsInTime (M d P) w (some [P (w.take d)])
      ((X + 2).eval w.length) := by
  let b := P (w.take d)
  have start : initList (M d P) w =
      { l := some false, var := none, stk := mkStk w [] } := by
    simp only [initList,M,machine]
    congr 1
    funext k
    cases k <;> rfl
  have finish : haltList (M d P) [b] =
      { l := none, var := none, stk := mkStk [] [b] } := by
    simp only [haltList,M,machine]
    congr 1
    funext k
    cases k <;> rfl
  have tick : flip bind (M d P).step
      (some { l := some false, var := none, stk := mkStk w [] }) =
      some { l := some true, var := none, stk := mkStk (w.drop d) [b] } :=
    congrArg some (scanned d P w none)
  have h : (flip bind (M d P).step)^[(w.drop d).length + 1 + 1]
      (some (initList (M d P) w)) = some (haltList (M d P) [b]) := by
    rw [start,finish,Function.iterate_succ_apply,tick]
    exact drain (scan d P) _ _ none
  refine ⟨⟨(w.drop d).length + 1 + 1,h⟩,?_⟩
  change (w.drop d).length + 1 + 1 ≤ (X + 2 : Polynomial ℕ).eval w.length
  simp only [List.length_drop,eval_add,eval_X,eval_ofNat]
  omega

def truncated (L : DecisionProblem) (N : ℕ) : DecisionProblem :=
  fun x => if x.length ≤ N then L x else false

def checkPair (L : DecisionProblem) (N : ℕ) (t : List Bool × List Bool) : Bool :=
  if (bitEncode t).length ≤ 6*N+1 then L t.1 else false

/-- P is an arbitrary truth table on prefixes of a fixed length. -/
lemma prefix_fast (d : ℕ) (P : DecisionProblem) :
    IsPolyTime (fun t : List Bool × List Bool => P ((bitEncode t).take d)) := by
  refine ⟨{ tm := M d P, inputAlphabet := Equiv.refl Bool,
            outputAlphabet := Equiv.refl Bool, time := X+2, outputsFun := fun t => ?_ }⟩
  change TM2OutputsInTime (M d P) (List.map id (bitEncode t))
    (some (List.map id [P ((bitEncode t).take d)])) ((X + 2).eval (bitEncode t).length)
  erw [List.map_id,List.map_id]
  exact run _ _ _

lemma fast (L : DecisionProblem) (N : ℕ) : IsPolyTime (checkPair L N) := by
  let raw := fun w => match bitDecode (α := List Bool × List Bool) w with
    | none => false
    | some t => L t.1
  let P := fun w : List Bool => if w.length ≤ 6*N+1 then raw w else false
  have eq : checkPair L N = fun t => P ((bitEncode t).take (6*N+2)) := by
    funext t
    by_cases h : (bitEncode t).length ≤ 6*N+1
    · rw [List.take_of_length_le (by omega)]
      simp [checkPair,P,raw,h]
    have hl : ¬ ((bitEncode t).take (6*N+2)).length ≤ 6*N+1 := by
      rw [List.length_take]
      omega
    simp only [checkPair,P,if_neg h,if_neg hl]
  rw [eq]
  exact prefix_fast _ _

lemma emptyWitness (L : DecisionProblem) (N : ℕ) (x : List Bool) :
    checkPair L N (x,[]) = truncated L N x := by
  have size (y : List Bool) : (bitEncode y).length = 3 * y.length := by
    induction y with
    | nil => rfl
    | cons b t ih =>
      change (true :: b :: false :: bitEncode t).length = 3 * (b :: t).length
      simp only [List.length_cons,ih]
      omega
  have len : (bitEncode (x,([] : List Bool))).length = 6*x.length+1 := by
    change (delimit (bitEncode x) ++ bitEncode ([] : List Bool)).length = _
    rw [List.length_append,length_delimit,size,size,List.length_nil]
    omega
  unfold checkPair truncated
  rw [len]
  by_cases h : x.length ≤ N
  · rw [if_pos (by omega),if_pos h]
  · rw [if_neg (by omega),if_neg h]

lemma truncated_mem_NP (L : DecisionProblem) (N : ℕ) : truncated L N ∈ NP := by
  refine ⟨0,checkPair L N,fast L N,?_⟩
  intro x
  constructor
  · intro yes
    exact ⟨[],by simp,by rw [emptyWitness]; exact yes⟩
  · rintro ⟨w,hw,ok⟩
    have nil : w = [] := by simpa using hw
    subst w
    rw [emptyWitness] at ok
    exact ok

/-- An arbitrary finite table followed by a fixed first-bit rule. -/
def splice (L : DecisionProblem) (N : ℕ) : DecisionProblem :=
  fun x => if x.length ≤ N then L x else x.headD false

lemma splice_mem_NP (L : DecisionProblem) (N : ℕ) : splice L N ∈ NP := by
  let P := fun w : List Bool => if w.length ≤ 6*N+1 then
      match bitDecode (α := List Bool × List Bool) w with
      | none => false
      | some t => L t.1
    else (w.drop 3).headD false
  let d := 6*N+4
  let R := fun t : List Bool × List Bool => P ((bitEncode t).take d)
  have works (x : List Bool) : R (x,[]) = splice L N x := by
    have size (y : List Bool) : (bitEncode y).length = 3 * y.length := by
      induction y with
      | nil => rfl
      | cons b t ih =>
        change (true :: b :: false :: bitEncode t).length = 3 * (b :: t).length
        simp only [List.length_cons,ih]
        omega
    have len : (bitEncode (x,([] : List Bool))).length = 6*x.length+1 := by
      change (delimit (bitEncode x) ++ bitEncode ([] : List Bool)).length = _
      rw [List.length_append,length_delimit,size,size,List.length_nil]
      omega
    unfold R splice
    by_cases h : x.length ≤ N
    · rw [if_pos h,List.take_of_length_le (by unfold d; omega)]
      have short : (bitEncode (x,([] : List Bool))).length ≤ 6*N+1 := by omega
      simp [P,short]
    have long : ¬ ((bitEncode (x,([] : List Bool))).take d).length ≤ 6*N+1 := by
      rw [List.length_take]
      unfold d
      omega
    simp only [P,if_neg h,if_neg long]
    cases x with
    | nil => simp at h
    | cons b xs => rfl
  refine ⟨0,R,prefix_fast d P,?_⟩
  intro x
  constructor
  · intro yes
    exact ⟨[],by simp,by rw [works]; exact yes⟩
  · rintro ⟨w,hw,ok⟩
    have nil : w = [] := by simpa using hw
    subst w
    rw [works] at ok
    exact ok

end OMA.FiniteVerifier

namespace OMA.FiniteVerifier

/-- A precise uniformity criterion for the whole language. A fixed finite
list, even with a different successful verifier at each cutoff, suffices. -/
lemma mem_NP_iff_finite_verifiers (L : DecisionProblem) :
    L ∈ NP ↔ ∃ V : List (Polynomial ℕ × (List Bool × List Bool → Bool)),
      (∀ v ∈ V, IsPolyTime v.2) ∧
      ∀ N : ℕ, ∃ v ∈ V, ∀ x : List Bool, x.length ≤ N →
        (L x ↔ ∃ w : List Bool, w.length ≤ v.1.eval x.length ∧ v.2 (x,w)) := by
  constructor
  · rintro ⟨q,R,hR,correct⟩
    refine ⟨[(q,R)],?_,?_⟩
    · intro v hv
      rw [List.mem_singleton] at hv
      subst v
      exact hR
    intro N
    exact ⟨(q,R),List.mem_singleton_self _,fun x _ => correct x⟩
  rintro ⟨V,poly,localValid⟩
  let agrees := fun (v : Polynomial ℕ × (List Bool × List Bool → Bool)) (x : List Bool) =>
    (L x ↔ ∃ w : List Bool, w.length ≤ v.1.eval x.length ∧ v.2 (x,w))
  have bound (S : List (List Bool)) : ∃ N : ℕ, ∀ x ∈ S, x.length ≤ N := by
    induction S with
    | nil => exact ⟨0,by simp⟩
    | cons x S ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨max x.length n,List.forall_mem_cons.mpr ⟨le_max_left _ _,?_⟩⟩
      exact fun y hy => le_trans (h y hy) (le_max_right _ _)
  have cover (S : List (List Bool)) (_ : S.length ≤ V.length) (_ : ∀ _x ∈ S, True) :
      ∃ v ∈ V, ∀ x ∈ S, agrees v x := by
    obtain ⟨N,hN⟩ := bound S
    obtain ⟨v,hv,h⟩ := localValid N
    exact ⟨v,hv,fun x hx => h x (hN x hx)⟩
  obtain ⟨v,hv,all⟩ := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.finite_cover V
    (fun _ : List Bool => True) agrees cover
  exact ⟨v.1,v.2,poly v hv,fun x => all x trivial⟩

/-- For an arbitrary sequence, the finite restrictions agree with
the very same language at every earlier chosen length. -/
lemma fits_truncated (test : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (n N : ℕ) (L : DecisionProblem) (h : n ≤ N) (win : OMA.Slice.Fits test p n L) :
    OMA.Slice.Fits test p n (truncated L N) := by
  obtain ⟨U,B,words,size,rows,count,low⟩ := win
  refine ⟨U,B,words,size,rows,count,?_⟩
  have eq : OMA.Slice.score test (6*(n+1)) U B (truncated L N) =
      OMA.Slice.score test (6*(n+1)) U B L := by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.prod_congr rfl ?_
    intro y hy
    have short : y.length ≤ N := le_trans (rows y hy).le h
    rw [truncated,if_pos short]
  exact le_trans (Nat.mul_le_mul_left _ eq.le) low

lemma sequence_prefix (T : ℕ → List Bool × List Bool → Bool) (P : ℕ → Polynomial ℕ) :
    ∃ L : DecisionProblem, ∃ len : ℕ → ℕ, StrictMono len ∧
      (∀ i, OMA.Slice.Fits (T i) (P i) (len i) L) ∧
      ∀ k : ℕ, truncated L (len k) ∈ NP ∧
        ∀ i ≤ k, OMA.Slice.Fits (T i) (P i) (len i) (truncated L (len k)) := by
  obtain ⟨L,len,inc,all⟩ := OMA.Slice.simultaneous T P
  refine ⟨L,len,inc,all,?_⟩
  intro k
  refine ⟨truncated_mem_NP L (len k),?_⟩
  intro i hi
  exact fits_truncated _ _ _ _ L (inc.monotone hi) (all i)

/-- The all-false test is among the admissible tests. -/
lemma false_time : IsPolyTime (fun _ : List Bool × List Bool => false) := by
  have eq : checkPair (fun _ => false) 0 = (fun _ => false) := by
    funext t
    simp [checkPair]
  rw [← eq]
  exact fast _ _

/-- The same one request excludes every language that is empty beyond N.
The extra constant in the polynomial deliberately forces the tested length
to exceed that cutoff. -/
lemma beyond_cutoff (L : DecisionProblem) (N n : ℕ)
    (hit : OMA.Slice.Fits (fun _ => false) (C (2^N)) n L) :
    ∃ y : List Bool, N < y.length ∧ L y = true := by
  obtain ⟨U,B,words,size,rows,count,low⟩ := hit
  let m := 6*(n+1)
  have pos : 0 < m := by unfold m; omega
  have many : 2^N < B.card := by
    rw [count,Polynomial.eval_C]
    have p : 0 < m*m := Nat.mul_pos pos pos
    have start : 2^N < (2^N+2)^2+1 := by nlinarith
    exact lt_of_lt_of_le start (Nat.le_mul_of_pos_left _ p)
  have hB : 0 < B.card := lt_of_le_of_lt (Nat.zero_le _) many
  have hU : 0 < U.card :=
    Finset.card_pos.mpr ⟨[], (words []).mpr (Nat.zero_le _)⟩
  obtain ⟨Y,hy,sy⟩ := OMA.Slice.words n
  have le : B.card ≤ 2^n := by
    rw [← sy]
    exact Finset.card_le_card (fun y h => (hy y).mpr (rows y h))
  have big : N < n := by
    by_contra bad
    exact Nat.not_lt_of_le (le_trans le (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt bad))) many
  let test := fun _ : List Bool × List Bool => false
  let cost := fun D : Finset (List Bool) =>
    OMA.Slice.score test m U B (fun y => decide (y ∈ D))
  have total : (∑ D ∈ B.powerset, cost D) =
      B.powerset.card * (U.card * m^B.card) := by
    dsimp only [cost,OMA.Slice.score]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ U, (2*m)^B.card := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact OMA.Slice.column_mean m pos B (fun y => test (a,y))
      _ = _ := by
        rw [Finset.sum_const,smul_eq_mul,Finset.card_powerset,mul_pow,Nat.mul_left_comm U.card]
  by_contra none
  have empty (y : List Bool) (hy : y ∈ B) : L y = false := by
    have hy' : N < y.length := by rw [rows y hy]; exact big
    cases h : L y with
    | false => rfl
    | true => exact False.elim (none ⟨y,hy',h⟩)
  have val : OMA.Slice.score test m U B L = U.card * (m+1)^B.card := by
    calc
      _ = ∑ _a ∈ U, (m+1)^B.card := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl ?_
        intro y hy'
        exact if_pos (empty y hy').symm
      _ = _ := by rw [Finset.sum_const,smul_eq_mul]
  have bound : OMA.Slice.score test m U B L ≤ U.card * m^B.card :=
    Nat.le_of_mul_le_mul_left (le_trans low total.le) (Finset.card_pos.mpr B.powerset_nonempty)
  rw [val] at bound
  have strict : m^B.card < (m+1)^B.card := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    rw [hj,pow_succ,pow_succ]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m) (Nat.pow_pos pos))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) _))
  exact Nat.not_lt_of_le bound (Nat.mul_lt_mul_of_pos_left strict hU)

lemma truncation_fails (L : DecisionProblem) (N K : ℕ) (h : K ≤ N) :
    ¬ ∃ n, OMA.Slice.Fits (fun _ => false) (C (2^N)) n (truncated L K) := by
  rintro ⟨n,hit⟩
  obtain ⟨y,hy,yes⟩ := beyond_cutoff _ N n hit
  have hn : ¬ y.length ≤ K := by omega
  simp [truncated,hn] at yes

end OMA.FiniteVerifier

/-
Only a finite set of stack symbols can occur in any one program. Count
machines by the behavior of their finite tables, even when the types of
the unused internal symbols are not assumed finite.
-/

namespace OMA.ProgramCount

open Turing ComplexityTheory BitstringEncoding Function

noncomputable section

private def number {α : Type} (s : Finset α) (a : α) : ℕ := by
  classical
  exact if h : a ∈ s then (Fintype.equivFin s ⟨a,h⟩).val else 0

private lemma number_inj {α : Type} (s : Finset α) :
    Set.InjOn (number s) (↑s : Set α) := by
  classical
  intro a ha b hb h
  change a ∈ s at ha
  change b ∈ s at hb
  simp only [number,dif_pos ha,dif_pos hb] at h
  exact congrArg Subtype.val ((Fintype.equivFin s).injective (Fin.ext h))

private def table {α β γ : Type} (s : Finset α) (key : α → β) (out : α → γ) :
    Finset (β × γ) := by
  classical
  exact s.image (fun a => (key a, out a))

private def get {β γ : Type} [Inhabited γ] (f : Finset (β × γ)) (x : β) : γ := by
  classical
  exact if h : ∃ y, (x,y) ∈ f then h.choose else default

private lemma table_get {α β γ : Type} [Inhabited γ] {s : Finset α}
    {key : α → β} (out : α → γ) {a : α} (ha : a ∈ s)
    (inj : Set.InjOn key (↑s : Set α)) : get (table s key out) (key a) = out a := by
  classical
  have mem : ∃ y, (key a,y) ∈ table s key out :=
    ⟨out a,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  simp only [get,dif_pos mem]
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp mem.choose_spec
  have same := inj hb ha (congrArg Prod.fst eq)
  exact (congrArg Prod.snd eq).symm.trans (congrArg out same)

private inductive Op where
  | halt
  | jump (f : Finset (ℕ × ℕ))
  | setVar (f : Finset (ℕ × ℕ)) (q : Op)
  | fork (f : Finset (ℕ × Bool)) (p q : Op)
  | push (k : ℕ) (f : Finset (ℕ × ℕ)) (q : Op)
  | read (k : ℕ) (pop : Bool) (f : Finset ((ℕ × Option ℕ) × ℕ)) (q : Op)
  deriving Countable, Inhabited

private abbrev Mem := ℕ → List ℕ
private abbrev State := Option ℕ × ℕ × Mem

private def runOp : Op → ℕ → Mem → State
  | .halt, s, z => (none,s,z)
  | .jump f, s, z => (some (get f s),s,z)
  | .setVar f q, s, z => runOp q (get f s) z
  | .fork f p q, s, z => cond (get f s) (runOp p s z) (runOp q s z)
  | .push k f q, s, z => runOp q s (update z k (get f s :: z k))
  | .read k pop f q, s, z =>
    runOp q (get f (s,(z k).head?)) (if pop then update z k (z k).tail else z)

private def pushed {K Λ σ : Type} [Fintype σ] {Γ : K → Type} (k : K) :
    TM2.Stmt Γ Λ σ → Finset (Γ k)
  | .halt | .goto _ => ∅
  | .push i f q => by
    classical
    exact (if h : i = k then Finset.univ.image (fun s => h ▸ f s) else ∅) ∪ pushed k q
  | .load _ q | .peek _ _ q | .pop _ _ q => pushed k q
  | .branch _ p q => by classical exact pushed k p ∪ pushed k q

private abbrev Aux := TM2ComputableAux Bool Bool

private def symbols (a : Aux) (k : a.tm.K) : Finset (a.tm.Γ k) := by
  classical
  letI := a.tm.ΛFin
  letI := a.tm.σFin
  exact (Finset.univ.biUnion (fun l => pushed k (a.tm.m l))) ∪
    (if h : a.tm.k₀ = k then Finset.univ.image (fun b => h ▸ a.inputAlphabet.symm b) else ∅) ∪
    (if h : a.tm.k₁ = k then Finset.univ.image (fun b => h ▸ a.outputAlphabet.symm b) else ∅)

private def key (a : Aux) : a.tm.K → ℕ := number (@Finset.univ _ a.tm.kFin)
private def tag (a : Aux) : a.tm.Λ → ℕ := number (@Finset.univ _ a.tm.ΛFin)
private def varNo (a : Aux) : a.tm.σ → ℕ := number (@Finset.univ _ a.tm.σFin)
private def sym (a : Aux) (k : a.tm.K) := number (symbols a k)

private lemma key_inj (a : Aux) : Injective (key a) := by
  let _ := a.tm.kFin
  intro x y h
  exact number_inj Finset.univ (Finset.mem_univ x) (Finset.mem_univ y) h

private def readKeys (a : Aux) (k : a.tm.K) :
    Finset (a.tm.σ × Option (a.tm.Γ k)) :=
  (@Finset.univ _ a.tm.σFin) ×ˢ (symbols a k).insertNone

private def readKey (a : Aux) (k : a.tm.K) (p : a.tm.σ × Option (a.tm.Γ k)) :=
  (varNo a p.1,p.2.map (sym a k))

private lemma read_inj (a : Aux) (k : a.tm.K) :
    Set.InjOn (readKey a k) (↑(readKeys a k) : Set _) := by
  let _ := a.tm.σFin
  rintro ⟨s,o⟩ h ⟨t,p⟩ h' eq
  have h1 : varNo a s = varNo a t := congrArg Prod.fst eq
  have h2 : o.map (sym a k) = p.map (sym a k) := congrArg Prod.snd eq
  refine Prod.ext (number_inj Finset.univ (Finset.mem_univ s) (Finset.mem_univ t) h1) ?_
  change o = p
  have ho : o ∈ (symbols a k).insertNone := (Finset.mem_product.mp h).2
  have hp : p ∈ (symbols a k).insertNone := (Finset.mem_product.mp h').2
  cases o <;> cases p <;> simp at ho hp h2 ⊢
  exact number_inj _ ho hp h2

private def encode (a : Aux) : TM2.Stmt a.tm.Γ a.tm.Λ a.tm.σ → Op
  | .halt => .halt
  | .goto f => .jump (table (@Finset.univ _ a.tm.σFin) (varNo a) (tag a ∘ f))
  | .load f q => .setVar (table (@Finset.univ _ a.tm.σFin) (varNo a) (varNo a ∘ f)) (encode a q)
  | .branch f p q => .fork (table (@Finset.univ _ a.tm.σFin) (varNo a) f) (encode a p) (encode a q)
  | .push k f q => .push (key a k) (table (@Finset.univ _ a.tm.σFin) (varNo a)
      (sym a k ∘ f)) (encode a q)
  | .peek k f q => .read (key a k) false (table (readKeys a k) (readKey a k)
      (fun p => varNo a (f p.1 p.2))) (encode a q)
  | .pop k f q => .read (key a k) true (table (readKeys a k) (readKey a k)
      (fun p => varNo a (f p.1 p.2))) (encode a q)

private abbrev Stacks (a : Aux) := ∀ k, List (a.tm.Γ k)

private def MatchStack (a : Aux) (S : Stacks a) (z : Mem) : Prop :=
  ∀ k, (∀ x ∈ S k, x ∈ symbols a k) ∧ z (key a k) = (S k).map (sym a k)

private def Matches (a : Aux) (c : a.tm.Cfg) (r : State) : Prop :=
  r.1 = c.l.map (tag a) ∧ r.2.1 = varNo a c.var ∧ MatchStack a c.stk r.2.2

private lemma write_stack {a : Aux} {S : Stacks a} {z : Mem} (corr : MatchStack a S z)
    (k : a.tm.K) (ys : List (a.tm.Γ k)) (valid : ∀ y ∈ ys, y ∈ symbols a k) :
    MatchStack a (update S k ys) (update z (key a k) (ys.map (sym a k))) := by
  intro j
  by_cases h : j = k
  · subst j
    rw [update_self,update_self]
    exact ⟨valid,rfl⟩
  · have h' : key a j ≠ key a k := fun heq => h (key_inj a heq)
    rw [update_of_ne h,update_of_ne h']
    exact corr j

private lemma read_ok {a : Aux} {S : Stacks a} {z : Mem} (corr : MatchStack a S z)
    (k : a.tm.K) (s : a.tm.σ) (f : a.tm.σ → Option (a.tm.Γ k) → a.tm.σ) :
    get (table (readKeys a k) (readKey a k) (fun p => varNo a (f p.1 p.2)))
      (varNo a s,(z (key a k)).head?) = varNo a (f s (S k).head?) := by
  let _ := a.tm.σFin
  have valid : (s,(S k).head?) ∈ readKeys a k := by
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
    have h := (corr k).1
    cases eq : S k with
    | nil => simp
    | cons b bs =>
      have hb : b ∈ symbols a k := h b (by rw [eq]; simp)
      simpa using hb
  rw [(corr k).2,List.head?_map]
  exact table_get _ valid (read_inj a k)

private lemma fetch (a : Aux) {β : Type} [Inhabited β] (f : a.tm.σ → β) (s : a.tm.σ) :
    get (table (@Finset.univ _ a.tm.σFin) (varNo a) f) (varNo a s) = f s := by
  let _ := a.tm.σFin
  exact table_get f (Finset.mem_univ s) (number_inj Finset.univ)

private lemma simulate (a : Aux) (q : TM2.Stmt a.tm.Γ a.tm.Λ a.tm.σ)
    (s : a.tm.σ) (S : Stacks a) (z : Mem)
    (safe : ∀ k, @pushed _ _ _ a.tm.σFin _ k q ⊆ symbols a k)
    (corr : MatchStack a S z) :
    Matches a (TM2.stepAux q s S) (runOp (encode a q) (varNo a s) z) := by
  classical
  let _ := a.tm.σFin
  induction q generalizing s S z with
  | halt => exact ⟨rfl,rfl,corr⟩
  | goto f =>
    rw [encode,runOp,fetch]
    exact ⟨rfl,rfl,corr⟩
  | load f q ih =>
    rw [encode,runOp,fetch,TM2.stepAux]
    exact ih _ _ _ safe corr
  | branch f p q ip iq =>
    rw [encode,runOp,fetch,TM2.stepAux]
    cases h : f s with
    | false => exact iq s S z (fun k => (Finset.subset_union_right.trans (safe k))) corr
    | true => exact ip s S z (fun k => (Finset.subset_union_left.trans (safe k))) corr
  | push k f q ih =>
    rw [encode,runOp,fetch,TM2.stepAux,(corr k).2]
    have mem : f s ∈ symbols a k := by
      apply safe k
      simp only [pushed]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩))
    have sub (j) : pushed j q ⊆ symbols a j := by
      have h := safe j
      rw [pushed] at h
      exact Finset.subset_union_right.trans h
    exact ih _ _ _ sub (write_stack corr k (f s :: S k)
      (List.forall_mem_cons.mpr ⟨mem,(corr k).1⟩))
  | peek k f q ih =>
    rw [encode,runOp,read_ok corr,TM2.stepAux]
    exact ih _ _ _ safe corr
  | pop k f q ih =>
    have tm : ((S k).map (sym a k)).tail = (S k).tail.map (sym a k) := by
      cases S k <;> rfl
    rw [encode,runOp,read_ok corr,TM2.stepAux,if_pos rfl,(corr k).2,tm]
    exact ih _ _ _ safe (write_stack corr k _ (fun y hy => (corr k).1 y (List.mem_of_mem_tail hy)))

private structure Program where
  main : ℕ
  start : ℕ
  input : ℕ
  output : ℕ
  noBit : ℕ
  yesBit : ℕ
  yesOut : ℕ
  body : Finset (ℕ × Op)
  deriving Countable

private def compile (a : Aux) : Program where
  main := tag a a.tm.main
  start := varNo a a.tm.initialState
  input := key a a.tm.k₀
  output := key a a.tm.k₁
  noBit := sym a a.tm.k₀ (a.inputAlphabet.symm false)
  yesBit := sym a a.tm.k₀ (a.inputAlphabet.symm true)
  yesOut := sym a a.tm.k₁ (a.outputAlphabet.symm true)
  body := table (@Finset.univ _ a.tm.ΛFin) (tag a) (fun l => encode a (a.tm.m l))

private def next (p : Program) (r : State) : State :=
  match r.1 with
  | none => r
  | some l => runOp (get p.body l) r.2.1 r.2.2

private lemma tick (a : Aux) {c d : a.tm.Cfg} {r : State}
    (hr : Matches a c r) (h : a.tm.step c = some d) :
    Matches a d (next (compile a) r) := by
  classical
  let _ := a.tm.σFin
  let _ := a.tm.ΛFin
  rcases c with ⟨_ | l,s,S⟩
  · cases h
  have hd : TM2.stepAux (a.tm.m l) s S = d := Option.some.inj h
  subst d
  obtain ⟨label,state,corr⟩ := hr
  change r.1 = some (tag a l) at label
  have fetchBody : get (compile a).body (tag a l) = encode a (a.tm.m l) :=
    table_get _ (Finset.mem_univ l) (number_inj Finset.univ)
  unfold next
  rw [label]
  simp only [fetchBody,state]
  refine simulate a _ _ _ _ ?_ corr
  intro k x hx
  apply Finset.mem_union.mpr
  apply Or.inl
  apply Finset.mem_union.mpr
  exact Or.inl (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hx⟩)

private lemma follow (a : Aux) (k : ℕ) {c d : a.tm.Cfg} {r : State}
    (hr : Matches a c r)
    (h : (flip bind a.tm.step)^[k] (some c) = some d) :
    Matches a d ((next (compile a))^[k] r) := by
  induction k generalizing c r with
  | zero =>
    have eq : c = d := Option.some.inj h
    exact eq ▸ hr
  | succ k ih =>
    rw [iterate_succ_apply] at h ⊢
    change (flip bind a.tm.step)^[k] (a.tm.step c) = some d at h
    cases e : a.tm.step c with
    | none =>
      rw [e,iterate_fixed (show flip bind a.tm.step none = none from rfl)] at h
      contradiction
    | some c' =>
      rw [e] at h
      exact ih (tick a hr e) h

private def startCode (p : Program) (w : List Bool) : State :=
  (some p.main,p.start,
    fun k => if k = p.input then w.map (fun b => if b then p.yesBit else p.noBit) else [])

private lemma start_match (a : Aux) (w : List Bool) :
    Matches a (initList a.tm (w.map a.inputAlphabet.symm)) (startCode (compile a) w) := by
  classical
  refine ⟨rfl,rfl,?_⟩
  intro k
  by_cases same : k = a.tm.k₀
  · subst k
    have inp (b : Bool) : a.inputAlphabet.symm b ∈ symbols a a.tm.k₀ := by
      simp only [symbols]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))))
    have eq : (initList a.tm (w.map a.inputAlphabet.symm)).stk a.tm.k₀ =
        w.map a.inputAlphabet.symm := by simp [initList]
    rw [eq]
    constructor
    · intro x hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
      exact inp b
    · simp only [startCode,compile,List.map_map]
      apply List.map_congr_left
      intro b _
      cases b <;> rfl
  · have ne : key a k ≠ key a a.tm.k₀ := fun h => same (key_inj a h)
    simp [initList,same,startCode,compile,ne]

private def saysYes (p : Program) (w : List Bool) : Prop :=
  ∃ k : ℕ, let r := (next p)^[k] (startCode p w)
           r.1 = none ∧ r.2.2 p.output = [p.yesOut]

private lemma stops_equal (p : Program) (r : State) (i j : ℕ)
    (hi : ((next p)^[i] r).1 = none) (hj : ((next p)^[j] r).1 = none) :
    (next p)^[i] r = (next p)^[j] r := by
  have still (z : State) (h : z.1 = none) : next p z = z := by simp [next,h]
  calc
    _ = (next p)^[j+i] r := by rw [iterate_add_apply,iterate_fixed (still _ hi)]
    _ = _ := by rw [Nat.add_comm,iterate_add_apply,iterate_fixed (still _ hj)]

private lemma correct (a : Aux) (w : List Bool) (b : Bool)
    (h : TM2Outputs a.tm (w.map a.inputAlphabet.symm)
      (some [a.outputAlphabet.symm b])) : saysYes (compile a) w ↔ b = true := by
  classical
  have final := follow a h.steps (d := haltList a.tm [a.outputAlphabet.symm b])
    (start_match a w) h.evals_in_steps
  let r := startCode (compile a) w
  let z := (next (compile a))^[h.steps] r
  have stop : z.1 = none := final.1
  have out : z.2.2 (compile a).output =
      [sym a a.tm.k₁ (a.outputAlphabet.symm b)] := by
    have eq := (final.2.2 a.tm.k₁).2
    simp only [haltList] at eq
    exact eq
  constructor
  · rintro ⟨k,done,yes⟩
    have same := stops_equal (compile a) r k h.steps done stop
    have right : z.2.2 (compile a).output = [(compile a).yesOut] :=
      (congrArg (fun u : State => u.2.2 (compile a).output) same).symm.trans yes
    have member (v : Bool) : a.outputAlphabet.symm v ∈ symbols a a.tm.k₁ := by
      simp only [symbols]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩))
    have eq := (List.cons.inj (out.symm.trans right)).1
    exact a.outputAlphabet.symm.injective (number_inj _ (member b) (member true) eq)
  · rintro rfl
    exact ⟨h.steps,stop,out⟩

abbrev Test := List Bool × List Bool → Bool

lemma countTests : Countable {f : Test // IsPolyTime f} := by
  classical
  have cover (t : {f : Test // IsPolyTime f}) :
      ∃ p : Program, ∀ x, saysYes p (bitEncode x) ↔ t.val x = true := by
    obtain ⟨f,⟨h⟩⟩ := t
    let g := h.toTM2ComputableInTime.toTM2Computable
    refine ⟨compile g.toTM2ComputableAux,?_⟩
    intro x
    exact correct g.toTM2ComputableAux (bitEncode x) (f x) (g.outputsFun x)
  choose code spec using cover
  have inj : Injective code := by
    intro s t eq
    apply Subtype.ext
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [← spec s x,← spec t x,eq]
  exact inj.countable

lemma countPolys : Countable (Polynomial ℕ) := by
  classical
  let fields := fun (p : Polynomial ℕ) => p.support.image (fun i => (i,p.coeff i))
  have reflect (p q : Polynomial ℕ) (eq : fields p = fields q) (i : ℕ) (h : p.coeff i ≠ 0) :
      p.coeff i = q.coeff i := by
    have mem : (i,p.coeff i) ∈ fields p :=
      Finset.mem_image.mpr ⟨i,Polynomial.mem_support_iff.mpr h,rfl⟩
    rw [eq] at mem
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp mem
    have e : j = i := congrArg Prod.fst hj
    subst j
    exact (congrArg Prod.snd hj).symm
  have inj : Injective fields := by
    intro p q h
    apply Polynomial.ext
    intro i
    by_cases hp : p.coeff i = 0
    · by_cases hq : q.coeff i = 0
      · exact hp.trans hq.symm
      exact (reflect q p h.symm i hq).symm
    exact reflect p q h i hp
  exact inj.countable

lemma countNP : Countable {L : DecisionProblem // L ∈ NP} := by
  let _ := countTests
  let _ := countPolys
  let Desc := {f : Test // IsPolyTime f} × Polynomial ℕ
  have pick (L : {L : DecisionProblem // L ∈ NP}) :
      ∃ d : Desc, ∀ x, L.val x ↔ ∃ w : List Bool, w.length ≤ d.2.eval x.length ∧ d.1.val (x,w) := by
    obtain ⟨q,R,h,ok⟩ := L.property
    exact ⟨(⟨R,h⟩,q),ok⟩
  choose desc correct using pick
  have inj : Injective desc := by
    intro L G eq
    apply Subtype.ext
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [correct L,correct G,eq]
  exact inj.countable

lemma enumerate_tests (inh : ∃ f : Test, IsPolyTime f) :
    ∃ (T : ℕ → Test) (P : ℕ → Polynomial ℕ),
      (∀ i, IsPolyTime (T i)) ∧
      ∀ test : Test, IsPolyTime test → ∀ p : Polynomial ℕ, ∃ i, T i = test ∧ P i = p := by
  let _ := countTests
  let _ := countPolys
  obtain ⟨f,hf⟩ := inh
  let _ : Nonempty {f : Test // IsPolyTime f} := ⟨⟨f,hf⟩⟩
  obtain ⟨seq,onto⟩ := exists_surjective_nat ({f : Test // IsPolyTime f} × Polynomial ℕ)
  refine ⟨fun i => (seq i).1.val,fun i => (seq i).2,fun i => (seq i).1.property,?_⟩
  intro test ht p
  obtain ⟨i,hi⟩ := onto (⟨test,ht⟩,p)
  exact ⟨i,congrArg (fun q => q.1.val) hi,congrArg Prod.snd hi⟩

end

end OMA.ProgramCount

namespace OMA.ProgramCount

open ComplexityTheory OMA.Slice OMA.FiniteVerifier

/-- An exhaustive list of the admissible requests, all met by the same
language. Every finite prefix is even met by an NP truncation of it. -/
lemma exhaustive_prefixes :
    ∃ (T : ℕ → Test) (P : ℕ → Polynomial ℕ) (L : DecisionProblem) (len : ℕ → ℕ),
      (∀ i, IsPolyTime (T i)) ∧
      (∀ t : Test, IsPolyTime t → ∀ p : Polynomial ℕ, ∃ i, T i = t ∧ P i = p) ∧
      StrictMono len ∧ (∀ i, Fits (T i) (P i) (len i) L) ∧
      ∀ k : ℕ, truncated L (len k) ∈ NP ∧
        ∀ i ≤ k, Fits (T i) (P i) (len i) (truncated L (len k)) := by
  obtain ⟨T,P,fast,cover⟩ := enumerate_tests ⟨_,false_time⟩
  obtain ⟨L,len,inc,ok,pre⟩ := sequence_prefix T P
  exact ⟨T,P,L,len,fast,cover,inc,ok,pre⟩

lemma exhaustive_scores :
    ∃ L : DecisionProblem, ∀ t : Test, IsPolyTime t → ∀ p : Polynomial ℕ,
      ∃ n : ℕ, Fits t p n L := by
  obtain ⟨T,P,L,len,_,cover,_,ok,_⟩ := exhaustive_prefixes
  refine ⟨L,?_⟩
  intro t ht p
  obtain ⟨i,rfl,rfl⟩ := cover t ht p
  exact ⟨len i,ok i⟩

/-- A predictor copying the target on the second component has maximal
score in every column. No complexity bound is assumed on this predictor. -/
lemma cannot_copy (L : DecisionProblem) (p : Polynomial ℕ) (n : ℕ) :
    ¬ Fits (fun t => L t.2) p n L := by
  intro hit
  obtain ⟨U,B,words,size,rows,count,low⟩ := hit
  let m := 6*(n+1)
  have pos : 0 < m := by unfold m; omega
  have hB : 0 < B.card := by
    rw [count]
    exact Nat.mul_pos (Nat.mul_pos pos pos) (Nat.succ_pos _)
  have hU : 0 < U.card :=
    Finset.card_pos.mpr ⟨[], (words []).mpr (Nat.zero_le _)⟩
  let test := fun t : List Bool × List Bool => L t.2
  let cost := fun D : Finset (List Bool) =>
    OMA.Slice.score test m U B (fun y => decide (y ∈ D))
  have total : (∑ D ∈ B.powerset, cost D) =
      B.powerset.card * (U.card * m^B.card) := by
    dsimp only [cost,OMA.Slice.score]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ U, (2*m)^B.card := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact OMA.Slice.column_mean m pos B (fun y => test (a,y))
      _ = _ := by
        rw [Finset.sum_const,smul_eq_mul,Finset.card_powerset,mul_pow,Nat.mul_left_comm U.card]
  have val : OMA.Slice.score test m U B L = U.card * (m+1)^B.card := by
    calc
      _ = ∑ _a ∈ U, (m+1)^B.card := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl ?_
        intro y hy'
        exact if_pos rfl
      _ = _ := by rw [Finset.sum_const,smul_eq_mul]
  have bound : OMA.Slice.score test m U B L ≤ U.card * m^B.card :=
    Nat.le_of_mul_le_mul_left (le_trans low total.le) (Finset.card_pos.mpr B.powerset_nonempty)
  rw [val] at bound
  have strict : m^B.card < (m+1)^B.card := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    rw [hj,pow_succ,pow_succ]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m) (Nat.pow_pos pos))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) _))
  exact Nat.not_lt_of_le bound (Nat.mul_lt_mul_of_pos_left strict hU)

/-- Cover all eligible requests, and also insert an unrestricted copy
test for every NP language. Each finite prefix has an NP realization.
No single NP language can realize the whole sequence. -/
lemma unrestricted_obstruction :
    ∃ (T : ℕ → Test) (P : ℕ → Polynomial ℕ),
      (∀ t : Test, IsPolyTime t → ∀ p : Polynomial ℕ, ∃ i, T i = t ∧ P i = p) ∧
      (∀ L : DecisionProblem, (∀ i, ∃ n, Fits (T i) (P i) n L) → L ∉ NP) := by
  let _ := countTests
  let _ := countPolys
  let _ := countNP
  let A := {t : Test // IsPolyTime t} × Polynomial ℕ
  let B := {L : DecisionProblem // L ∈ NP}
  let _ : Nonempty (A ⊕ B) := ⟨Sum.inl (⟨_,false_time⟩,0)⟩
  obtain ⟨seq,onto⟩ := exists_surjective_nat (A ⊕ B)
  let T : ℕ → Test := fun i =>
    Sum.elim (fun q : A => q.1.val) (fun G : B => fun t => G.val t.2) (seq i)
  let P : ℕ → Polynomial ℕ := fun i =>
    Sum.elim (fun q : A => q.2) (fun _ : B => 0) (seq i)
  refine ⟨T,P,?_,?_⟩
  · intro t ht p
    obtain ⟨i,hi⟩ := onto (Sum.inl (⟨t,ht⟩,p))
    exact ⟨i,by unfold T; rw [hi]; rfl,by unfold P; rw [hi]; rfl⟩
  intro L wins mem
  obtain ⟨i,hi⟩ := onto (Sum.inr ⟨L,mem⟩)
  obtain ⟨n,hit⟩ := wins i
  have h : T i = (fun t => L t.2) := by unfold T; rw [hi]; rfl
  rw [h] at hit
  exact cannot_copy L (P i) n hit

/-- A counterexample to inferring NP membership from the admissible
score inequalities alone. It does not exclude a different NP witness. -/
lemma scores_outside_NP :
    ∃ L : DecisionProblem, L ∉ NP ∧
      ∀ t : Test, IsPolyTime t → ∀ p : Polynomial ℕ, ∃ n : ℕ, Fits t p n L := by
  obtain ⟨T,P,cover,excludes⟩ := unrestricted_obstruction
  obtain ⟨L,len,_,ok⟩ := OMA.Slice.simultaneous T P
  refine ⟨L,excludes L (fun i => ⟨len i,ok i⟩),?_⟩
  intro t ht p
  obtain ⟨i,rfl,rfl⟩ := cover t ht p
  exact ⟨len i,ok i⟩

end OMA.ProgramCount

namespace OMA.FiniteVerifier

open OMA.Slice

/-- Changing the first input bit from false to true can never change
the answer from false to true, independently for every advice word. -/
def Decreasing (t : List Bool × List Bool → Bool) : Prop :=
  ∀ a w : List Bool, t (a,true :: w) = true → t (a,false :: w) = true

lemma fits_splice (test : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (n N : ℕ) (L : DecisionProblem) (h : n ≤ N) (win : OMA.Slice.Fits test p n L) :
    OMA.Slice.Fits test p n (splice L N) := by
  obtain ⟨U,B,words,size,rows,count,low⟩ := win
  refine ⟨U,B,words,size,rows,count,?_⟩
  have eq : OMA.Slice.score test (6*(n+1)) U B (splice L N) =
      OMA.Slice.score test (6*(n+1)) U B L := by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.prod_congr rfl ?_
    intro y hy
    have short : y.length ≤ N := le_trans (rows y hy).le h
    rw [splice,if_pos short]
  exact le_trans (Nat.mul_le_mul_left _ eq.le) low

lemma paired (L : DecisionProblem) (N : ℕ) (t : List Bool × List Bool → Bool)
    (ht : Decreasing t) (p : Polynomial ℕ) (K : ℕ) :
    ∃ n : ℕ, K < n ∧ Fits t p n (splice L N) := by
  let M : Polynomial ℕ := 6 * (X+1)
  obtain ⟨n,hn,hroom⟩ := room (M*M*((p+2)^2+1)) (N+K+1)
  cases n with
  | zero => omega
  | succ k =>
    let n := k+1
    let m := 6 * (n+1)
    let z := (p.eval n + 2)^2
    let r := 3 * (n+1) * m * (z+1)
    have pos : 0 < m := by unfold m; omega
    have double : r*2 = m*m*(z+1) := by unfold r m; ring
    have cap : m*m*(z+1) ≤ 2^(k+1) := by
      simpa only [M,m,n,z,eval_mul,eval_add,eval_X,eval_one,eval_pow,eval_ofNat] using hroom
    have half : r ≤ 2^k := by rw [← double,pow_succ] at cap; omega
    obtain ⟨U,mem,size⟩ := pool z
    obtain ⟨Y,hy,sy⟩ := words k
    obtain ⟨W,sub,num⟩ := Finset.exists_subset_card_eq (le_trans half sy.ge)
    let bit : List Bool × Bool → List Bool := fun u => u.2 :: u.1
    have inj : Injective bit := by
      rintro ⟨w,a⟩ ⟨v,b⟩ eq
      have h : a = b ∧ w = v := List.cons.inj eq
      exact Prod.ext h.2 h.1
    let B := (W ×ˢ (Finset.univ : Finset Bool)).image bit
    have count : B.card = r*2 := by
      unfold B
      rw [Finset.card_image_of_injective _ inj,Finset.card_product,
          Finset.card_univ,Fintype.card_bool,num]
    refine ⟨n,by unfold n; omega,U,B,mem,size,?_,count.trans double,?_⟩
    · intro y h
      obtain ⟨⟨w,b⟩,hw,rfl⟩ := Finset.mem_image.mp h
      have len := (hy w).mp (sub (Finset.mem_product.mp hw).1)
      simp [bit,n,len]
    have each (a : List Bool) :
        (∏ y ∈ B, if t (a,y) = splice L N y then m+1 else m-1) ≤ m^B.card := by
      rw [count,Nat.mul_comm r,pow_mul,← num,← Finset.prod_const]
      unfold B
      rw [Finset.prod_image inj.injOn,Finset.prod_product]
      refine Finset.prod_le_prod (by intros; exact Nat.zero_le _) ?_
      intro w hw
      have len := (hy w).mp (sub hw)
      have long (b : Bool) : ¬ (b :: w).length ≤ N := by rw [List.length_cons,len]; omega
      have rule (b : Bool) : splice L N (b :: w) = b := by rw [splice,if_neg (long b)]; rfl
      have pair := ht a w
      rw [show (Finset.univ : Finset Bool) = {false,true} by decide,Finset.prod_insert
        (by decide : false ∉ ({true} : Finset Bool)),Finset.prod_singleton]
      simp only [bit,rule]
      cases e : t (a,false :: w) <;> cases f : t (a,true :: w) <;>
        simp [e,f] at pair ⊢ <;> nlinarith [Nat.sub_add_cancel pos]
    have bound : score t m U B (splice L N) ≤ U.card * m^B.card := by
      calc
        _ ≤ ∑ _a ∈ U, m^B.card := Finset.sum_le_sum (fun a _ => each a)
        _ = _ := by rw [Finset.sum_const,smul_eq_mul]
    refine le_trans (Nat.mul_le_mul_left _ bound) ?_
    unfold score
    rw [Finset.sum_comm]
    apply le_of_eq
    symm
    calc
      _ = ∑ _a ∈ U, (2*m)^B.card := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact column_mean m pos B (fun y => t (a,y))
      _ = _ := by
        rw [Finset.sum_const,smul_eq_mul,Finset.card_powerset,mul_pow,Nat.mul_left_comm U.card]

end OMA.FiniteVerifier

namespace OMA.FiniteVerifier

open OMA.Slice

/-- For a fixed finite exception list the very same NP language handles
the unbounded family of decreasing requests, at arbitrarily large lengths. -/
lemma finite_plus_decreasing (S : List ((List Bool × List Bool → Bool) × Polynomial ℕ)) :
    ∃ G : DecisionProblem, G ∈ NP ∧
      (∀ t ∈ S, ∃ n, Fits t.1 t.2 n G) ∧
      (∀ t : List Bool × List Bool → Bool, Decreasing t →
        ∀ p : Polynomial ℕ, ∀ K : ℕ, ∃ n : ℕ, K < n ∧ Fits t p n G) := by
  let task := fun i : ℕ => S[i]?.getD ((fun _ => false),0)
  obtain ⟨L,len,inc,hits⟩ := simultaneous (fun i => (task i).1) (fun i => (task i).2)
  let N := len S.length
  refine ⟨splice L N,splice_mem_NP L N,?_,paired L N⟩
  intro t ht
  obtain ⟨i,hi,same⟩ := List.getElem_of_mem ht
  have eq : task i = t := by simp [task,List.getElem?_eq_getElem hi,same]
  have win := fits_splice _ _ _ N L (inc.monotone hi.le) (hits i)
  change Fits (task i).1 (task i).2 (len i) _ at win
  rw [eq] at win
  exact ⟨len i,win⟩

end OMA.FiniteVerifier


namespace OMA.FiniteVerifier

open OMA.Slice

/-- A single polynomial-time test which recognizes the tail rule of
every splice, independent of both the cutoff and the finite table. -/
def readHead (t : List Bool × List Bool) : Bool := t.2.headD false

private def secondBit : DecisionProblem := fun w => (w.drop 1).headD false

private def skipAdvice : Stmt :=
  .pop false (fun _ o => o)
    (.branch (fun v => v.getD false)
      (.pop false (fun _ _ => none) (.goto (fun _ => false)))
      (scan 2 secondBit))

private theorem skip_correct (u w : List Bool) :
    (flip bind (machine skipAdvice).step)^[u.length+1]
      (some { l := some false, var := none, stk := mkStk (delimit u ++ w) [] }) =
      some { l := some true, var := none, stk := mkStk (w.drop 2) [secondBit (w.take 2)] } := by
  induction u with
  | nil =>
    have h := scanned 2 secondBit w (some false)
    change some (TM2.stepAux skipAdvice none (mkStk (false :: w) [])) = _
    simp only [skipAdvice,TM2.stepAux,mkStk,List.head?_cons,List.tail_cons,
      Option.getD_some,cond_false,putInput]
    exact congrArg some h
  | cons b u ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have h : flip bind (machine skipAdvice).step
        (some { l := some false, var := none, stk := mkStk (delimit (b::u) ++ w) [] }) =
        some { l := some false, var := none, stk := mkStk (delimit u ++ w) [] } := by
      change some (TM2.stepAux skipAdvice none (mkStk (true :: b :: (delimit u ++ w)) [])) = _
      simp only [skipAdvice,TM2.stepAux,mkStk,List.head?_cons,List.tail_cons,
        Option.getD_some,cond_true,putInput]
      rfl
    rw [h]
    exact ih

lemma readHead_time : IsPolyTime readHead := by
  refine ⟨{ tm := machine skipAdvice, inputAlphabet := Equiv.refl Bool,
            outputAlphabet := Equiv.refl Bool, time := X+2, outputsFun := fun t => ?_ }⟩
  change TM2OutputsInTime (machine skipAdvice) (List.map id (bitEncode t))
    (some (List.map id [readHead t])) ((X + 2).eval (bitEncode t).length)
  erw [List.map_id,List.map_id]
  rcases t with ⟨a,y⟩
  let u := bitEncode a
  let w := bitEncode y
  let b := readHead (a,y)
  have bit : secondBit (w.take 2) = b := by cases y <;> rfl
  have start : initList (machine skipAdvice) (bitEncode (a,y)) =
      { l := some false, var := none, stk := mkStk (delimit u ++ w) [] } := by
    simp only [initList,machine]
    congr 1
    funext k
    cases k <;> rfl
  have finish : haltList (machine skipAdvice) [b] =
      { l := none, var := none, stk := mkStk [] [b] } := by
    simp only [haltList,machine]
    congr 1
    funext k
    cases k <;> rfl
  let k := (w.drop 2).length+1 + (u.length+1)
  have h : (flip bind (machine skipAdvice).step)^[k]
      (some (initList (machine skipAdvice) (bitEncode (a,y)))) =
      some (haltList (machine skipAdvice) [b]) := by
    unfold k
    rw [start,finish,Function.iterate_add_apply,skip_correct,bit]
    exact drain skipAdvice _ _ none
  refine ⟨⟨k,h⟩,?_⟩
  change k ≤ (X + 2 : Polynomial ℕ).eval (delimit u ++ w).length
  simp only [k,List.length_drop,eval_add,eval_X,eval_ofNat,List.length_append,length_delimit]
  omega

lemma splice_fails (L : DecisionProblem) (N K : ℕ) (h : K ≤ N) :
    ¬ ∃ n : ℕ, Fits readHead (C (2^N)) n (splice L K) := by
  rintro ⟨n,hit⟩
  obtain ⟨U,B,words,size,rows,count,low⟩ := hit
  let m := 6*(n+1)
  have pos : 0 < m := by unfold m; omega
  have many : 2^N < B.card := by
    rw [count,Polynomial.eval_C]
    have p : 0 < m*m := Nat.mul_pos pos pos
    have start : 2^N < (2^N+2)^2+1 := by nlinarith
    exact lt_of_lt_of_le start (Nat.le_mul_of_pos_left _ p)
  obtain ⟨Y,hy,sy⟩ := OMA.Slice.words n
  have le : B.card ≤ 2^n := by
    rw [← sy]
    exact Finset.card_le_card (fun y h => (hy y).mpr (rows y h))
  have big : N < n := by
    by_contra bad
    exact Nat.not_lt_of_le (le_trans le (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt bad))) many
  let G : DecisionProblem := fun x => x.headD false
  apply OMA.ProgramCount.cannot_copy G (C (2^N)) n
  refine ⟨U,B,words,size,rows,count,?_⟩
  have eq : score readHead m U B G = score readHead m U B (splice L K) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.prod_congr rfl ?_
    intro y hy'
    have long : ¬ y.length ≤ K := by rw [rows y hy']; omega
    rw [splice,if_neg long]
  exact le_trans (Nat.mul_le_mul_left _ eq.le) low

end OMA.FiniteVerifier


open OMA.FiniteVerifier in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro S
  obtain ⟨G,mem,hits,_⟩ := finite_plus_decreasing S
  exact ⟨G,mem,hits⟩
