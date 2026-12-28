import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- The finite construction, splice machine, and fits_splice come from
-- the verified OpenMaths finite-verifier H2 in commit fe50577.
-- The matched pairs and polynomial-rise bounds below are new.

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

open OMA.Slice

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

end OMA.FiniteVerifier

/- Sampling without replacement. The sum is over ordered sequences of
distinct elements. All weights and normalizers are natural numbers. -/

namespace OMA.WithoutReplacement

open Finset

variable {α β : Type} [DecidableEq β]

def mass (f : β → ℕ) (W : Finset β) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ x ∈ W, f x * mass f (W.erase x) n

lemma swap (W : Finset β) (f : β → β → ℕ) :
    (∑ x ∈ W, ∑ y ∈ W.erase x, f x y) =
      ∑ y ∈ W, ∑ x ∈ W.erase y, f x y := by
  simp only [← filter_ne',sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => by
    by_cases h : x = y
    · subst y
      rfl
    · simp [h,Ne.symm h]))

lemma commute (W : Finset β) (x y : β) :
    (W.erase x).erase y = (W.erase y).erase x := by
  ext z
  simp only [mem_erase]
  tauto

lemma erase_sum (f : β → ℕ) (W : Finset β) (n : ℕ) :
    (∑ x ∈ W, mass f (W.erase x) n) = (W.card-n)*mass f W n := by
  induction n generalizing W with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass]
    rw [swap, mul_sum]
    apply sum_congr rfl
    intro y hy
    have comm (x : β) : (W.erase x).erase y = (W.erase y).erase x := commute _ _ _
    simp_rw [comm]
    rw [← mul_sum,ih,card_erase_of_mem hy, Nat.mul_left_comm]
    rw [Nat.sub_sub,Nat.add_comm 1 n]

lemma reverse_order (f : β → ℕ) (W : Finset β) (n : ℕ)
    (x y : β) (hx : x ∈ W) (hy : y ∈ W) (order : f x ≤ f y) :
    mass f (W.erase y) n ≤ mass f (W.erase x) n := by
  by_cases same : x = y
  · subst y; exact le_rfl
  induction n generalizing W with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,mass]
    have a := sum_erase_add (W.erase y) (fun z => f z * mass f ((W.erase y).erase z) n)
      (mem_erase.mpr ⟨same,hx⟩)
    have b := sum_erase_add (W.erase x) (fun z => f z * mass f ((W.erase x).erase z) n)
      (mem_erase.mpr ⟨Ne.symm same,hy⟩)
    rw [← a,← b,commute W y x]
    apply Nat.add_le_add _ (Nat.mul_le_mul_right _ order)
    apply sum_le_sum
    intro z hz
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    obtain ⟨zx,zw⟩ := mem_erase.mp hz
    rw [commute W y z,commute W x z]
    exact Nat.mul_le_mul_left _ (ih (W.erase z) (mem_erase.mpr ⟨Ne.symm zx,hx⟩)
      (mem_erase.mpr ⟨Ne.symm zy,hy⟩))

omit [DecidableEq β] in
lemma opposite (W : Finset β) (f g : β → ℕ)
    (rev : ∀ x ∈ W, ∀ y ∈ W, f x ≤ f y → g y ≤ g x) :
    W.card * (∑ x ∈ W, f x * g x) ≤ (∑ x ∈ W, f x) * (∑ x ∈ W, g x) := by
  have pair (x : β) (hx : x ∈ W) (y : β) (hy : y ∈ W) :
      f x * g x + f y * g y ≤ f x * g y + f y * g x := by
    rcases le_total (f x) (f y) with lo|lo
    · nlinarith only [lo,rev x hx y hy lo]
    · nlinarith only [lo,rev y hy x hx lo]
  have both := sum_le_sum (fun x hx => sum_le_sum (fun y hy => pair x hx y hy))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← sum_mul] at both
  omega

lemma product_mean (f : β → ℕ) (W : Finset β) (M : ℕ)
    (avg : (∑ x ∈ W, f x) ≤ W.card*M) (n : ℕ) :
    mass f W n ≤ mass (fun _ => 1) W n * M^n := by
  by_cases pos : 0 < W.card
  · induction n with
    | zero => simp [mass]
    | succ n ih =>
      have one : mass (fun _ : β => 1) W (n+1) = (W.card-n)*mass (fun _ => 1) W n := by
        rw [mass]
        simpa only [one_mul] using erase_sum (fun _ => 1) W n
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [one,mass]
      have neg := opposite W f (fun x => mass f (W.erase x) n)
        (fun x hx y hy => reverse_order f W n x y hx hy)
      rw [erase_sum] at neg
      refine le_trans neg ?_
      calc
        _ ≤ W.card*M * ((W.card-n)*(mass (fun _ => 1) W n*M^n)) :=
          Nat.mul_le_mul avg (Nat.mul_le_mul_left _ ih)
        _ = _ := by rw [pow_succ]; ring
  · have eq := card_eq_zero.mp (Nat.eq_zero_of_not_pos pos)
    subst W
    cases n <;> simp [mass]

lemma choose_weighted (U : Finset α) (f : α → β → ℕ) (b : ℕ) (n : ℕ)
    (W : Finset β) (w : α → ℕ) (room : n ≤ W.card)
    (avg : (∑ a ∈ U, w a * mass (f a) W n) ≤ mass (fun _ => 1) W n * b) :
    ∃ S ⊆ W, S.card = n ∧ (∑ a ∈ U, w a * ∏ x ∈ S, f a x) ≤ b := by
  induction n generalizing W w with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_⟩
    simpa [mass] using avg
  | succ n ih =>
    let cost := fun x => ∑ a ∈ U, (w a * f a x) * mass (f a) (W.erase x) n
    have total : (∑ x ∈ W, cost x) ≤ ∑ x ∈ W, mass (fun _ => 1) (W.erase x) n * b := by
      unfold cost
      rw [sum_comm,← sum_mul]
      simpa only [mass,one_mul,mul_sum,Nat.mul_assoc] using avg
    have pick : ∃ x ∈ W, cost x ≤ mass (fun _ => 1) (W.erase x) n * b := by
      by_contra none
      apply (Nat.not_lt_of_le total)
      apply sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < W.card))
      intro x hx
      exact Nat.lt_of_not_ge (fun h => none ⟨x,hx,h⟩)
    obtain ⟨x,hx,bound⟩ := pick
    obtain ⟨S,sub,count,low⟩ := ih (W.erase x) (fun a => w a * f a x)
      (by rw [card_erase_of_mem hx]; omega) bound
    have fresh : x ∉ S := fun h => notMem_erase x W (sub h)
    refine ⟨insert x S,insert_subset_iff.mpr ⟨hx,sub.trans (erase_subset _ _)⟩,
      by rw [card_insert_of_notMem fresh,count],?_⟩
    simpa only [prod_insert fresh,Nat.mul_assoc] using low

lemma select_rows (U : Finset α) (W : Finset β) (pay : α → β → ℕ) (M : ℕ)
    (avg : ∀ a ∈ U, (∑ w ∈ W, pay a w) ≤ W.card*M) (r : ℕ) (big : r ≤ W.card) :
    ∃ S ⊆ W, S.card = r ∧ (∑ a ∈ U, ∏ w ∈ S, pay a w) ≤ U.card * M^r := by
  have bound : (∑ a ∈ U, mass (pay a) W r) ≤ mass (fun _ => 1) W r * (U.card * M^r) := by
    calc
      _ ≤ ∑ _a ∈ U, mass (fun _ => 1) W r * M^r :=
        sum_le_sum (fun a ha => product_mean (pay a) W M (avg a ha) r)
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  simpa only [one_mul] using choose_weighted U pay (U.card*M^r) r W (fun _ => 1) big
    (by simpa only [one_mul] using bound)

end OMA.WithoutReplacement


namespace OMA.MatchedRows

open Finset OMA.Slice

lemma signed_average {α : Type} (W : Finset α) (m : ℕ) (pos : 1 ≤ m)
    (p q : α → Bool) :
    (∑ w ∈ W, (if p w = false then m+1 else m-1) *
      (if q w = true then m+1 else m-1)) ≤ W.card * m^2 ↔
      2*(m+1) * (W.filter (fun w => p w = false ∧ q w = true)).card ≤
        W.card + 2*(m-1) * (W.filter (fun w => p w = true ∧ q w = false)).card := by
  let pay := fun w => (if p w = false then m+1 else m-1) *
    (if q w = true then m+1 else m-1)
  have identity (w : α) :
      pay w + 1 + (if p w = true ∧ q w = false then 2*(m-1) else 0) =
        m^2 + (if p w = false ∧ q w = true then 2*(m+1) else 0) := by
    have one : m-1+1 = m := Nat.sub_add_cancel pos
    cases hp : p w <;> cases hq : q w <;>
      simp [pay,hp,hq] <;> nlinarith only [one,congrArg (fun x => m*x) one,
        congrArg (fun x => x*x) one]
  have total := sum_congr (s₁ := W) rfl (fun w _ => identity w)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at total
  rw [Nat.mul_comm (2*(m+1)),Nat.mul_comm (2*(m-1))]
  unfold pay at total
  omega

lemma match_fits (L : DecisionProblem) (t : List Bool × List Bool → Bool)
    (p : Polynomial ℕ) (n : ℕ) (W : Finset (List Bool)) (f : List Bool × Bool → List Bool)
    (big : (6*(n+1))*(6*(n+1))*((p.eval n+2)^2+1) ≤ 2*W.card)
    (inj : Set.InjOn f ↑(W ×ˢ (Finset.univ : Finset Bool)))
    (pair : ∀ w ∈ W, ∀ b, (f (w,b)).length = n ∧ L (f (w,b)) = b)
    (mean : ∀ a : List Bool, a.length ≤ (p.eval n+2)^2 →
      (∑ w ∈ W, (if t (a,f (w,false)) = false then 6*(n+1)+1 else 6*(n+1)-1) *
        (if t (a,f (w,true)) = true then 6*(n+1)+1 else 6*(n+1)-1)) ≤ W.card*(6*(n+1))^2) :
    Fits t p n L := by
  let m := 6*(n+1)
  let z := (p.eval n+2)^2
  let r := 3*(n+1)*m*(z+1)
  have pos : 1 ≤ m := by unfold m; omega
  have twice : 2*r = m*m*(z+1) := by unfold r m; ring
  obtain ⟨U,mem,size⟩ := pool z
  let pay := fun a w =>
    (if t (a,f (w,false)) = false then m+1 else m-1) *
    (if t (a,f (w,true)) = true then m+1 else m-1)
  have avg : ∀ a ∈ U, (∑ w ∈ W, pay a w) ≤ W.card*m^2 :=
    fun a ha => mean a ((mem a).mp ha)
  have enough : m*m*(z+1) ≤ 2*W.card := big
  rw [← twice] at enough
  obtain ⟨S,sub,count,low⟩ :=
    OMA.WithoutReplacement.select_rows U W pay (m^2) avg r (by omega)
  let B := (S ×ˢ (Finset.univ : Finset Bool)).image f
  have injS : Set.InjOn f ↑(S ×ˢ (Finset.univ : Finset Bool)) := by
    apply inj.mono
    intro x hx
    exact mem_product.mpr ⟨sub (mem_product.mp hx).1,mem_univ _⟩
  have num : B.card = 2*r := by
    unfold B
    rw [card_image_of_injOn injS,card_product,count,card_univ,Fintype.card_bool,Nat.mul_comm]
  refine ⟨U,B,mem,size,?_,num.trans twice,?_⟩
  · intro y hy
    obtain ⟨⟨w,b⟩,hw,rfl⟩ := mem_image.mp hy
    exact (pair w (sub (mem_product.mp hw).1) b).1
  have scoreBound : score t m U B L ≤ U.card*m^B.card := by
    rw [num,pow_mul]
    refine le_trans (le_of_eq ?_) low
    apply sum_congr rfl
    intro a _
    unfold B
    rw [prod_image injS,prod_product]
    apply prod_congr rfl
    intro w hw
    rw [show (univ : Finset Bool) = {false,true} by decide,
      prod_insert (by decide : false ∉ ({true} : Finset Bool)),prod_singleton,
      (pair w (sub hw) false).2,(pair w (sub hw) true).2]
  refine le_trans (Nat.mul_le_mul_left _ scoreBound) ?_
  unfold score
  rw [sum_comm]
  apply le_of_eq
  symm
  calc
    _ = ∑ _a ∈ U, (2*m)^B.card := by
      apply sum_congr rfl
      exact fun a _ => column_mean m pos B (fun y => t (a,y))
    _ = _ := by rw [sum_const,smul_eq_mul,card_powerset,mul_pow,Nat.mul_left_comm U.card]

end OMA.MatchedRows


namespace OMA.Excess

open Finset OMA.Slice

/-- An integer form of the first two terms in the binomial expansion. -/
lemma growth (x s : ℕ) : x^s * (x+(s+1)) ≤ (x+1)^(s+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ x, pow_succ (x+1) (s+1)]
    refine le_trans ?_ (Nat.mul_le_mul_right (x+1) ih)
    rw [Nat.mul_assoc,Nat.mul_assoc (x^s)]
    exact Nat.mul_le_mul_left _ (by nlinarith)

/-- A block of 2(m+1) pairs pays for one extra agreement. -/
lemma block (m : ℕ) (hm : 1 ≤ m) :
    (m+1)^(2*(m+1)+1) * (m-1)^(2*(m+1)-1) ≤ m^(2*(2*(m+1))) := by
  let x := (m+1)*(m-1)
  let s := 2*m+1
  have one := Nat.sub_add_cancel hm
  have scale : x+1 = m^2 := by
    unfold x
    nlinarith [congrArg (fun i => m*i) one]
  have top : x+(s+1) = (m+1)^2 := by
    unfold s
    nlinarith [scale]
  have h := growth x s
  rw [top,scale,← pow_mul] at h
  rw [show 2*(m+1)-1 = s by unfold s; omega,
    show 2*(m+1)+1 = s+2 by unfold s; omega,
    show 2*(m+1) = s+1 by unfold s; omega, pow_add]
  unfold x at h
  rw [mul_pow] at h
  rwa [Nat.mul_right_comm]

lemma weight (m r c d : ℕ) (hm : 1 ≤ m) (size : c+d = 2*r)
    (cap : 2*(m+1)*(c-r) ≤ r) :
    (m+1)^c * (m-1)^d ≤ m^(2*r) := by
  have base : (m+1)*(m-1) ≤ m^2 := by
    have one := Nat.sub_add_cancel hm
    nlinarith [congrArg (fun i => m*i) one]
  by_cases low : c ≤ r
  · calc
      _ = (m+1)^c * ((m-1)^(r-c) * (m-1)^r) := by rw [← pow_add,show r-c+r=d by omega]
      _ ≤ (m+1)^c * ((m+1)^(r-c) * (m-1)^r) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = ((m+1)*(m-1))^r := by rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le low,mul_pow]
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left base _
  let b := 2*(m+1)
  let e := c-r
  let k := r-b*e
  have cover : b*e + k = r := Nat.add_sub_of_le cap
  have left : (b+1)*e+k = c := by rw [Nat.add_mul,one_mul]; unfold e at *; omega
  have right : (b-1)*e+k = d := by
    have h : (b-1)*e+e = b*e := by
      rw [← Nat.succ_mul,show (b-1).succ = b by unfold b; omega]
    omega
  have big : (m+1)^(b+1) * (m-1)^(b-1) ≤ m^(2*b) := block m hm
  calc
    _ = ((m+1)^(b+1) * (m-1)^(b-1))^e * ((m+1)*(m-1))^k := by
      rw [← left,← right,pow_add,pow_add,mul_pow,mul_pow,pow_mul,pow_mul]
      ring
    _ ≤ (m^(2*b))^e * (m^2)^k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left big _) (Nat.pow_le_pow_left base _)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add, Nat.mul_assoc,← Nat.mul_add,cover]

abbrev Test := List Bool × List Bool → Bool

lemma accuracy (m r : ℕ) (hm : 1 ≤ m) (B : Finset (List Bool)) (size : B.card = 2*r)
    (L : DecisionProblem) (t : Test) (a : List Bool)
    (cap : 2*(m+1)*((B.filter (fun y => t (a,y) = L y)).card-r) ≤ r) :
    (∏ y ∈ B, if t (a,y) = L y then m+1 else m-1) ≤ m^B.card := by
  let good := fun y => t (a,y) = L y
  let w := fun y => if good y then m+1 else m-1
  let C := B.filter good
  let D := B.filter (fun y => ¬good y)
  have first : (∏ y ∈ C, w y) = (m+1)^C.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun y hy => if_pos (mem_filter.mp hy).2)
  have second : (∏ y ∈ D, w y) = (m-1)^D.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun y hy => if_neg (mem_filter.mp hy).2)
  change (∏ y ∈ B, w y) ≤ m^B.card
  rw [← prod_filter_mul_prod_filter_not B good w,first,second,size]
  exact weight m r C.card D.card hm ((card_filter_add_card_filter_not good).trans size) cap

lemma failed_table (L : DecisionProblem) (t : Test) (p : Polynomial ℕ)
    (n : ℕ) (failed : ¬ Fits t p n L) (B : Finset (List Bool))
    (rows : ∀ y ∈ B, List.length y = n) :
    let m := 6*(n+1)
    let z := (p.eval n+2)^2
    let r := m*m*(z+1)/2
    B.card = m*m*(z+1) →
    ∃ a : List Bool, a.length ≤ z ∧ r < 2*(m+1)*((B.filter (fun y => t (a,y) = L y)).card-r) := by
  intro m z r size
  have even : B.card = 2*r := by
    have factor : m*m*(z+1) = 2*(3*(n+1)*m*(z+1)) := by unfold m; ring
    unfold r
    omega
  have pos : 1 ≤ m := by unfold m; omega
  by_contra no
  obtain ⟨U,mem,small⟩ := pool z
  have bound : score t m U B L ≤ U.card*m^B.card := by
    have each (a : List Bool) (ha : a ∈ U) := accuracy m r pos B even L t a
      (Nat.le_of_not_lt (fun h => no ⟨a,(mem a).mp ha,h⟩))
    exact (sum_le_sum each).trans_eq (by rw [sum_const,smul_eq_mul])
  apply failed
  refine ⟨U,B,mem,small,rows,size,le_trans (Nat.mul_le_mul_left _ bound) ?_⟩
  unfold score
  rw [sum_comm]
  apply le_of_eq
  symm
  calc
    _ = ∑ _a ∈ U, (2*m)^B.card := by
      apply sum_congr rfl
      exact fun a _ => column_mean m pos B (fun y => t (a,y))
    _ = _ := by rw [sum_const,smul_eq_mul,card_powerset,mul_pow,Nat.mul_left_comm U.card]

/-- If the residual premise is false, then each NP language has one test
which forces a quantitative advantage on every table, at every length. -/
lemma uniform_barrier (no : ¬ OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1)
    (L : DecisionProblem) (mem : L ∈ NP) :
    ∃ t : Test, IsPolyTime t ∧ ∃ p : Polynomial ℕ, ∀ n : ℕ,
      let m := 6*(n+1)
      let z := (p.eval n+2)^2
      let r := m*m*(z+1)/2
      ∀ B : Finset (List Bool), (∀ y ∈ B, List.length y = n) → B.card = m*m*(z+1) →
      ∃ a : List Bool, a.length ≤ z ∧ r < 2*(m+1)*((B.filter (fun y => t (a,y) = L y)).card-r) := by
  classical
  by_contra fail
  apply no
  refine ⟨L,mem,?_⟩
  intro request fast _
  by_contra never
  apply fail
  refine ⟨request.1,fast,request.2,?_⟩
  intro n m z r B rows
  exact failed_table L request.1 request.2 n (fun h => never ⟨n,h⟩) B rows

end OMA.Excess


namespace OMA.FiniteVerifier

open OMA.Slice OMA.MatchedRows

/-- Different advice strings can have different exceptional suffixes.
Only the number of upward transitions per column is bounded. -/
def PolynomialRises (t : List Bool × List Bool → Bool) (p : Polynomial ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ k : ℕ, ∀ a : List Bool, a.length ≤ (p.eval (k+1)+2)^2 →
    ∀ W : Finset (List Bool), (∀ w ∈ W, List.length w = k) →
      (W.filter (fun w => t (a,false :: w) = false ∧ t (a,true :: w) = true)).card ≤ q.eval (k+1)

/-- A column with a constant answer apart from at most one point
at each length can only rise once. Either orientation is allowed. -/
lemma singleton_patterns (t : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (pat : ∀ (a : List Bool) (n : ℕ), ∃ b : Bool,
      ∀ x y : List Bool, x.length = n → y.length = n →
        t (a,x) = b → t (a,y) = b → x = y) : PolynomialRises t p := by
  refine ⟨1,?_⟩
  intro k a _ W rows
  rw [eval_one, Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hx,xf,xt⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,yf,yt⟩ := Finset.mem_filter.mp hy
  obtain ⟨b,unique⟩ := pat a (k+1)
  have sx (i : Bool) : (i :: x).length = k+1 := by simp [rows x hx]
  have sy (i : Bool) : (i :: y).length = k+1 := by simp [rows y hy]
  cases b
  · exact (List.cons.inj (unique _ _ (sx false) (sy false) xf yf)).2
  · exact (List.cons.inj (unique _ _ (sx true) (sy true) xt yt)).2

lemma many_windows (L : DecisionProblem) (N : ℕ)
    (t : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (rare : PolynomialRises t p) (K : ℕ) :
    ∃ n : ℕ, K < n ∧ Fits t p n (splice L N) := by
  obtain ⟨q,hq⟩ := rare
  let M : Polynomial ℕ := 6*(X+1)
  obtain ⟨n,hn,hroom⟩ := room (2*(M*M*((p+2)^2+1)+2*(M+1)*q)) (K+N+1)
  cases n with
  | zero => omega
  | succ k =>
    let n := k+1
    let m := 6*(n+1)
    let z := (p.eval n+2)^2
    have cap : 2*(m*m*(z+1)+2*(m+1)*q.eval n) ≤ 2^k *2 := by
      rw [← pow_succ]
      simpa only [M,m,n,z,eval_mul,eval_add,eval_X,eval_one,eval_pow,eval_ofNat] using hroom
    obtain ⟨W,mem,size⟩ := words k
    let f : List Bool × Bool → List Bool := fun x => x.2 :: x.1
    have inj : Injective f := by
      rintro ⟨w,i⟩ ⟨v,j⟩ h
      have e : i = j ∧ w = v := List.cons.inj h
      exact Prod.ext e.2 e.1
    refine ⟨n,by unfold n; omega,match_fits (splice L N) t p n W f ?_ inj.injOn ?_ ?_⟩
    · change m*m*(z+1) ≤ 2*W.card
      omega
    · intro w hw b
      have len : (f (w,b)).length = n := by simp [f,n,(mem w).mp hw]
      have past : ¬(f (w,b)).length ≤ N := by unfold n at len; omega
      exact ⟨len,by rw [splice,if_neg past]; rfl⟩
    · intro a ha
      have few := hq k a ha W (fun w hw => (mem w).mp hw)
      apply (signed_average W m (by unfold m; omega)
        (fun w => t (a,false :: w)) (fun w => t (a,true :: w))).mpr
      refine le_trans (Nat.mul_le_mul_left _ few) (le_trans ?_ (Nat.le_add_right _ _))
      change 2*(m+1)*q.eval n ≤ W.card
      omega

/-- One NP verifier for any fixed list and every polynomial-rise request.
The polynomial bounding the rises can depend on the entire request. -/
lemma finite_plus_rare (S : List ((List Bool × List Bool → Bool) × Polynomial ℕ)) :
    ∃ G : DecisionProblem, G ∈ NP ∧
      (∀ t ∈ S, ∃ n, Fits t.1 t.2 n G) ∧
      (∀ t : List Bool × List Bool → Bool, ∀ p : Polynomial ℕ,
        PolynomialRises t p → ∀ K : ℕ, ∃ n : ℕ, K < n ∧ Fits t p n G) := by
  let task := fun i : ℕ => S[i]?.getD ((fun _ => false),0)
  obtain ⟨L,len,inc,hits⟩ := simultaneous (fun i => (task i).1) (fun i => (task i).2)
  let N := len S.length
  refine ⟨splice L N,splice_mem_NP L N,?_,many_windows L N⟩
  intro t ht
  obtain ⟨i,hi,same⟩ := List.getElem_of_mem ht
  have eq : task i = t := by simp [task,List.getElem?_eq_getElem hi,same]
  have win := fits_splice _ _ _ N L (inc.monotone hi.le) (hits i)
  change Fits (task i).1 (task i).2 (len i) _ at win
  rw [eq] at win
  exact ⟨len i,win⟩

end OMA.FiniteVerifier

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro L t matched
  obtain ⟨n,W,f,big,inj,pairs,rare⟩ := matched
  exact ⟨n,OMA.MatchedRows.match_fits L t.1 t.2 n W f big inj pairs rare⟩
