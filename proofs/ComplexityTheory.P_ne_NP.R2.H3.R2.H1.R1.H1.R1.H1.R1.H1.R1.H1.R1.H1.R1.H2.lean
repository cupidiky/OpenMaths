import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- The finite mean and fresh-length construction below are reused
-- from the locally checked R2.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.
-- They are followed by a finite verifier, a uniformity criterion
-- and the proof for a finite family of requests.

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
  | 0, P => .peek false (fun _ o => o)
      (.branch (fun v => v.isSome) (answer false) (answer (P [])))
  | d+1, P => .pop false (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false)
          (scan d (fun w => P (true :: w)))
          (scan d (fun w => P (false :: w))))
        (answer (P [])))

private lemma scanned (d : ℕ) (P : DecisionProblem) (w : List Bool) (v : Option Bool) :
    TM2.stepAux (scan d P) v (mkStk w []) =
      { l := some true, var := none,
        stk := mkStk (w.drop d) [if w.length ≤ d then P w else false] } := by
  induction d generalizing P w v with
  | zero =>
    cases w <;> simp [scan,TM2.stepAux,answer,mkStk,putOutput]
  | succ d ih =>
    cases w with
    | nil => simp [scan,TM2.stepAux,answer,mkStk,putInput,putOutput]
    | cons b w =>
      cases b <;> simp [scan,TM2.stepAux,mkStk,putInput,ih]

private def M (d : ℕ) (P : DecisionProblem) : FinTM2 :=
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
      else scan d P }

private theorem drain (d : ℕ) (P : DecisionProblem) (xs ys : List Bool) (v : Option Bool) :
    (flip bind (M d P).step)^[xs.length + 1]
      (some { l := some true, var := v, stk := mkStk xs ys }) =
      some { l := none, var := none, stk := mkStk [] ys } := by
  induction xs generalizing v with
  | nil =>
    simp [flip,Bind.bind,Option.bind,M,FinTM2.step,TM2.step,TM2.stepAux,mkStk]
    congr 1
    congr 1
    funext k
    cases k <;> simp [mkStk,Function.update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h : flip bind (M d P).step
        (some { l := some true, var := v, stk := mkStk (b :: bs) ys }) =
        some { l := some true, var := some b, stk := mkStk bs ys } := by
      simp [flip,Bind.bind,Option.bind,M,FinTM2.step,TM2.step,TM2.stepAux,mkStk]
      congr 1
      congr 1
      funext k
      cases k <;> simp [mkStk,Function.update]
    rw [h]
    exact ih (some b)

private noncomputable def run (d : ℕ) (P : DecisionProblem) (w : List Bool) :
    TM2OutputsInTime (M d P) w (some [if w.length ≤ d then P w else false])
      ((X + 2).eval w.length) := by
  let b := if w.length ≤ d then P w else false
  have start : initList (M d P) w =
      { l := some false, var := none, stk := mkStk w [] } := by
    simp only [initList,M]
    congr 1
    funext k
    cases k <;> rfl
  have finish : haltList (M d P) [b] =
      { l := none, var := none, stk := mkStk [] [b] } := by
    simp only [haltList,M]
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
    exact drain d P _ _ none
  refine ⟨⟨(w.drop d).length + 1 + 1,h⟩,?_⟩
  change (w.drop d).length + 1 + 1 ≤ (X + 2 : Polynomial ℕ).eval w.length
  simp only [List.length_drop,eval_add,eval_X,eval_ofNat]
  omega

def truncated (L : DecisionProblem) (N : ℕ) : DecisionProblem :=
  fun x => if x.length ≤ N then L x else false

def checkPair (L : DecisionProblem) (N : ℕ) (t : List Bool × List Bool) : Bool :=
  if (bitEncode t).length ≤ 6*N+1 then L t.1 else false

lemma fast (L : DecisionProblem) (N : ℕ) : IsPolyTime (checkPair L N) := by
  let raw := fun w => match bitDecode (α := List Bool × List Bool) w with
    | none => false
    | some t => L t.1
  refine ⟨{ tm := M (6*N+1) raw, inputAlphabet := Equiv.refl Bool,
            outputAlphabet := Equiv.refl Bool, time := X+2, outputsFun := fun t => ?_ }⟩
  change TM2OutputsInTime (M (6*N+1) raw) (List.map id (bitEncode t))
    (some (List.map id [checkPair L N t])) ((X + 2).eval (bitEncode t).length)
  erw [List.map_id,List.map_id]
  have eq : raw (bitEncode t) = L t.1 := by simp [raw]
  unfold checkPair
  rw [← eq]
  exact run _ _ _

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
  obtain ⟨v,hv,all⟩ := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.finite_cover V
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

open OMA.FiniteVerifier in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine fun S => ?_
  let task := fun i : ℕ => S[i]?.getD ((fun _ => false),0)
  obtain ⟨L,len,_,_,prefixes⟩ := sequence_prefix (fun i => (task i).1) (fun i => (task i).2)
  obtain ⟨inNP,hits⟩ := prefixes S.length
  refine ⟨truncated L (len S.length),inNP,?_⟩
  intro t ht
  obtain ⟨i,hi,same⟩ := List.getElem_of_mem ht
  have eq : task i = t := by simp [task,List.getElem?_eq_getElem hi,same]
  have win := hits i hi.le
  change OMA.Slice.Fits (task i).1 (task i).2 (len i) _ at win
  rw [eq] at win
  exact ⟨len i,win⟩
