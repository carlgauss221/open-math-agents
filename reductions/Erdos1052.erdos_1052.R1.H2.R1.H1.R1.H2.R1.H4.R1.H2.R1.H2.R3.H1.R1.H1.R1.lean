import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1

-- Credit: @carlgauss221
-- The finite ordinary-chain bounds below are from the accepted reduction by @ubuwaits.
-- For the balance here the repeated odd prime power is added as one exceptional denominator.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)


/-- Bound the number of simple prime successors divisible by eleven. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬ 13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 127 ∣ p + 1 ∧ 240283 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 241 ∣ p + 1 ∧ 58321 ≤ p) →
    1933 ∣ n →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    (P.filter (fun q => 11 ∣ q + 1)).card ≤ K

/-- Bound the other simple prime successors without a simple predecessor by a step of two or eight. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬ 13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 127 ∣ p + 1 ∧ 240283 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 241 ∣ p + 1 ∧ 58321 ≤ p) →
    1933 ∣ n →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    (P.filter (fun q => ¬ 11 ∣ q + 1 ∧
      ¬ (5 < q ∧ ∃ r ∈ P, 5 < r ∧ (q + 1 = 2 * r ∨ q + 1 = 8 * r)))).card ≤ K

/-! The seven lemmas in this block are from @ubuwaits's accepted reduction
`Erdos1052.erdos_1052.R2.H2.R3`. -/

/-- A constant jump permutes residues at the starting prime. -/
theorem constant_jump_impossible (f : ℕ → ℕ) (j : ℕ) (hj : 0<j)
    (hp : ∀ n, (f n).Prime) (hl : ∀ n, 5<f n)
    (step : ∀ n, f (n+1)+1=2^j*f n) : False := by
  let p := f 0
  let : Fact p.Prime := ⟨hp 0⟩
  let z (n : ℕ) : ZMod p := f n
  have htwo : (2:ZMod p)≠0 := by
    intro he
    have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    have := hl 0
    dsimp [p] at *
    omega
  have transition n : z (n+1)+1=2^j*z n := by
    simpa only [z,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
      using congrArg (fun t : ℕ => (t:ZMod p)) (step n)
  have undo (n t : ℕ) (he : z (n+t)=z n) : z t=z 0 := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      apply ih
      apply mul_left_cancel₀ (pow_ne_zero j htwo)
      rw [←transition,←transition]
      rw [Nat.succ_add] at he
      rw [he]
  obtain ⟨i,k,hik,he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f:=z) (fun n => Set.mem_univ (z n)) (Set.toFinite Set.univ)
  let t := k-i
  have ht : 0<t := by dsimp [t]; omega
  have zero : z t=0 := (undo i t (by rwa [show i+t=k by dsimp [t]; omega,eq_comm])).trans
    (ZMod.natCast_self p)
  have hd := (ZMod.natCast_eq_zero_iff (f t) p).mp zero
  have eq := ((hp t).dvd_iff_eq (hp 0).ne_one).mp hd
  have multi : 2≤(2:ℕ)^j := Nat.le_pow hj
  have increasing : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    have := Nat.mul_le_mul_right (f n) multi
    have := step n
    have := hl n
    omega
  exact (increasing ht).ne eq.symm

/-- The two ordinary successors above five admit no infinite chain. -/
theorem two_jump_wellFounded :
    WellFounded (fun q r : ℕ => r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧
      (q+1=2*r ∨ q+1=8*r)) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨fun ⟨f,hf⟩ => ?_⟩
  have allowed n : f n % 5≠0 := fun h => by
    have div := Nat.dvd_iff_mod_eq_zero.mpr h
    have eq := ((hf n).1.dvd_iff_eq (by decide : 5≠1)).mp div
    have := (hf n).2.1
    omega
  have trans n : f (n+1)%5≠4 ∧
      (f n%5=3 → f (n+1)%5=3 ∧ f (n+1)+1=8*f n) ∧
      (f n%5=2 → f (n+1)%5=3) ∧
      (f n%5=1 → f (n+1)%5=1 → f (n+1)+1=2*f n) := by
    have := allowed n
    have := allowed (n+1)
    rcases (hf n).2.2.2.2 with h | h <;> omega
  by_cases hit : ∃ k, f k%5=3
  · obtain ⟨k,hk⟩ := hit
    have stuck (n : ℕ) : f (k+n)%5=3 := by
      induction n with
      | zero => simpa using hk
      | succ n ih => exact ((trans (k+n)).2.1 ih).1
    exact constant_jump_impossible (fun n => f (k+n)) 3 (by decide)
      (fun n => (hf _).1) (fun n => (hf _).2.1)
      (fun n => ((trans (k+n)).2.1 (stuck n)).2)
  · push Not at hit
    have ones n : f (n+1)%5=1 := by
      have h2 : f (n+1)%5≠2 := fun h => hit _ ((trans (n+1)).2.2.1 h)
      have := (trans n).1
      have := allowed (n+1)
      have := hit (n+1)
      omega
    exact constant_jump_impossible (fun n => f (n+1)) 1 (by decide)
      (fun n => (hf _).1) (fun n => (hf _).2.1)
      (fun n => (trans (n+1)).2.2.2 (ones n) (ones (n+1)))

/-- Any finite starting interval extends to a finite set closed under both prime steps. -/
theorem finite_closed_cover (m : ℕ) :
    ∃ F : Finset ℕ, (∀ p ≤ m, p ∈ F) ∧ ∀ r ∈ F, ∀ q : ℕ,
      r.Prime → 5<r → q.Prime → 5<q → (q+1=2*r ∨ q+1=8*r) → q∈F := by
  classical
  let R (r q : ℕ) := r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧ (q+1=2*r ∨ q+1=8*r)
  have finiteFrom (r : ℕ) : {q | Relation.ReflTransGen R r q}.Finite := by
    induction r using two_jump_wellFounded.induction with
    | h r ih =>
      let next := {q | R r q}
      have hn : next.Finite := (Set.finite_le_nat (8*r)).subset fun q hq => by
        change q≤8*r
        rcases hq.2.2.2.2 with h | h <;> omega
      apply ((Set.finite_singleton r).union (hn.biUnion fun q hq => ih q hq)).subset
      intro q hq
      rcases hq.cases_head with rfl | ⟨k,hk,hq⟩
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k,hk,hq⟩)
  let reachable := ⋃ r ∈ Set.Iic m, {q | Relation.ReflTransGen R r q}
  have hfin : reachable.Finite := (Set.finite_Iic m).biUnion (fun r _ => finiteFrom r)
  refine ⟨hfin.toFinset, fun r hr => hfin.mem_toFinset.mpr ?_, ?_⟩
  · exact Set.mem_iUnion₂.mpr ⟨r,hr,.refl⟩
  · intro r hr q hrp h5 hqp hq5 hstep
    obtain ⟨k,hk,path⟩ := Set.mem_iUnion₂.mp (hfin.mem_toFinset.mp hr)
    exact hfin.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨k,hk,path.tail ⟨hrp,h5,hqp,hq5,hstep⟩⟩)

/-- With an injective predecessor growing by at least a factor two in q-1,
the reciprocal tail is small in terms of the number of exceptions. -/
theorem tail_sum {S E : Finset ℕ} {d : ℕ → ℕ} (hE : E ⊆ S)
    (hr : ∀ q ∈ S\E, d q ∈ S ∧ 2*(d q-1) ≤ q-1)
    (hinj : Set.InjOn d (↑(S\E) : Set ℕ)) (X : ℕ) (hX : 0<X) :
    ∑ q ∈ S with 2*X+1<q, (1 : ℚ)/q ≤ 2*E.card/X := by
  classical
  let f (q : ℕ) : ℚ := 1/(max X (q-1) : ℕ)
  have hx (q : ℕ) : 0 < max X (q-1) := hX.trans_le (le_max_left ..)
  have hf q : 0 ≤ f q := (one_div_pos.mpr (by exact_mod_cast hx q)).le
  have upper q : f q ≤ 1/(X:ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hX) (by exact_mod_cast le_max_left X (q-1))
  have cost (q : ℕ) (hq : q∈S\E) :
      (if 2*X+1<q then (1:ℚ)/q else 0) ≤ f (d q)-f q := by
    have h := (hr q hq).2
    by_cases large : 2*X+1<q
    · rw [if_pos large]
      have hmax : 2*max X (d q-1) ≤ q-1 := by omega
      have hq1 : 0 < q-1 := by omega
      have a : (1:ℚ)/q ≤ 1/(q-1 : ℕ) := one_div_le_one_div_of_le
        (by exact_mod_cast hq1) (by exact_mod_cast Nat.sub_le q 1)
      have b : (2:ℚ)/(q-1 : ℕ) ≤ f (d q) := by
        apply (div_le_div_iff₀ (by exact_mod_cast hq1) (by exact_mod_cast hx (d q))).mpr
        simpa using (show (2:ℚ)*(max X (d q-1) : ℕ) ≤ (q-1 : ℕ) by exact_mod_cast hmax)
      have he : f q = 1/(q-1 : ℕ) := by
        change (1:ℚ)/↑(max X (q-1)) = _
        rw [max_eq_right (show X≤q-1 by omega)]
      rw [he]
      linarith [show (2:ℚ)/(q-1 : ℕ)=1/(q-1 : ℕ)+1/(q-1 : ℕ) by ring]
    · rw [if_neg large, sub_nonneg]
      apply one_div_le_one_div_of_le (by exact_mod_cast hx (d q))
      exact_mod_cast max_le_max_left X (show d q-1≤q-1 by omega)
  have image_le : ∑ q ∈ S\E, f (d q) ≤ ∑ q ∈ S, f q := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun q hq => (hr q hq).1)
      (fun q _ _ => hf q)
  have he : ∑ q ∈ E, f q ≤ (E.card:ℚ)/X := by
    calc _ ≤ ∑ _ ∈ E, 1/(X:ℚ) := Finset.sum_le_sum fun q _ => upper q
         _ = _ := by simp [div_eq_mul_inv]
  have hreg := Finset.sum_le_sum cost
  rw [Finset.sum_sub_distrib] at hreg
  let fee (q : ℕ) : ℚ := if 2*X+1<q then 1/(q:ℚ) else 0
  have hes : ∑ q ∈ E, fee q ≤ (E.card:ℚ)/X := by
    apply le_trans (Finset.sum_le_sum (g:=fun _ => 1/(X:ℚ)) (fun q (_ : q∈E) => ?_))
    · simp [div_eq_mul_inv]
    · dsimp only [fee]
      split_ifs with h
      · exact one_div_le_one_div_of_le (by exact_mod_cast hX) (by exact_mod_cast (show X≤q by omega))
      · positivity
  have h₁ := Finset.sum_sdiff hE (f:=f)
  have h₂ := Finset.sum_sdiff hE (f:=fee)
  rw [Finset.sum_filter]
  change ∑ q ∈ S, fee q ≤ _
  change ∑ q ∈ S\E, fee q ≤ _ at hreg
  rw [mul_div_assoc]
  linarith

/-- Removing factors from the reciprocal product costs at most the sum of their losses. -/
theorem inverse_product_gap {S T : Finset ℕ} (hT : T⊆S) :
    0 ≤ (∏ q ∈ T, (q:ℚ)/(q+1)) - (∏ q ∈ S, (q:ℚ)/(q+1)) ∧
    (∏ q ∈ T, (q:ℚ)/(q+1)) - (∏ q ∈ S, (q:ℚ)/(q+1)) ≤
      ∑ q ∈ S\T, (1:ℚ)/(q+1) := by
  classical
  let w (q : ℕ) : ℚ := (q:ℚ)/(q+1)
  have hpos q : 0 ≤ w q := by dsimp [w]; positivity
  have hu q : w q ≤ 1 := by dsimp [w]; apply (div_le_one (by positivity)).mpr; linarith
  have prod_le (A : Finset ℕ) : ∏ q ∈ A, w q ≤ 1 :=
    Finset.prod_le_one (fun q _ => hpos q) (fun q _ => hu q)
  have hrec (A : Finset ℕ) : 1-(∏ q ∈ A, w q) ≤ ∑ q ∈ A, (1:ℚ)/(q+1) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert q A hq ih =>
      rw [Finset.prod_insert hq, Finset.sum_insert hq]
      have hw : 1-w q = 1/(q+1:ℚ) := by dsimp [w]; field_simp; ring
      nlinarith [mul_nonneg (sub_nonneg.mpr (hu q)) (sub_nonneg.mpr (prod_le A))]
  have hprod := Finset.prod_sdiff hT (f:=w)
  change 0 ≤ (∏ q ∈ T, w q) - (∏ q ∈ S, w q) ∧ _ ≤ _
  rw [←hprod]
  have Tpos := Finset.prod_nonneg (fun q (_ : q ∈ T) => hpos q)
  have rest := sub_nonneg.mpr (prod_le (S\T))
  constructor
  · nlinarith [mul_nonneg Tpos rest]
  · change (∏ q ∈ T, w q) - (∏ q ∈ S\T, w q)*(∏ q ∈ T, w q) ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr (prod_le T)) rest, hrec (S\T)]

/-- A sufficiently large exponent requires a new exceptional vertex in a finite interval. -/
theorem forces_mark (K M : ℕ) (C : ℚ) (hC : 0<C) :
    ∃ L A : ℕ, M ≤ L ∧ ∀ (a : ℕ) (S E : Finset ℕ) (d : ℕ → ℕ),
      E ⊆ S → E.card ≤ K →
      (∀ q ∈ S\E, d q ∈ S ∧ (d q).Prime ∧ 5<d q ∧ q.Prime ∧ 5<q ∧
        (q+1=2*d q ∨ q+1=8*d q)) →
      Set.InjOn d (↑(S\E) : Set ℕ) →
      (∏ q ∈ S, (q:ℚ)/(q+1)) = C*(1+1/(2:ℚ)^a) →
      A < a → ∃ q ∈ E, M<q ∧ q≤L := by
  classical
  obtain ⟨F,hF,closed⟩ := finite_closed_cover M
  let Q (s : Finset ℕ) : ℚ := ∏ q ∈ s, (q:ℚ)/(q+1)
  let distance (s : Finset ℕ) : ℚ := if C<Q s then Q s-C else 1
  have hne : F.powerset.Nonempty := ⟨∅,by simp⟩
  let g := F.powerset.inf' hne distance
  have hg : 0<g := (Finset.lt_inf'_iff hne).mpr fun T _ => by
    dsimp only [distance]; split_ifs with h <;> linarith
  obtain ⟨X,hX⟩ := exists_nat_gt (4*((K:ℚ)+1)/g)
  have hXq : 0<(X:ℚ) := lt_trans (by positivity) hX
  have hXn : 0<X := by exact_mod_cast hXq
  obtain ⟨A,hAn⟩ := exists_nat_gt (4*C/g)
  have hA : 4*C/g < (2:ℚ)^A := hAn.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=A)))
  let L := max M (2*X+1)
  refine ⟨L,A,le_max_left ..,?_⟩
  intro a S E d hE hK hr hinj hbal ha
  by_contra! none
  have inside (q : ℕ) (hq : q∈S) (hl : q≤L) : q∈F := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases he : q∈E
      · exact hF q (by by_contra! hx; have := none q he hx; omega)
      · obtain ⟨hd,hp,h5,hqp,hq5,step⟩ := hr q (Finset.mem_sdiff.mpr ⟨hq,he⟩)
        have hlt : d q<q := by rcases step with h | h <;> omega
        exact closed (d q) (ih _ hlt hd (hlt.le.trans hl)) q hp h5 hqp hq5 step
  let T := S ∩ F
  have hT : T⊆S := Finset.inter_subset_left
  have hTF : T⊆F := Finset.inter_subset_right
  obtain ⟨mono,loss⟩ := inverse_product_gap hT
  change 0 ≤ Q T-Q S at mono
  change Q T-Q S ≤ _ at loss
  change Q S = _ at hbal
  have powpos : (0:ℚ)<2^a := by positivity
  have hCT : C<Q T := by
    rw [hbal] at mono
    nlinarith [div_pos hC powpos,show C*(1+1/(2:ℚ)^a)=C+C/2^a by ring]
  have hdist := Finset.inf'_le distance (Finset.mem_powerset.mpr hTF)
  change g ≤ distance T at hdist
  rw [show distance T=Q T-C by simp [distance,hCT]] at hdist
  have hrest : S\T ⊆ S.filter (fun q => 2*X+1<q) := by
    intro q hq
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hq
    refine Finset.mem_filter.mpr ⟨hs,?_⟩
    by_contra! small
    exact ht (Finset.mem_inter.mpr ⟨hs,inside q hs (small.trans (le_max_right ..))⟩)
  have htail : ∑ q ∈ S\T, (1:ℚ)/(q+1) ≤ 2*E.card/X := calc
    _ ≤ ∑ q ∈ S\T, (1:ℚ)/q := Finset.sum_le_sum fun q hq => by
      have hlarge := (Finset.mem_filter.mp (hrest hq)).2
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<q by omega)) (by linarith)
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hrest (fun q _ _ => by positivity)).trans
      (tail_sum hE (fun q hq => ⟨(hr q hq).1, by
        have h := (hr q hq).2.2.2.2.2
        rcases h with h | h <;> omega⟩) hinj X hXn)
  have hx := (div_lt_iff₀ hg).mp hX
  have hcap : (2:ℚ)*E.card/X < g/2 := by
    apply (div_lt_iff₀ hXq).mpr
    have hk : (E.card:ℚ)≤K := by exact_mod_cast hK
    nlinarith
  have hpower := (div_lt_iff₀ hg).mp (hA.trans_le (pow_le_pow_right₀ (by norm_num) ha.le))
  have hsmall : C/(2:ℚ)^a < g/2 := by apply (div_lt_iff₀ powpos).mpr; nlinarith
  rw [hbal,show C*(1+1/(2:ℚ)^a)=C+C/2^a by ring] at loss
  linarith

/-- Disjoint witness intervals cannot all contain a mark when there are at most K. -/
theorem finite_of_mark_intervals {K : ℕ} (P : ℕ → Finset ℕ → Prop)
    (size : ∀ a E, P a E → E.card≤K)
    (progress : ∀ M : ℕ, ∃ L A : ℕ, M≤L ∧
      ∀ a E, P a E → A<a → ∃ q∈E, M<q ∧ q≤L) :
    {a | ∃ E, P a E}.Finite := by
  classical
  have count (i : ℕ) : ∀ M : ℕ, ∃ A : ℕ, ∀ a E, P a E → A<a →
      i≤(E.filter (M<·)).card := by
    induction i with
    | zero => exact fun M => ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
    | succ i ih =>
      intro M
      obtain ⟨L,A,hML,newMark⟩ := progress M
      obtain ⟨B,previous⟩ := ih L
      refine ⟨max A B,?_⟩
      intro a E hP ha
      obtain ⟨q,hq,hm,hl⟩ := newMark a E hP (lt_of_le_of_lt (le_max_left ..) ha)
      have hcnt := previous a E hP (lt_of_le_of_lt (le_max_right ..) ha)
      have subset : E.filter (L<·) ⊂ E.filter (M<·) := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.monotone_filter_right _ (fun _ _ h => lt_of_le_of_lt hML h),?_⟩
        intro he
        have mem : q∈E.filter (M<·) := Finset.mem_filter.mpr ⟨hq,hm⟩
        rw [←he] at mem
        exact (not_lt_of_ge hl) (Finset.mem_filter.mp mem).2
      exact lt_of_le_of_lt hcnt (Finset.card_lt_card subset)
  obtain ⟨A,hA⟩ := count (K+1) 0
  apply (Set.finite_Iic A).subset
  rintro a ⟨E,hE⟩
  by_contra! h
  have big := (hA a E hE (show A<a by exact Nat.lt_of_not_ge h)).trans (Finset.card_filter_le ..)
  have := size a E hE
  omega

/-- Incorporate the repeated prime power into the reciprocal product and mark it exceptional. -/
theorem extra_denominator_model {m e : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h11 : 11 ∉ P) (he : 0 < e) (hQ : Q ⊆ P)
    (hReg : ∀ q ∈ P \ Q, 5 < q ∧ ∃ r ∈ P, 5 < r ∧ (q + 1 = 2 * r ∨ q + 1 = 8 * r)) :
    ∃ (S A : Finset ℕ) (d : ℕ → ℕ), A ⊆ S ∧ A.card ≤ Q.card + 1 ∧
      (∀ q ∈ S \ A, d q ∈ S ∧ (d q).Prime ∧ 5 < d q ∧ q.Prime ∧ 5 < q ∧
        (q + 1 = 2 * d q ∨ q + 1 = 8 * d q)) ∧
      Set.InjOn d (↑(S \ A) : Set ℕ) ∧
      (∏ q ∈ S, (q : ℚ) / (q + 1)) = (1 / 2) * (1 + 1 / (2 : ℚ) ^ m) := by
  classical
  have hSeed : 11 ^ e ∉ P := by
    intro hp
    have hEq := (Nat.prime_dvd_prime_iff_eq (by decide : (11 : ℕ).Prime) (hP _ hp).1).mp
      (dvd_pow_self 11 he.ne')
    exact h11 (hEq.symm ▸ hp)
  have hChoice : ∀ q ∈ P \ Q, ∃ r ∈ P, 5 < r ∧ (q + 1 = 2 * r ∨ q + 1 = 8 * r) :=
    fun q hq => (hReg q hq).2
  choose! d hd using hChoice
  let S := insert (11 ^ e) P
  let A := insert (11 ^ e) Q
  have hIn (q : ℕ) (hq : q ∈ S \ A) : q ∈ P \ Q := by
    obtain ⟨hS, hA⟩ := Finset.mem_sdiff.mp hq
    have hNe : q ≠ 11 ^ e := fun h => hA (Finset.mem_insert.mpr (Or.inl h))
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp hS).resolve_left hNe,
      fun hqQ => hA (Finset.mem_insert.mpr (Or.inr hqQ))⟩
  refine ⟨S, A, d, Finset.insert_subset_insert _ hQ, Finset.card_insert_le _ _, ?_, ?_, ?_⟩
  · intro q hq
    have hq' := hIn q hq
    obtain ⟨hrP, hr5, hr⟩ := hd q hq'
    exact ⟨Finset.mem_insert_of_mem hrP, (hP _ hrP).1, hr5,
      (hP _ (Finset.mem_sdiff.mp hq').1).1, (hReg q hq').1, hr⟩
  · have hD (q : ℕ) (hq : q ∈ P \ Q) : d q ∣ q + 1 := by
      rcases (hd q hq).2.2 with heq | heq <;> rw [heq] <;> exact dvd_mul_left _ _
    obtain ⟨_, _, hUniq, _⟩ := facts hP (prime_dvd_prime_pow (z := 11) (e := e) (by decide)) E
    intro x hx y hy hxy
    have hx' := hIn x hx
    have hy' := hIn y hy
    have hdP := (hd x hx').1
    have hd11 : d x ∉ ({11} : Finset ℕ) := fun h => h11 ((Finset.mem_singleton.mp h) ▸ hdP)
    exact hUniq (d x) (hP _ hdP).1 (hP _ hdP).2 hd11
      x (Finset.mem_sdiff.mp hx').1 y (Finset.mem_sdiff.mp hy').1 (hD x hx') (hxy.symm ▸ hD y hy')
  · change (∏ q ∈ insert (11 ^ e) P, (q : ℚ) / (q + 1)) = (1 / 2) * (1 + 1 / (2 : ℚ) ^ m)
    rw [Finset.prod_insert hSeed, Finset.prod_div_distrib, Nat.cast_pow]
    have hRat := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at hRat
    rw [pow_succ] at hRat
    have hDen : (0 : ℚ) < ∏ p ∈ P, ((p : ℚ) + 1) := Finset.prod_pos fun p _ => by positivity
    field_simp [ne_of_gt hDen]
    linear_combination -hRat

/-- At most K marks give a uniform upper bound for the binary exponent. -/
private theorem marked_exponent_bounded (K : ℕ) : ∃ B : ℕ, ∀ (m : ℕ) (S A : Finset ℕ) (d : ℕ → ℕ),
    A ⊆ S → A.card ≤ K →
    (∀ q ∈ S \ A, d q ∈ S ∧ (d q).Prime ∧ 5 < d q ∧ q.Prime ∧ 5 < q ∧
      (q + 1 = 2 * d q ∨ q + 1 = 8 * d q)) →
    Set.InjOn d (↑(S \ A) : Set ℕ) →
    (∏ q ∈ S, (q : ℚ) / (q + 1)) = (1 / 2) * (1 + 1 / (2 : ℚ) ^ m) → m ≤ B := by
  classical
  let Marked (m : ℕ) (A : Finset ℕ) : Prop :=
    ∃ (S : Finset ℕ) (d : ℕ → ℕ), A ⊆ S ∧ A.card ≤ K ∧
      (∀ q ∈ S \ A, d q ∈ S ∧ (d q).Prime ∧ 5 < d q ∧ q.Prime ∧ 5 < q ∧
        (q + 1 = 2 * d q ∨ q + 1 = 8 * d q)) ∧
      Set.InjOn d (↑(S \ A) : Set ℕ) ∧
      (∏ q ∈ S, (q : ℚ) / (q + 1)) = (1 / 2) * (1 + 1 / (2 : ℚ) ^ m)
  have size : ∀ m A, Marked m A → A.card ≤ K := by
    rintro m A ⟨S, d, _, hCard, _, _, _⟩
    exact hCard
  have progress (M : ℕ) :
      ∃ L B : ℕ, M ≤ L ∧ ∀ m A, Marked m A → B < m → ∃ q ∈ A, M < q ∧ q ≤ L := by
    obtain ⟨L, B, hML, hForce⟩ := forces_mark K M (1 / 2) (by norm_num)
    refine ⟨L, B, hML, ?_⟩
    intro m A h ha
    obtain ⟨S, d, hAS, hSize, hStep, hInj, hBalance⟩ := h
    exact hForce m S A d hAS hSize hStep hInj hBalance ha
  obtain ⟨B, hB⟩ := (finite_of_mark_intervals Marked size progress).bddAbove
  refine ⟨B, fun m S A d hAS hSize hStep hInj hBalance => ?_⟩
  exact hB (show m ∈ {a | ∃ A, Marked a A} from ⟨A, S, d, hAS, hSize, hStep, hInj, hBalance⟩)

set_option maxHeartbeats 2500000 in
/-- Include the repeated prime power as one marked denominator, so the reciprocal ratio is fixed. -/
theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1.H1 := by
  classical
  rintro ⟨K11, hK11⟩ ⟨Kother, hKother⟩
  obtain ⟨B, hB⟩ := marked_exponent_bounded (K11 + Kother + 1)
  refine ⟨B, ?_⟩
  intro n h hS he6 he4 hm4 hm20 hm28 h7 h13 hm14 h127 h223 h241 h967 hSrc127 hSrc241 h1933
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let A11 := P.filter (fun q => 11 ∣ q + 1)
  let Aother := P.filter (fun q => ¬ 11 ∣ q + 1 ∧
    ¬ (5 < q ∧ ∃ r ∈ P, 5 < r ∧ (q + 1 = 2 * r ∨ q + 1 = 8 * r)))
  let Q := A11 ∪ Aother
  have hQ : Q ⊆ P := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hSize11 : A11.card ≤ K11 := hK11 n h hS he6 he4 hm4 hm20 hm28 h7 h13 hm14
    h127 h223 h241 h967 hSrc127 hSrc241 h1933
  have hSizeOther : Aother.card ≤ Kother := hKother n h hS he6 he4 hm4 hm20 hm28 h7 h13 hm14
    h127 h223 h241 h967 hSrc127 hSrc241 h1933
  have hSizeQ : Q.card ≤ K11 + Kother :=
    (Finset.card_union_le A11 Aother).trans (Nat.add_le_add hSize11 hSizeOther)
  have hRegular : ∀ q ∈ P \ Q, 5 < q ∧ ∃ r ∈ P, 5 < r ∧ (q + 1 = 2 * r ∨ q + 1 = 8 * r) := by
    intro q hq
    obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
    have hNoEleven : ¬ 11 ∣ q + 1 := fun hd =>
      hqOut (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqP, hd⟩))
    by_contra hNoStep
    exact hqOut (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqP, hNoEleven, hNoStep⟩))
  have hNo11 : 11 ∉ P := by simp [P]
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨S, A, d, hAS, hSizeA, hStep, hInj, hBalance⟩ :=
    extra_denominator_model hP E hNo11 (lt_of_lt_of_le (by decide : 0 < 6) he6) hQ hRegular
  exact hB (padicValNat 2 n) S A d hAS (hSizeA.trans (Nat.add_le_add_right hSizeQ 1))
    hStep hInj hBalance

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H1_R1
