import Erdos1052Z11PrimePureTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExtendedPrimePureTail

open scoped BigOperators
open OMA.Erdos1052Z11PureSuccessorsAtSupplyingPair (mem_finitePureCandidates)
open OMA.Erdos1052Z11PrimePureTail (primePureCandidates mem_primePureCandidates)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open private B from Erdos1052Z11Without240283
open private B_ge_one from Erdos1052Z11PrimePureTail

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

private def extraDivisor : ℕ → ℕ
  | 107835577910840501731327 => 67049
  | 120673322074394561871871 => 233
  | 132499905838918866305023 => 15883717
  | 135039389991590772604927 => 1313311
  | 151115727451828646838271 => 23
  | 165925817852292522573823 => 43
  | 207784125246264389402623 => 131
  | 280330379295563882430463 => 920509529
  | 344447997405470724710911 => 23
  | 351049664216420543627263 => 2606393
  | 385454271531400338341887 => 10006659199
  | 431342311643362006925311 => 1912679
  | 482693288297578247487487 => 49663
  | 540157559966363090419711 => 147121223
  | 604462909807314587353087 => 2687
  | 651221995094718088906567 => 71
  | 728749482114053764677631 => 3678097
  | 815506557950731294343167 => 89
  | 912591998187608874156031 => 41
  | 1002030537906823926431743 => 709
  | 1021235386811405217824767 => 47
  | 1142812688854454141714431 => 241
  | 1254813997507962201964543 => 3469
  | 2119998493422701860880383 => 13567794073
  | 2604887980378872355626271 => 17
  | 2654813085636680361181183 => 53
  | 2914997928456215058710527 => 31
  | 3262026231802925177372671 => 17
  | 3324546003940230230441983 => 19
  | 3650367992750435496624127 => 117959
  | 4084941547245620871299071 => 17
  | 4571250755417816566857727 => 409
  | 5511167958487531595374591 => 719
  | 6167268344502405413470207 => 23
  | 6901476986293792110804991 => 31
  | 7577855942920355943640063 => 2243
  | 7723092612761251959799807 => 1433
  | 8642520959461809446715391 => 257
  | 9489530856153964152356863 => 3917
  | 9671406556917033397649407 => 167
  | _ => 1

private def witness (p : ℕ) : ℕ :=
  if 3 ∣ p then 3 else if 5 ∣ p then 5 else if 7 ∣ p then 7 else extraDivisor p

private def row (a j : ℕ) : Bool :=
  if 0 < a then
    let p := 2 ^ a * 11 ^ j - 1
    if 10 ^ 23 ≤ p ∧ p < 10 ^ 25 ∧ p ≠ 1571367447174874444857343 then
      let d := witness p
      decide (2 ≤ d ∧ d < p ∧ d ∣ p)
    else true
  else true

private theorem checked : ∀ (a : Fin 84) (j : Fin 24), row a j = true := by
  decide +kernel

/-- The interval from (10^{23}) to (10^{25}) leaves a single pure successor prime. -/
theorem high_pure_candidate {p : ℕ} (hp : p.Prime) (hLower : 10 ^ 23 ≤ p) (hUpper : p < 10 ^ 25)
    (hShape : ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) : p = 1571367447174874444857343 := by
  obtain ⟨a, j, hEq⟩ := hShape
  have ha : 0 < a := by
    by_contra! h
    have haZero : a = 0 := by omega
    have hpOdd := hp.eq_two_or_odd.resolve_left
      (ne_of_gt ((by decide : 2 < (10 : ℕ) ^ 23).trans_le hLower))
    have hOdd := Nat.odd_iff.mp ((show Odd (11 : ℕ) by decide).pow (n := j))
    rw [haZero, pow_zero, one_mul] at hEq
    rw [← hEq] at hOdd
    omega
  have hCap : p + 1 ≤ 10 ^ 25 := Nat.succ_le_of_lt hUpper
  have ha84 : a < 84 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 :=
      hEq ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    exact (by decide : ¬ 2 ^ 84 ≤ (10 : ℕ) ^ 25) (hPow.trans (hA.trans hCap))
  have hj24 : j < 24 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hJ : 2 * 11 ^ j ≤ p + 1 := hEq ▸ Nat.mul_le_mul_right (11 ^ j) hTwo
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 24 ≤ (10 : ℕ) ^ 25)
      ((Nat.mul_le_mul_left 2 hPow).trans (hJ.trans hCap))
  have hRow := checked ⟨a, ha84⟩ ⟨j, hj24⟩
  change row a j = true at hRow
  simp only [row, if_pos ha] at hRow
  rw [← hEq, Nat.add_sub_cancel] at hRow
  by_contra hOut
  have hCond : 10 ^ 23 ≤ p ∧ p < 10 ^ 25 ∧ p ≠ 1571367447174874444857343 :=
    ⟨hLower, hUpper, hOut⟩
  have hDiv : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [if_pos hCond] using hRow)
  exact Nat.not_prime_of_dvd_of_lt hDiv.2.2 hDiv.1 hDiv.2.1 hp

/-- The pure successor primes in the finite window extended to (10^{25}). -/
def extendedPureCandidates : Finset ℕ := insert 1571367447174874444857343 primePureCandidates

/-- Keep the extended finite product above the chosen floor and bound the rest geometrically. -/
def extendedPureTailBound (L : ℕ) : ℚ :=
  (∏ p ∈ extendedPureCandidates.filter (fun p => L ≤ p), B p) *
    (1 / (1 - tailDelta 10000000000000000000000000 25))

theorem extended_pure_tail_nonneg (L : ℕ) : 0 ≤ extendedPureTailBound L := by
  have hCandidates : ∀ p ∈ extendedPureCandidates, 2 ≤ p := by decide +kernel
  unfold extendedPureTailBound
  exact mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (B_ge_one (hCandidates p (Finset.mem_filter.mp hp).1)))
    (by decide +kernel)

/-- A finite product over pure successor primes is bounded by the extended finite
sieve and the geometric tail starting at (10^{25}). -/
theorem extended_pure_prod_le {L : ℕ} (hL : 1149339649797187947662 ≤ L) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ L ≤ p)
    (hShape : ∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) :
    (∏ p ∈ R, B p) ≤ extendedPureTailBound L := by
  let small := R.filter (fun p => p < 10000000000000000000000000)
  let large := R.filter (fun p => ¬ p < 10000000000000000000000000)
  let finite := extendedPureCandidates.filter (fun p => L ≤ p)
  have hL2 : 2 ≤ L := (by decide : 2 ≤ 1149339649797187947662).trans hL
  have hSub : small ⊆ finite := by
    intro p hp
    obtain ⟨hpR, hpHi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpLo⟩ := hR p hpR
    apply Finset.mem_filter.mpr
    refine ⟨?_, hpLo⟩
    by_cases hLow : p < 10 ^ 23
    · exact Finset.mem_insert_of_mem (mem_primePureCandidates hPrime
        (mem_finitePureCandidates hPrime (hL.trans hpLo) hLow (hShape p hpR)))
    · exact Finset.mem_insert.mpr (Or.inl
        (high_pure_candidate hPrime (Nat.le_of_not_gt hLow) hpHi (hShape p hpR)))
  have hFiniteLo (p : ℕ) (hp : p ∈ finite) : 2 ≤ p := hL2.trans (Finset.mem_filter.mp hp).2
  have hSmall : (∏ p ∈ small, B p) ≤ ∏ p ∈ finite, B p :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun p hp => zero_le_one.trans (B_ge_one (hFiniteLo p (hSub hp))))
      (fun p hp _ => B_ge_one (hFiniteLo p hp))
  have hLarge : (∏ p ∈ large, B p) ≤ 1 / (1 - tailDelta 10000000000000000000000000 25) :=
    pure_successor_prod_le (by decide) (fun _ hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp => hShape p (Finset.mem_filter.mp hp).1) (by decide +kernel)
  have hLargePos : 0 ≤ ∏ p ∈ large, B p := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (B_ge_one (hL2.trans (hR p (Finset.mem_filter.mp hp).1).2))
  have hFinitePos : 0 ≤ ∏ p ∈ finite, B p := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (B_ge_one (hFiniteLo p hp))
  rw [extendedPureTailBound,
    ← Finset.prod_filter_mul_prod_filter_not R (fun p => p < 10000000000000000000000000) B]
  exact mul_le_mul hSmall hLarge hLargePos hFinitePos

end OMA.Erdos1052Z11ExtendedPrimePureTail
