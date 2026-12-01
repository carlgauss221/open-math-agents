import Erdos1052Z11ExcludeSingleLargeNonseedAt2362
import Erdos1052Z11LowWeightNonseedCandidatesAt2362
import Erdos1052Z11SingleLargeNonseedAt2362AtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeLowWeightLargeNonseedAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11LowWeightNonseedCandidatesAt2362
  (odd_part_limit_at_2362_below_4054 no_terminal_of_low_weight_nonseed_at_2362)
open OMA.Erdos1052Z11ExcludeSingleLargeNonseedAt2362 (core45_no_large_nonseed_terminal_at_2362)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

private theorem core45_odd_part_shape_at_2362_below_4054 {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let w := padicValNat 2 (r + 1)
    r ∈ T → r + 1 = 2 ^ w * q → 4050 ≤ w → w ≤ 4053 → q ≤ oddPartLimit2362 w →
      ∃ j A : ℕ, j ≤ 18 ∧ A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A := by
  intro P T w hr hPow hLo hHi hQ
  let C := coreWith2179742219647188991 b
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hQCap := hQ.trans (odd_part_limit_at_2362_below_4054 hLo hHi).2.1
  have hqPos : 0 < q := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero r (by simpa only [hZero, mul_zero] using hPow)
  have hFactors (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11)
      (hpSucc : p ∣ r + 1) : p ∈ C := by
    have hpP := (facts hP (supported_eleven (e := n.factorization 11)) E).1
      p hp hp2 (by simpa using hp11) r hrP hpSucc
    by_contra hpOut
    have hpFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCP p hpP hpOut).1
    rw [hPow] at hpSucc
    have hpq := (hp.dvd_mul.mp hpSucc).resolve_left fun hpPow =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpPow))
    have hpLe := Nat.le_of_dvd hqPos hpq
    by_cases hw : w = 4050
    · have hDouble : q < p * 2 := by omega
      obtain ⟨d, hd⟩ := hpq
      have hdPos : 0 < d := Nat.pos_of_ne_zero fun hZero =>
        hqPos.ne' (by simpa only [hZero, mul_zero] using hd)
      have hdSmall : d < 2 := by
        by_contra! hdLarge
        exact (not_le_of_gt hDouble) (hd ▸ Nat.mul_le_mul_left p hdLarge)
      have hdOne : d = 1 := by omega
      have hqEq : q = p := by simpa only [hdOne, mul_one] using hd
      have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hr
      have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨hpP, hpOut⟩
      have hpMod := core45_exterior_mod_three h hS hm4 hb hCore p hpT
      have hTwoMod : (2 : ℕ) ^ w % 3 = 1 := by rw [hw]; decide +kernel
      have hMod := congrArg (fun x : ℕ => x % 3) hPow
      change (r + 1) % 3 = (2 ^ w * q) % 3 at hMod
      rw [Nat.mul_mod, hTwoMod, Nat.one_mul, Nat.mod_mod, hqEq] at hMod
      omega
    · have hBelow := hQ.trans_lt ((odd_part_limit_at_2362_below_4054 hLo hHi).2.2 (by omega))
      omega
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  obtain ⟨a, j, _, F, hF, hShape⟩ :=
    successor_shape_for_core hP E hm4 he4 hCP hFree hNoEleven hCover hrP hrOut hFactors
  let A := ∏ p ∈ F, p
  have hPrime (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≠ 2 := hP p (hCP (hFree (hF hp)))
  have hAPos : 0 < A := Finset.prod_pos fun p hp => (hPrime p hp).1.pos
  have hOddA : ¬ (2 : ℕ) ∣ A := by
    apply Nat.prime_two.prime.not_dvd_finsetProd
    intro p hp hp2
    exact (hPrime p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hPrime p hp).1).mp hp2).symm
  have hOddEleven : ¬ (2 : ℕ) ∣ 11 ^ j := fun hDiv =>
    (by decide : ¬ (2 : ℕ) ∣ 11) (Nat.prime_two.dvd_of_dvd_pow hDiv)
  have hOddPart : ¬ (2 : ℕ) ∣ 11 ^ j * A := fun hDiv =>
    (Nat.prime_two.dvd_mul.mp hDiv).elim hOddEleven hOddA
  have hElevenPos : 0 < (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hShape' : r + 1 = 2 ^ a * (11 ^ j * A) := by simpa only [A, Nat.mul_assoc] using hShape
  have hTwoPos : 0 < (2 : ℕ) ^ a := Nat.pow_pos (by decide)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : padicValNat 2 (r + 1) = a := by
    rw [hShape', padicValNat.mul hTwoPos.ne' (Nat.mul_pos hElevenPos hAPos).ne',
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hOddPart, add_zero]
  have hqShape : q = 11 ^ j * A := Nat.eq_of_mul_eq_mul_left hTwoPos (by
    change w = a at ha
    rw [ha] at hPow
    exact hPow.symm.trans hShape')
  have hj : j ≤ 18 := by
    by_contra! hLarge
    have hLower : (11 : ℕ) ^ 19 ≤ q := by
      rw [hqShape]
      exact (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (Nat.succ_le_of_lt hLarge)).trans
        (Nat.le_mul_of_pos_right _ hAPos)
    exact (not_le_of_gt (by decide +kernel : (50722769906982450951 : ℕ) < 11 ^ 19)) (hLower.trans hQCap)
  have hFCard : F.card ≤ 2 := by
    by_contra! hLarge
    have hFloor : (907039141 : ℕ) ^ F.card ≤ A := by
      change (907039141 : ℕ) ^ F.card ≤ ∏ p ∈ F, p
      rw [← Finset.prod_const (s := F)]
      exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hF hp)
    have hLower : (907039141 : ℕ) ^ 3 ≤ q := by
      rw [hqShape]
      exact ((Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ))
        (Nat.succ_le_of_lt hLarge)).trans hFloor).trans (Nat.le_mul_of_pos_left _ hElevenPos)
    exact (not_le_of_gt (by decide +kernel : (50722769906982450951 : ℕ) < 907039141 ^ 3)) (hLower.trans hQCap)
  exact ⟨j, A, hj, far_two_free_multiplier_mem hb hF hFCard, hqShape⟩

/-- At exponent 2362, an exterior prime of binary successor weight
4050 to 4053 has no larger supplier dividing the normalized eleven seed. -/
theorem core45_no_large_nonseed_terminal_at_2362_below_4054 {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let Y := (1 + 11 ^ n.factorization 11) / 122
    r ∈ T → (4050 ≤ padicValNat 2 (r + 1) ∧ padicValNat 2 (r + 1) ≤ 4053) →
      r < y → r ∣ y + 1 → y ∣ Y → False := by
  rintro P T Y hrT ⟨hwLo, hwHi⟩ hry hrDiv hyY
  have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hrT).1))
  have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
  let w := padicValNat 2 (r + 1)
  let q := (r + 1) / 2 ^ w
  change 4050 ≤ w at hwLo
  change w ≤ 4053 at hwHi
  have hPowDvd : 2 ^ w ∣ r + 1 := pow_padicValNat_dvd
  have hrPow : r + 1 = 2 ^ w * q := by
    dsimp only [q]
    rw [Nat.mul_comm, Nat.div_mul_cancel hPowDvd]
  have hySeed : y ∣ elevenSeed2362 := by
    simpa only [Y, he, elevenSeed2362] using hyY
  obtain ⟨k, hkEq⟩ := hrDiv
  have hkEq' : y + 1 = k * r := by simpa only [Nat.mul_comm] using hkEq
  have hk : 2 ≤ k := by
    by_contra! hSmall
    have hKr : k * r ≤ r := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right r (show k ≤ 1 by omega)
    omega
  obtain ⟨d, hdEq⟩ := hySeed
  have hResidue := (odd_part_limit_at_2362_below_4054 hwLo hwHi).1
  have hQBound : q ≤ oddPartLimit2362 w := terminal_odd_part_le
    (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hrPrime.two_le hk hkEq' hdEq hrPow hResidue
  obtain ⟨j, A, hj, hA, hShape⟩ := core45_odd_part_shape_at_2362_below_4054
    h hS hm4 he4 hb hCore hrT hrPow hwLo hwHi hQBound
  have hrEq : r = nonseedValue2362 w (11 ^ j * A) := by
    rw [nonseedValue2362, ← hShape, ← hrPow, Nat.add_sub_cancel]
  rw [hShape] at hQBound
  exact no_terminal_of_low_weight_nonseed_at_2362 hwLo hwHi hj hA hQBound hrEq hrMod
    hrPrime hry ⟨k, hkEq⟩ ⟨d, hdEq⟩

/-- In the six-large window, the unique large nonseed at exponent 2362 has
binary successor weight at most 4049. -/
theorem core45_single_large_nonseed_weight_le_4049_at_2362_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → ∀ r ∈ N, padicValNat 2 (r + 1) ≤ 4049 := by
  intro P T G m e N hCount hG hOne r hr
  obtain ⟨u, hSingleton, hUpper, y, _, huy, huDvd, hyY⟩ :=
    core45_single_large_nonseed_at_2362_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  have hEq : r = u := Finset.mem_singleton.mp (hSingleton ▸ hr)
  subst u
  have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  by_contra! hLow
  by_cases hHigh : 4054 ≤ padicValNat 2 (r + 1)
  · exact core45_no_large_nonseed_terminal_at_2362 h hS hm4 he4 hb hCore he hrT
      ⟨hHigh, hUpper⟩ huy huDvd hyY
  · exact core45_no_large_nonseed_terminal_at_2362_below_4054 h hS hm4 he4 hb hCore he hrT
      ⟨by omega, by omega⟩ huy huDvd hyY

#print axioms core45_no_large_nonseed_terminal_at_2362_below_4054
#print axioms core45_single_large_nonseed_weight_le_4049_at_2362_at_twenty

end OMA.Erdos1052Z11ExcludeLowWeightLargeNonseedAt2362
