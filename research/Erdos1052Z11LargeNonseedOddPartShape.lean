import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LargeNonseedOddPartShape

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

private theorem core45_large_nonseed_odd_part_shape_with_cap {n b r q cap jMax : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hExterior : cap < 25364273089539473407) (hPower : cap < 11 ^ (jMax + 1)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ cap →
      ∃ j A : ℕ, j ≤ jMax ∧ A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  change r ∈ P \ C → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ cap →
    ∃ j A : ℕ, j ≤ jMax ∧ A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A
  intro hr hPow hQ
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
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
    rw [ha] at hPow
    exact hPow.symm.trans hShape')
  have hj : j ≤ jMax := by
    by_contra! hLarge
    have hLower : (11 : ℕ) ^ (jMax + 1) ≤ q := by
      rw [hqShape]
      exact (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (Nat.succ_le_of_lt hLarge)).trans
        (Nat.le_mul_of_pos_right _ hAPos)
    exact (not_le_of_gt hPower) (hLower.trans hQ)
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
    have hCube : cap < (907039141 : ℕ) ^ 3 := hExterior.trans (by decide +kernel)
    exact (not_le_of_gt hCube) (hLower.trans hQ)
  exact ⟨j, A, hj, far_two_free_multiplier_mem hb hF hFCard, hqShape⟩

/-- A small odd part of an exterior successor has at most two available
core factors besides its power of eleven. -/
theorem core45_large_nonseed_odd_part_shape {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ 3170173119186403184 →
      ∃ j A : ℕ, j ≤ 17 ∧ A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A :=
  core45_large_nonseed_odd_part_shape_with_cap (cap := 3170173119186403184) (jMax := 17)
    h hS hm4 he4 hb hCore (by decide +kernel) (by decide +kernel)

/-- The larger odd-part cutoff allows one additional power of eleven. -/
theorem core45_large_nonseed_odd_part_shape_at_2446 {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ 22644518167181855207 →
      ∃ j A : ℕ, j ≤ 18 ∧ A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A :=
  core45_large_nonseed_odd_part_shape_with_cap (cap := 22644518167181855207) (jMax := 18)
    h hS hm4 he4 hb hCore (by decide +kernel) (by decide +kernel)

#print axioms core45_large_nonseed_odd_part_shape
#print axioms core45_large_nonseed_odd_part_shape_at_2446

end OMA.Erdos1052Z11LargeNonseedOddPartShape
