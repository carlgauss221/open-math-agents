import Erdos1052Z11FarThreeSeedTail
import Erdos1052Z11FarSixteenBinary8850
import Erdos1052Z11FarSixteenNoElevenSquare
import Erdos1052Z11SophieBinaryCofactorResidues4425
import Erdos1052Z11ElevenSeedSupplierObstruction

namespace OMA.Erdos1052Z11FarSixteenEleven2764

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarThreeSeedTail (ThreeSeedTail core45_far_three_seed_tail_at_sixteen)
open OMA.Erdos1052Z11FarSixteenBinary8850 (core45_far_sixteen_binary_lt_8850)
open OMA.Erdos1052Z11FarSixteenNoElevenSquare (core45_far_sixteen_prime_half_exponents)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11BinarySuccessorCofactor (binary_seed_weight_cofactor_bound)
open OMA.Erdos1052Z11JointElevenCofactorBudget
  (eleven_seed_weight_cofactor_bound joint_seed_eleven_weight_le_806)
open OMA.Erdos1052Z11SophieBinaryCofactorResidues4425 (sophie_factors_add_not_dvd_eleven_grid_to4425)
open OMA.Erdos1052Z11ElevenSeedSupplierObstruction (eleven_seed_cannot_supply_large_successor)

set_option maxRecDepth 15000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 5300

/-- The three seed successor weights share the budget of the
product of their cofactors. -/
theorem three_seed_tail_successor_eleven_weight_le_806 {T : Finset ℕ} {m e : ℕ}
    (tail : ThreeSeedTail T m e) (hm4 : m % 4 = 2)
    (hmLo : 5006 ≤ m) (hmHi : m < 8850) (heLo : 838 ≤ e) :
    padicValNat 11 (tail.minusPrime + 1) + padicValNat 11 (tail.plusPrime + 1) +
      padicValNat 11 (tail.elevenPrime + 1) ≤ 806 := by
  let s := m / 2
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsHi : s < 4425 := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  let u := tail.minusPrime
  let v := tail.plusPrime
  let c := tail.elevenPrime
  let da := tail.minusCofactor
  let dd := tail.plusCofactor
  let dc := tail.elevenCofactor
  have hdaPos : 0 < da := tail.minus_cofactor_pos
  have hddPos : 0 < dd := tail.plus_cofactor_pos
  have hdcPos : 0 < dc := tail.eleven_cofactor_pos
  have hProd : da * dd * dc ≤ 10 ^ 806 := tail.cofactor_product_le
  have hPC : 0 < da * dd * dc := Nat.mul_pos (Nat.mul_pos hdaPos hddPos) hdcPos
  have hda := (Nat.le_of_dvd hPC ((dvd_mul_right da dd).trans (dvd_mul_right (da * dd) dc))).trans hProd
  have hdd := (Nat.le_of_dvd hPC ((dvd_mul_left dd da).trans (dvd_mul_right (da * dd) dc))).trans hProd
  have hdc := (Nat.le_of_dvd hPC (dvd_mul_left dc (da * dd))).trans hProd
  have hMinus : 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = u * (tail.minusScale * da) := tail.minus_eq
  have hPlus : 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = v * (tail.plusScale * dd) := tail.plus_eq
  have hEleven : 1 + 11 ^ e = 122 * c * dc := tail.eleven_eq
  have hj := tail.minus_scale_pos
  have hk := tail.plus_scale_pos
  obtain ⟨gₐ, hgₐ, hu⟩ := binary_seed_weight_cofactor_bound hdaPos hda hj tail.minus_scale_le hMinus
    (fun _ hxLo hxHi hx => (sophie_factors_add_not_dvd_eleven_grid_to4425 hsLo hsHi hsOdd
      hxLo hxHi (Nat.mul_pos hj hdaPos) hx).1)
  obtain ⟨gᵦ, hgᵦ, hv⟩ := binary_seed_weight_cofactor_bound hddPos hdd hk tail.plus_scale_le hPlus
    (fun _ hxLo hxHi hx => (sophie_factors_add_not_dvd_eleven_grid_to4425 hsLo hsHi hsOdd
      hxLo hxHi (Nat.mul_pos hk hddPos) hx).2)
  obtain ⟨gᵧ, hgᵧ, hc⟩ := eleven_seed_weight_cofactor_bound heLo hdcPos hdc hEleven
  exact joint_seed_eleven_weight_le_806 hgₐ hgᵦ hgᵧ hProd hu hv hc

/-- The large successor carries both a binary and an eleven-adic
power once the other successor weights are bounded. -/
theorem three_seed_tail_nonseed_joint_dvd {T : Finset ℕ} {m e : ℕ}
    (tail : ThreeSeedTail T m e) (hm4 : m % 4 = 2)
    (hmLo : 5006 ≤ m) (hmHi : m < 8850) (heLo : 838 ≤ e) :
    2 ^ (m - 3054) * 11 ^ (e - 1663) ∣ tail.nonseedPrime + 1 := by
  have hOther := three_seed_tail_successor_eleven_weight_le_806 tail hm4 hmLo hmHi heLo
  have hElevenSum := tail.eleven_weight_le
  have hr11 : e - 1663 ≤ padicValNat 11 (tail.nonseedPrime + 1) := by omega
  have hPower11 : (11 : ℕ) ^ (e - 1663) ∣ tail.nonseedPrime + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero _)).2 hr11
  exact (((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd
    tail.nonseed_binary_dvd hPower11)

/-- Both binary representatives lie below the large nonseed prime at
large eleven exponent. Its eleven representative cannot supply it either. -/
theorem core45_far_sixteen_eleven_lt_2764 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → n.factorization 11 < 2764 := by
  dsimp only
  intro hCount
  by_contra! heHi
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  change 2764 ≤ e at heHi
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmHi : m < 8850 := core45_far_sixteen_binary_lt_8850 h hS hm4 he4 hb hCore hAbsent hCount
  have hsHi : s < 4425 := by dsimp only [s]; omega
  obtain ⟨tail⟩ := core45_far_three_seed_tail_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  let u := tail.minusPrime
  let v := tail.plusPrime
  let c := tail.elevenPrime
  let r := tail.nonseedPrime
  let dc := tail.elevenCofactor
  have hdcPos : 0 < dc := tail.eleven_cofactor_pos
  have hPC := Nat.mul_pos (Nat.mul_pos tail.minus_cofactor_pos tail.plus_cofactor_pos) hdcPos
  have hdc := (Nat.le_of_dvd hPC
    (dvd_mul_left dc (tail.minusCofactor * tail.plusCofactor))).trans tail.cofactor_product_le
  have hEleven : 1 + 11 ^ e = 122 * c * dc := tail.eleven_eq
  have hJoint : 2 ^ (m - 3054) * 11 ^ (e - 1663) ∣ r + 1 :=
    three_seed_tail_nonseed_joint_dvd tail hm4 hmLo hmHi (by omega)
  have hPower11 : (11 : ℕ) ^ (e - 1663) ∣ r + 1 :=
    (dvd_mul_left _ _).trans hJoint
  have hRProd := Nat.le_of_dvd (Nat.succ_pos r) hJoint
  have hRLarge : (2 : ℕ) ^ 1952 * 11 ^ (e - 1663) ≤ r + 1 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans hRProd
  have hBin : (2 : ℕ) ^ (s + 1) < r + 1 := calc
    _ ≤ 2 ^ 4425 := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ < 2 ^ 1952 * 11 ^ 1101 := by decide +kernel
    _ ≤ 2 ^ 1952 * 11 ^ (e - 1663) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := hRLarge
  have hNot : ¬ r ∣ c + 1 :=
    eleven_seed_cannot_supply_large_successor heHi tail.nonseed_prime.pos hdcPos hdc hEleven hRLarge hPower11
  obtain ⟨p, hp, hSource, hFloor⟩ := tail.nonseed_source
  change p ∈ ({u, v, c} : Finset ℕ) at hp
  change r ∣ p + 1 at hSource
  change r + 1 ≤ p at hFloor
  have hBinary : u ≤ 2 ^ (s + 1) ∧ v ≤ 2 ^ (s + 1) := tail.binary_prime_le
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact hBin.not_ge (hFloor.trans hBinary.1)
  · exact hBin.not_ge (hFloor.trans hBinary.2)
  · exact hNot hSource

/-- At most sixteen exterior primes force exactly sixteen, with the
two prime half-exponents in explicit finite intervals. -/
theorem core45_far_sixteen_prime_half_windows {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := padicValNat 2 n / 2
    let t := n.factorization 11 / 2
    T.card ≤ 16 → T.card = 16 ∧ s.Prime ∧ 2503 ≤ s ∧ s < 4425 ∧
      t.Prime ∧ 419 ≤ t ∧ t < 1382 := by
  dsimp only
  intro hCount
  obtain ⟨tail⟩ := core45_far_three_seed_tail_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨hs, ht⟩ := core45_far_sixteen_prime_half_exponents h hS hm4 he4 hb hCore hAbsent hCount
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmHi := core45_far_sixteen_binary_lt_8850 h hS hm4 he4 hb hCore hAbsent hCount
  have heLo := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have heHi := core45_far_sixteen_eleven_lt_2764 h hS hm4 he4 hb hCore hAbsent hCount
  exact ⟨tail.exterior_card, hs, by omega, by omega, ht, by omega, by omega⟩

end OMA.Erdos1052Z11FarSixteenEleven2764
