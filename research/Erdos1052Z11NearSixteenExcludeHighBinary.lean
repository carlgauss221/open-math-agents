import Erdos1052Z11NearSixteenJointBound
import Erdos1052Z11NearSixteenElevenSupplier
import Erdos1052Z11NearElevenSupplier2012
import Erdos1052Z11NearSixteenHighHalfIndices
import Erdos1052Z11NearSixteenHighResidueCases
import Erdos1052Z11ElevenSupplierResidueBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenExcludeHighBinary

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenJointBound (core45_near_sixteen_binary_lt_6550 near_three_seed_tail_joint_constraints)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (core45_near_twelve_short_with_close)
open OMA.Erdos1052Z11NearThreeSeedTail (core45_near_three_seed_tail_at_sixteen)
open OMA.Erdos1052Z11NearSixteenElevenSupplier (near_three_seed_tail_eleven_supplies_nonseed)
open OMA.Erdos1052Z11NearElevenSupplier2012 (near_eleven_seed_supplier_lt_2012)
open OMA.Erdos1052Z11NearSixteenHighHalfIndices (core45_near_sixteen_high_half_index_cases)
open OMA.Erdos1052Z11NearSixteenHighResidueCases (near_sixteen_high_pair_residue_gt)
open OMA.Erdos1052Z11ElevenSupplierResidueBound (eleven_supplier_joint_residue_bound)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

/-- The sole eleven supplier and the finite residue comparison exclude the
binary exponents at least 5700 in the close profiles with at most sixteen exteriors. -/
theorem core45_near_sixteen_binary_lt_5700 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n < 5700 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 16 → m < 5700
  intro hCount
  by_contra! hmLo
  have hmHi : m < 6550 := core45_near_sixteen_binary_lt_6550 h hS hm4 he4 hb hCore hc hcD hCount
  have heLo : 838 ≤ e := core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨U, hU, hcU, hCard, hSmall, hVal2, hVal11, hProd, hErase⟩ :=
    core45_near_twelve_short_with_close h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨tail⟩ := core45_near_three_seed_tail_at_sixteen h hS hm4 he4 hb hCore hc hcD
    hmLo hCount hU hcU hCard hSmall hVal2 hVal11 hProd hErase
  let r := tail.nonseedPrime
  let y := tail.elevenPrime
  let d := tail.elevenCofactor
  let A := (1 + 11 ^ e) / 122
  let B := (2 : ℕ) ^ (m - 3273) * 11 ^ (e - 1773)
  let D := (2 : ℕ) ^ (m - 382) * 11 ^ (e - 932)
  let C := (2 : ℕ) ^ 12 * 10 ^ 872
  obtain ⟨hD, hEleven⟩ := near_three_seed_tail_joint_constraints tail hm4 hmLo
    (hmHi.trans (by decide : 6550 < 14390)) heLo
  obtain ⟨hSupply, hrFloor⟩ := near_three_seed_tail_eleven_supplies_nonseed tail hmLo
  have hDPos := Nat.mul_pos (Nat.mul_pos tail.minus_cofactor_pos tail.plus_cofactor_pos)
    tail.eleven_cofactor_pos
  have hdCap : d ≤ 10 ^ 853 :=
    (Nat.le_of_dvd hDPos (dvd_mul_left d (tail.minusCofactor * tail.plusCofactor))).trans
      tail.cofactor_product_le
  have heHi : e < 2012 := near_eleven_seed_supplier_lt_2012 hmLo tail.nonseed_prime.pos
    tail.eleven_cofactor_pos hdCap tail.eleven_eq hD hEleven hSupply
  obtain ⟨hs, hsLo, hsHi, ht, htLo, htHi⟩ :=
    core45_near_sixteen_high_half_index_cases h hS hm4 he4 hb hCore hc hcD hmLo heHi hCount
  have hB : B ∣ r + 1 := ((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd
    tail.nonseed_binary_dvd hEleven
  have hAEq : A = y * d := by
    dsimp only [A, e, y, d]
    rw [tail.eleven_eq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 122)]
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hOdd (p : ℕ) (hp : p ∈ T \ tail.smallPrimes) : Odd p := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    exact (hP p hpP).1.odd_of_ne_two (hP p hpP).2
  have hrOdd : Odd r := hOdd r (by rw [tail.tail_eq]; simp [r])
  have hyOdd : Odd y := hOdd y (by rw [tail.tail_eq]; simp [y])
  obtain ⟨l, hSource⟩ := hSupply
  have hRequired : (2 * B - A % (2 * B)) * (2 * D - 3 * C) ≤ 3 * A * C := by
    rw [hAEq]
    exact eleven_supplier_joint_residue_bound tail.eleven_cofactor_pos hrFloor hSource hB hrOdd hyOdd hD
  have hmEq : 2 * (padicValNat 2 n / 2) = m := by dsimp only [m]; omega
  have heEq : 2 * (n.factorization 11 / 2) = e := by dsimp only [e]; omega
  have hObstruction := near_sixteen_high_pair_residue_gt hs hsLo hsHi ht htLo htHi
  dsimp only at hObstruction
  rw [hmEq, heEq] at hObstruction
  exact hObstruction.not_ge hRequired

#print axioms core45_near_sixteen_binary_lt_5700

end OMA.Erdos1052Z11NearSixteenExcludeHighBinary
