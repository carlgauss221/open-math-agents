import Erdos1052Z11NearSixthDirectOrderFirstNear
import Erdos1052Z11NearSixthDirectOrderFirstFarther
import Erdos1052Z11NearSixthDirectOrderSecondNear
import Erdos1052Z11NearSixthDirectOrderSecondFarther
import Erdos1052Z11NearNineBinaryIndexCatalogs
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NearSixthDirectOrderChecks

open OMA.Erdos1052Z11NearSixthDirectOrderNumeric
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearGroupedSixthMultiplierData (nearGroupedSixthCoreMultiplierList)
open OMA.Erdos1052Z11NearFiveCandidateSupport (nearFirstFourCandidateList)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList)
open OMA.Erdos1052Z11NearNineBinaryIndexCatalogs (nearSingleSophieNineBinaryIndexList)

private theorem index_product_eq : nearSingleSophieNineBinaryIndexList.prod = indexProduct := by
  decide +kernel

private theorem foldl_product_mod_eq (xs : List ℕ) (a : ℕ) :
    Nat.ModEq indexProduct
      (xs.foldl (fun acc x => acc * x % indexProduct) a) (a * xs.prod) := by
  induction xs generalizing a with
  | nil => simp [Nat.ModEq]
  | cons x xs ih =>
    simpa only [List.foldl_cons, List.prod_cons, Nat.mul_assoc] using
      (ih ((a * x) % indexProduct)).trans
        ((Nat.mod_modEq (a * x) indexProduct).mul_right xs.prod)

private theorem no_index_divisor {xs : List ℕ} {s n : ℕ}
    (hs : s ∈ nearSingleSophieNineBinaryIndexList)
    (hChecked : checkFactors xs = true) (hn : n ∈ xs) : ¬ s ∣ n := by
  intro hd
  have hsProduct : s ∣ indexProduct := index_product_eq ▸ List.dvd_prod hs
  have hMod : Nat.ModEq indexProduct (modularProduct xs) xs.prod := by
    simpa only [modularProduct, Nat.one_mul] using foldl_product_mod_eq xs 1
  have hsRaw : s ∣ xs.prod := hd.trans (List.dvd_prod hn)
  have hsReduced : s ∣ modularProduct xs :=
    Nat.modEq_zero_iff_dvd.mp ((hMod.of_dvd hsProduct).trans hsRaw.modEq_zero_nat)
  have hGcd : Nat.gcd (modularProduct xs) indexProduct = 1 := of_decide_eq_true hChecked
  have hDvdOne := Nat.dvd_gcd hsReduced hsProduct
  rw [hGcd, Nat.dvd_one] at hDvdOne
  subst s
  exact (by decide : 1 ∉ nearSingleSophieNineBinaryIndexList) hs

private theorem direct_order_certificates {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (List.range 28).all (coreOrderCheck b c) = true ∧
      (List.range 9).all (knownSourceOrderCheck b c) = true := by
  have hbCases : ∀ b ∈ partners, b = 57541523965341613 ∨ b = 57541523968855453 := by
    decide +kernel
  have hcCases : ∀ c ∈ closePrimes, c = 25364273089539473407 ∨ c = 40509232342592651263 := by
    decide +kernel
  rcases hbCases b hb with rfl | rfl <;> rcases hcCases c hc with rfl | rfl
  · exact first_near_checks
  · exact first_farther_checks
  · exact second_near_checks
  · exact second_farther_checks

/-- A sixth exterior supported only by the close core fails the necessary
binary order at the nine remaining indices. -/
theorem near_sixth_core_order_check {b c s M j : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hs : s ∈ nearSingleSophieNineBinaryIndexList)
    (hM : M ∈ nearGroupedSixthCoreMultiplierList b c) (hj : j ≤ 27)
    (hLo : 5 < 2 * 11 ^ j * M - 1) (hHi : 2 * 11 ^ j * M - 1 < 10 ^ 29) :
    ¬ (4 * s) ∣ (2 * 11 ^ j * M - 1) - 1 := by
  let p := 2 * 11 ^ j * M - 1
  change 5 < p at hLo
  change p < 10 ^ 29 at hHi
  change ¬ (4 * s) ∣ p - 1
  intro hd
  have hFour := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hd)
  have hFactor : p - 1 ∈ (nearGroupedSixthCoreMultiplierList b c).map
      (fun d => coreFactor (2 * 11 ^ j * d - 1)) :=
    List.mem_map.mpr ⟨M, hM, if_pos ⟨hLo, hHi, hFour⟩⟩
  have hChecked := List.all_eq_true.mp (direct_order_certificates hb hc).1 j
    (List.mem_range.mpr (by omega))
  exact no_index_divisor hs hChecked hFactor ((dvd_mul_left s 4).trans hd)

/-- A sixth exterior with a known earlier source has no surviving binary
order. A candidate divisible by three cannot be an exterior prime above three. -/
theorem near_sixth_known_source_order_check {b c s d j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hs : s ∈ nearSingleSophieNineBinaryIndexList)
    (hd : d ∈ nearFirstFourCandidateList b c ∨ d ∈ nearFifthHighCoreList b c) (hj : j ≤ 8)
    (hLo : 3 < 2 * 11 ^ j * d - 1) (hHi : 2 * 11 ^ j * d - 1 < 10 ^ 29)
    (hxPrime : (2 * 11 ^ j * d - 1).Prime) :
    ¬ (4 * s) ∣ (2 * 11 ^ j * d - 1) - 1 := by
  let p := 2 * 11 ^ j * d - 1
  change 3 < p at hLo
  change p < 10 ^ 29 at hHi
  change p.Prime at hxPrime
  change ¬ (4 * s) ∣ p - 1
  intro hOrder
  have hNoThree : p % 3 ≠ 0 := by
    intro hThree
    rcases (Nat.dvd_prime hxPrime).mp (Nat.dvd_of_mod_eq_zero hThree) with hOne | hEq <;> omega
  have hFour := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hOrder)
  have hFactor : p - 1 ∈ (nearFirstFourCandidateList b c ++ nearFifthHighCoreList b c).map
      (fun d => knownSourceFactor (2 * 11 ^ j * d - 1)) :=
    List.mem_map.mpr ⟨d, List.mem_append.mpr hd, if_pos ⟨hHi, hNoThree, hFour⟩⟩
  have hChecked := List.all_eq_true.mp (direct_order_certificates hb hc).2 j
    (List.mem_range.mpr (by omega))
  exact no_index_divisor hs hChecked hFactor ((dvd_mul_left s 4).trans hOrder)

#print axioms near_sixth_core_order_check
#print axioms near_sixth_known_source_order_check

end OMA.Erdos1052Z11NearSixthDirectOrderChecks
