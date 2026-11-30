import Erdos1052Z11NearFourBounds
import Erdos1052Z11BinarySeedDvd
import Erdos1052Z11SeedGcdCancellation
import Erdos1052Z11NearEightCandidateData
import Mathlib.Data.Nat.GCD.BigOperators

namespace OMA.Erdos1052Z11NearEightBinaryCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourBounds (nearProducts near_products_eq)
open OMA.Erdos1052Z11BinarySeedDvd (binary_seed_dvd_simple_product)
open OMA.Erdos1052Z11SeedGcdCancellation (div_gcd_dvd_of_dvd_mul)
open OMA.Erdos1052Z11NearEightCandidates
  (nearEightCandidates nearEightCoreCandidates nearEightCoreList nearEightSourcePairs nearEightSourceList)

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

private def windowSeed (i : Fin 119) : ℕ := 2 ^ (418 + 4 * (i : ℕ)) + 1

private theorem valuation_window_index {m : ℕ} (hmLo : 418 ≤ m) (hmHi : m ≤ 890)
    (hm4 : m % 4 = 2) : ∃ i : Fin 119, m = 418 + 4 * (i : ℕ) := by
  refine ⟨⟨(m - 418) / 4, by omega⟩, ?_⟩
  dsimp
  omega

private def seedProduct : ℕ := (List.ofFn windowSeed).prod

private theorem window_seed_dvd_product (i : Fin 119) : windowSeed i ∣ seedProduct :=
  List.dvd_prod (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- At most 305 of the binary seed can be supplied by the enlarged close-prime core. -/
theorem near_eight_seed_gcd_le {m b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hmLo : 418 ≤ m) (hmHi : m ≤ 890) (hm4 : m % 4 = 2) :
    Nat.gcd (2 ^ m + 1) (nearProducts b c).2 ≤ 305 := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      Nat.gcd seedProduct (nearProducts b c).2 = 305 := by decide +kernel
  obtain ⟨i, rfl⟩ := valuation_window_index hmLo hmHi hm4
  have hDvd := Nat.gcd_dvd_gcd_of_dvd_left (nearProducts b c).2 (window_seed_dvd_product i)
  rw [hCheck b hb c hc] at hDvd
  exact Nat.le_of_dvd (by decide) hDvd

private def rankProduct (b c : ℕ) (rank : Fin 5) : ℕ :=
  (nearEightCoreList b c rank).prod * ((nearEightSourceList b c rank).map Prod.snd).prod

private def catalogProduct (b c : ℕ) : ℕ := (List.ofFn (rankProduct b c)).prod

private theorem products_coprime {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    seedProduct.Coprime (catalogProduct b c) := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private theorem candidate_dvd_rank_product {b c p : ℕ} {rank : Fin 5}
    (hp : p ∈ nearEightCandidates b c rank) : p ∣ rankProduct b c rank := by
  rcases Finset.mem_union.mp hp with hCore | hSource
  · have hMem : p ∈ nearEightCoreList b c rank := by
      simpa only [nearEightCoreCandidates, List.mem_toFinset] using hCore
    exact (List.dvd_prod hMem).trans (dvd_mul_right _ _)
  · obtain ⟨pair, hpPair, rfl⟩ := Finset.mem_image.mp hSource
    have hPair : pair ∈ nearEightSourceList b c rank := by
      simpa only [nearEightSourcePairs, List.mem_toFinset] using hpPair
    have hSnd : pair.2 ∈ (nearEightSourceList b c rank).map Prod.snd :=
      List.mem_map.mpr ⟨pair, hPair, rfl⟩
    exact (List.dvd_prod hSnd).trans (dvd_mul_left _ _)

/-- Each of the first five exterior catalogs is coprime to the binary seed throughout the window. -/
theorem near_eight_candidate_coprime {m b c p : ℕ} {rank : Fin 5} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hmLo : 418 ≤ m) (hmHi : m ≤ 890) (hm4 : m % 4 = 2)
    (hp : p ∈ nearEightCandidates b c rank) : (2 ^ m + 1).Coprime p := by
  obtain ⟨i, rfl⟩ := valuation_window_index hmLo hmHi hm4
  have hRank : rankProduct b c rank ∣ catalogProduct b c :=
    List.dvd_prod (List.mem_ofFn.mpr ⟨rank, rfl⟩)
  have hP := (candidate_dvd_rank_product hp).trans hRank
  exact (products_coprime hb hc).coprime_dvd_left (window_seed_dvd_product i) |>.coprime_dvd_right hP

/-- Cancel the first five exterior primes and the core from the binary seed to bound the last prime. -/
theorem last_prime_ge_of_binary_seed {m e b c p q r s u v z : ℕ} {P : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hmLo : 418 ≤ m) (hmHi : m ≤ 890)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hcP : c ∈ P)
    (hTail : P \ insert c (coreWith2179742219647188991 b) = {p, q, r, s, u, v, z})
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsu : s < u) (huv : u < v) (hvz : v < z)
    (hpList : p ∈ nearEightCandidates b c 0) (hqList : q ∈ nearEightCandidates b c 1)
    (hrList : r ∈ nearEightCandidates b c 2) (hsList : s ∈ nearEightCandidates b c 3)
    (huList : u ∈ nearEightCandidates b c 4) (hvBound : v < 161 * 10 ^ 26) :
    10 ^ 90 ≤ z := by
  let D := insert c (coreWith2179742219647188991 b)
  let H : Finset ℕ := {p, q, r, s, u}
  let T : Finset ℕ := {v, z}
  let a : ℕ := 2 ^ m + 1
  let B := (nearProducts b c).2
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  have hSplit : P \ D = H ∪ T := by
    rw [hTail]
    ext x
    simp only [H, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hHT : Disjoint H T := by
    refine Finset.disjoint_left.mpr fun x hx ht => ?_
    simp only [H, T, Finset.mem_insert, Finset.mem_singleton] at hx ht
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases ht with hEq | hEq <;> omega
  have hTProd : (∏ x ∈ T, x) = v * z := by simp [T, hvz.ne]
  have hDen := congrArg Prod.snd (near_products_eq hb hc)
  change B = ∏ x ∈ D, x at hDen
  have hWhole : (∏ x ∈ P, x) = (∏ x ∈ H, x) * (B * (v * z)) := by
    rw [← Finset.prod_sdiff (f := fun x => x) hDP, hSplit, Finset.prod_union hHT, hTProd, ← hDen]
    ac_rfl
  have hCoprime : a.Coprime (∏ x ∈ H, x) := by
    apply Nat.Coprime.prod_right
    intro x hx
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact near_eight_candidate_coprime hb hc hmLo hmHi hm4 hpList
    · exact near_eight_candidate_coprime hb hc hmLo hmHi hm4 hqList
    · exact near_eight_candidate_coprime hb hc hmLo hmHi hm4 hrList
    · exact near_eight_candidate_coprime hb hc hmLo hmHi hm4 hsList
    · exact near_eight_candidate_coprime hb hc hmLo hmHi hm4 huList
  have hDvd : a ∣ B * (v * z) :=
    hCoprime.dvd_of_dvd_mul_left (hWhole ▸ binary_seed_dvd_simple_product E hm4)
  have hGcd : Nat.gcd a B ≤ 305 := near_eight_seed_gcd_le hb hc hmLo hmHi hm4
  have hRemDvd : a / Nat.gcd a B ∣ v * z := div_gcd_dvd_of_dvd_mul (Nat.succ_pos _) hDvd
  have hVIn : v ∈ P := (Finset.mem_sdiff.mp (hTail.symm ▸ (by simp : v ∈ ({p, q, r, s, u, v, z} : Finset ℕ)))).1
  have hZIn : z ∈ P := (Finset.mem_sdiff.mp (hTail.symm ▸ (by simp : z ∈ ({p, q, r, s, u, v, z} : Finset ℕ)))).1
  have hRemLe := Nat.le_of_dvd (Nat.mul_pos (hP v hVIn).1.pos (hP z hZIn).1.pos) hRemDvd
  by_contra! hzSmall
  have hA : a ≤ ((161 * 10 ^ 26) * 10 ^ 90) * 305 := calc
    a = (a / Nat.gcd a B) * Nat.gcd a B := (Nat.div_mul_cancel (Nat.gcd_dvd_left a B)).symm
    _ ≤ ((161 * 10 ^ 26) * 10 ^ 90) * 305 :=
      Nat.mul_le_mul (hRemLe.trans (Nat.mul_le_mul hvBound.le hzSmall.le)) hGcd
  have hPow : (2 : ℕ) ^ 418 ≤ a :=
    (Nat.pow_le_pow_right (by decide) hmLo).trans (Nat.le_succ _)
  exact (by decide +kernel : ¬ (2 : ℕ) ^ 418 ≤ ((161 * 10 ^ 26) * 10 ^ 90) * 305) (hPow.trans hA)

end OMA.Erdos1052Z11NearEightBinaryCut
