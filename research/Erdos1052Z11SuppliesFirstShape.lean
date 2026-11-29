import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11Core45FarSieveTable
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SuppliesFirstShape

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private pair_product_le from Erdos1052Z11SupportedSieveAfterCore38

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem far_floor :
    ∀ b ∈ partners, ∀ p ∈ farCandidates b, 58922351164924629223 ≤ p := by
  decide +kernel

/-- A bounded second exterior prime supplying the first far prime
has no other odd successor factor apart from 11. -/
theorem supplies_first_shape {m e b p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P) (hpFar : p ∈ farCandidates b) (hq : q ∈ P)
    (hqOut : q ∉ insert p (coreWith2179742219647188991 b))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 →
      r ∈ insert p (coreWith2179742219647188991 b))
    (hHi : q < 6700000000000000000000) (hSupplies : p ∣ q + 1) :
    ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 6 ∧ j ≤ 1 ∧ q + 1 = 2 ^ a * 11 ^ j * p := by
  let C := coreWith2179742219647188991 b
  have hpLo := far_floor b hb p hpFar
  have hpPrime := (hP p hp).1
  obtain ⟨hFree, hEleven, hCover⟩ := free_data b hb
  have hCore' : insert p C ⊆ P := Finset.insert_subset hp hCore
  have hFree' : insert p (free b) ⊆ insert p C :=
    Finset.insert_subset (Finset.mem_insert_self _ _)
      (fun _ hc => Finset.mem_insert_of_mem (hFree hc))
  have hEleven' : 11 ∉ insert p (free b) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hEq | hc
    · omega
    · exact hEleven hc
  have hCover' : ∀ c ∈ insert p C,
      c = 5 ∨ c = 61 ∨ c ∈ insert p (free b) ∨ ∃ r ∈ insert p C, c ∣ r + 1 := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_self _ _)))
    rcases hCover c hc with hFive | hSixtyOne | hcFree | ⟨r, hr, hd⟩
    · exact Or.inl hFive
    · exact Or.inr (Or.inl hSixtyOne)
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem hcFree)))
    · exact Or.inr (Or.inr (Or.inr ⟨r, Finset.mem_insert_of_mem hr, hd⟩))
  obtain ⟨a, j, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore' hFree' hEleven' hCover' hq hqOut hFactors
  have hPrime {c : ℕ} (hc : c ∈ T) : c.Prime := (hP c (hCore' (hFree' (hT hc)))).1
  have hpT : p ∈ T := by
    rw [hEq] at hSupplies
    rcases hpPrime.dvd_mul.mp hSupplies with hPowers | hProduct
    · rcases hpPrime.dvd_mul.mp hPowers with hTwo | hEleven
      · have hEq := Nat.prime_eq_prime_of_dvd_pow hpPrime Nat.prime_two hTwo
        omega
      · have hEq := Nat.prime_eq_prime_of_dvd_pow hpPrime (by decide : Nat.Prime 11) hEleven
        omega
    · obtain ⟨c, hc, hd⟩ := (Prime.dvd_finsetProd_iff hpPrime.prime fun c : ℕ => c).mp hProduct
      have hEq := (Nat.prime_dvd_prime_iff_eq hpPrime (hPrime hc)).mp hd
      exact hEq.symm ▸ hc
  have hTwo : (2 : ℕ) ≤ 2 ^ a :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hBound : 2 * (∏ c ∈ T, c) ≤ 6700000000000000000000 := by
    calc
      _ ≤ (2 ^ a * 11 ^ j) * ∏ c ∈ T, c :=
        Nat.mul_le_mul_right _ (hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity)))
      _ ≤ _ := hEq ▸ Nat.succ_le_of_lt hHi
  have hTonly : T = {p} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hpT, ?_⟩
    intro c hc
    by_contra hNe
    have hcLo := free_lower b hb c ((Finset.mem_insert.mp (hT hc)).resolve_left hNe)
    have hPos : 0 < ∏ r ∈ T, r := Finset.prod_pos fun r hr => (hPrime hr).pos
    have hPair := pair_product_le hPos hpT hc (Ne.symm hNe) hBound
    have hBad := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpLo) hcLo).trans hPair
    exact (by decide : ¬ 2 * 58922351164924629223 * 907039141 ≤ 6700000000000000000000) hBad
  rw [hTonly, Finset.prod_singleton] at hEq
  have hHi' : 2 ^ a * 11 ^ j * p ≤ 6700000000000000000000 := hEq ▸ Nat.succ_le_of_lt hHi
  have haBound : a ≤ 6 := by
    by_contra! h
    have hPow : 2 ^ 7 ≤ 2 ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 7 ≤ a from h)
    have hBad := (Nat.mul_le_mul
      (hPow.trans (Nat.le_mul_of_pos_right (2 ^ a) (by positivity : 0 < 11 ^ j))) hpLo).trans hHi'
    exact (by decide : ¬ 2 ^ 7 * 58922351164924629223 ≤ 6700000000000000000000) hBad
  have hjBound : j ≤ 1 := by
    by_contra! h
    have hPow : 11 ^ 2 ≤ 11 ^ j :=
      Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (show 2 ≤ j from h)
    have hBad := (Nat.mul_le_mul (Nat.mul_le_mul hTwo hPow) hpLo).trans hHi'
    exact (by decide : ¬ 2 * 11 ^ 2 * 58922351164924629223 ≤ 6700000000000000000000) hBad
  exact ⟨a, j, ha, haBound, hjBound, hEq⟩

end OMA.Erdos1052Z11SuppliesFirstShape
