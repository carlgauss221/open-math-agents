import Erdos1052Z11WeightedSecondExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SpecialThirdCompanions

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open private free from Erdos1052Z11Core45FarSieveData
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

/-- Possible companions of the far prime whose successor source may be the third exterior prime. -/
def specialCompanions (b : ℕ) : Finset ℕ :=
  ((farCandidates b).filter fun t =>
    t < 574669824898593973831 ∧ ¬ t ∣ 574669824898593973831 + 1 ∧
      ∀ c ∈ free b, ¬ (c ∣ t + 1 ∧ c ∣ 574669824898593973831 + 1)) ∪
  ((secondCandidates b).filter fun t =>
    574669824898593973831 < t ∧ t < 900000000000000000000 ∧ ¬ 574669824898593973831 ∣ t + 1 ∧
      ∀ c ∈ free b, ¬ (c ∣ t + 1 ∧ c ∣ 574669824898593973831 + 1))

/-- A weighted pair containing the distinguished prime furnishes a companion. -/
theorem companion_of_pair {b p q : ℕ} (hPair : (p, q) ∈ weightedSecondPairs b)
    (hA : p = 574669824898593973831 ∨ q = 574669824898593973831) :
    ∃ t ∈ specialCompanions b,
      (p = 574669824898593973831 ∧ q = t) ∨ (p = t ∧ q = 574669824898593973831) := by
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hProduct, hCompatible⟩ := Finset.mem_filter.mp hIndependent
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hProduct
  change compatible b p q at hCompatible
  rcases hCompatible with ⟨hpq, hNotDiv, hUnique⟩
  rcases hA with h | h
  · subst p
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hpq, hqHi, hNotDiv, ?_⟩),
      Or.inl ⟨rfl, rfl⟩⟩
    intro c hc hDiv
    exact hUnique c hc ⟨hDiv.2, hDiv.1⟩
  · subst q
    exact ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpq, hNotDiv, hUnique⟩),
      Or.inr ⟨rfl, rfl⟩⟩

/-- Both companion tables fit the far-prime table and the weighted second cutoff. -/
theorem companion_bounds {b t : ℕ} (hb : b ∈ partners) (ht : t ∈ specialCompanions b) :
    t ∈ farCandidates b ∧ t ≠ 574669824898593973831 ∧ t < 900000000000000000000 := by
  have hCheck : ∀ b ∈ partners, ∀ t ∈ specialCompanions b,
      t ∈ farCandidates b ∧ t ≠ 574669824898593973831 ∧ t < 900000000000000000000 := by
    decide +kernel
  exact hCheck b hb t ht

theorem companion_counts :
    (specialCompanions 57541523965341613).card = 18 ∧
      (specialCompanions 57541523968855453).card = 15 := by
  decide +kernel

/-- The two successors below the cutoff whose odd part apart from powers of 11 is
the distinguished third exterior prime are composite. -/
theorem no_source_of_special {x a j : ℕ} (hPrime : x.Prime) (ha : 0 < a)
    (hEq : x + 1 = 2 ^ a * 11 ^ j * 1149339649797187947661)
    (hHi : x < 6700000000000000000000) : False := by
  have hCap : 2 ^ a * 11 ^ j * 1149339649797187947661 ≤ 6700000000000000000000 :=
    hEq ▸ Nat.succ_le_of_lt hHi
  have haBound : a ≤ 2 := by
    by_contra! h
    have hPow : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hEleven : 1 ≤ 11 ^ j := Nat.one_le_pow j 11 (by decide)
    have hProduct := Nat.mul_le_mul hPow hEleven
    have hContra := (Nat.mul_le_mul_right 1149339649797187947661 hProduct).trans hCap
    exact (by decide : ¬ 8 * 1 * 1149339649797187947661 ≤ 6700000000000000000000) hContra
  have hjZero : j = 0 := by
    by_contra h
    have hPow : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hEleven : 11 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (Nat.pos_of_ne_zero h)
    have hProduct := Nat.mul_le_mul hPow hEleven
    have hContra := (Nat.mul_le_mul_right 1149339649797187947661 hProduct).trans hCap
    exact (by decide : ¬ 2 * 11 * 1149339649797187947661 ≤ 6700000000000000000000) hContra
  rw [hjZero, pow_zero, mul_one] at hEq
  have haCases : a = 1 ∨ a = 2 := by omega
  rcases haCases with rfl | rfl
  · norm_num at hEq
    have hx : x = 2298679299594375895321 := by omega
    rw [hx] at hPrime
    exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 2298679299594375895321)
      (by decide) (by decide) hPrime
  · norm_num at hEq
    have hx : x = 4597358599188751790643 := by omega
    rw [hx] at hPrime
    exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4597358599188751790643)
      (by decide) (by decide) hPrime

end OMA.Erdos1052Z11SpecialThirdCompanions
