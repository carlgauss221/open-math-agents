import Erdos1052Z11SixLargeShortElevenBinaryIndices
import Erdos1052Z11BoundedLargeElevenDivisor
import Erdos1052Z11SmallBinarySuccessorWeight
import Erdos1052Z11SixLargeElevenSupplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeShortElevenSharperBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BoundedLargeElevenDivisor (core45_bounded_large_eleven_divisor)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SmallBinarySuccessorWeight (core45_small_binary_successor_weight_le_1199)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11SixLargeShortElevenBinaryIndices
  (shortElevenBinarySurvivors core45_short_eleven_binary_half_index_mem_at_six_large)
open private large_eleven_supplier_of_weight_budget_for from Erdos1052Z11SixLargeElevenSupplier

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 3000

/-- The small exterior successor weights sharpen the binary bound when the
eleven exponent is 382 or 386. -/
theorem core45_m_lt_6408_of_short_eleven_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n < 6408 := by
  dsimp only
  intro hCount hG
  by_contra! hm
  obtain ⟨p, hp, hpD⟩ : ∃ p : ℕ, (p = 191 ∨ p = 193) ∧ p ∣ n.factorization 11 / 2 := by
    rcases heShort with he | he
    · exact ⟨191, Or.inl rfl, by rw [he]⟩
    · exact ⟨193, Or.inr rfl, by rw [he]⟩
  obtain ⟨y, hyG, hyNorm, _⟩ :=
    core45_bounded_large_eleven_divisor h hS hm4 he4 hb hCore hCount hp hpD
  have h122 : 122 ∣ 1 + 11 ^ n.factorization 11 := by
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  have hyRaw := hyNorm.trans (Nat.div_dvd_of_dvd h122)
  have hyPrime : y.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hyG).1).1)))
  have hyLo : 5 < y := (by decide : (5 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  obtain ⟨_, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hyNotB : ¬ y ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hRaw
    have hyMul : y ∣ 5 * ((2 ^ padicValNat 2 n + 1) / 5) := by
      rwa [Nat.mul_div_cancel' (five_dvd_binary_seed hm4)]
    have hyX := (hyPrime.dvd_mul.mp hyMul).resolve_left
      (fun hd => hyLo.not_ge (Nat.le_of_dvd (by decide) hd))
    exact (hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyNorm).symm) hyX
  have hSmall := core45_small_binary_successor_weight_le_1199 h hS hm4 he4 hb hCore hCount
  obtain ⟨hNonempty, hNCard, hBudget⟩ :=
    core45_six_large_nonseed_budget_of_small_weight (B := 1199) (y := y)
      h hS hm4 he4 hb hCore hCount hG hyG hyRaw hyNotB hSmall
  obtain ⟨hPrime, hNext, hNoBinary, hBinaryBound⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 528) h hS hm4 he4 hb hCore hm
  obtain ⟨r, _, z, _, hzDvd, hrz, hWeight⟩ :=
    large_eleven_supplier_of_weight_budget_for (loss := 528) hm hNonempty hNCard
      (hBudget.trans (Nat.add_le_add_right (by decide : (379 + 1199 + 5 : ℕ) ≤ 3 * 528) _))
      hPrime hNext hNoBinary hBinaryBound
  have hrPow : 2 ^ (padicValNat 2 n / 3 - 528) ∣ r + 1 :=
    (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
  have hrLarge := Nat.le_of_dvd (Nat.succ_pos r) hrPow
  have hzHi := Nat.le_of_dvd (by positivity : 0 < 1 + (11 : ℕ) ^ n.factorization 11) hzDvd
  have hSeedSmall : 1 + 11 ^ n.factorization 11 < (2 : ℕ) ^ 1608 := by
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  have hSeedLarge : (2 : ℕ) ^ 1608 ≤ 2 ^ (padicValNat 2 n / 3 - 528) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  omega

/-- The sharpened valuation bound leaves nine possible binary half-indices
in the short eleven branch. -/
theorem core45_nine_binary_half_indices_of_short_eleven_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 →
      padicValNat 2 n / 2 ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083} : Finset ℕ) := by
  dsimp only
  intro hCount hG
  have hm := core45_m_lt_6408_of_short_eleven_six_large h hS hm4 he4 hb hCore heShort hCount hG
  have hOld := core45_short_eleven_binary_half_index_mem_at_six_large
    h hS hm4 he4 hb hCore heShort hCount hG
  have hNew : padicValNat 2 n / 2 ∈ shortElevenBinarySurvivors.filter (fun s => s < 3204) :=
    Finset.mem_filter.mpr ⟨hOld, by omega⟩
  have hCatalog : shortElevenBinarySurvivors.filter (fun s => s < 3204) =
      ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083} : Finset ℕ) := by
    decide +kernel
  exact hCatalog ▸ hNew

#print axioms core45_m_lt_6408_of_short_eleven_six_large
#print axioms core45_nine_binary_half_indices_of_short_eleven_six_large

end OMA.Erdos1052Z11SixLargeShortElevenSharperBudget
