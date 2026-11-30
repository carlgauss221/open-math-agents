import Erdos1052Z11SixLargeShortElevenSharperBudget
import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11ShortElevenLargeComplement
import Erdos1052Z11ShortElevenChainResidue
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ShortElevenSmallWeightClosure

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BoundedLargeElevenDivisor (core45_bounded_large_eleven_divisor)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11SixLargeShortElevenSharperBudget
  (core45_nine_binary_half_indices_of_short_eleven_six_large)
open OMA.Erdos1052Z11ShortElevenLargeComplement (core45_short_eleven_large_complement)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_short_eleven_terminal_of_chain)
open private large_eleven_supplier_path_of_weight_budget from Erdos1052Z11SixLargeElevenSupplier
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1024

private theorem weight_after_prefix_with_seed {S U : Finset ℕ} {p : ℕ}
    (hSub : U ⊆ S) (hCard : S.card ≤ 12) (hCut : ∀ q ∈ S, q ≤ 10 ^ 45)
    (hp : p ∈ S) (hpU : p ∉ U) (hpWeight : padicValNat 2 (p + 1) = 1) :
    (∑ q ∈ S, padicValNat 2 (q + 1)) ≤
      (∑ q ∈ U, padicValNat 2 (q + 1)) + 1 + (11 - U.card) * 149 := by
  let W := fun q : ℕ => padicValNat 2 (q + 1)
  let V := S \ U
  have hpV : p ∈ V := Finset.mem_sdiff.mpr ⟨hp, hpU⟩
  have hVCard : (V.erase p).card ≤ 11 - U.card := by
    rw [Finset.card_erase_of_mem hpV]
    change (S \ U).card - 1 ≤ 11 - U.card
    rw [Finset.card_sdiff_of_subset hSub]
    omega
  have hRest : (∑ q ∈ V.erase p, W q) ≤ (11 - U.card) * 149 := calc
    _ ≤ ∑ _q ∈ V.erase p, 149 := Finset.sum_le_sum fun q hq =>
      binary_weight_le_of_bound (Nat.lt_succ_of_le (hCut q
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1)) (by decide +kernel)
    _ = (V.erase p).card * 149 := by simp
    _ ≤ _ := Nat.mul_le_mul_right 149 hVCard
  have hV : (∑ q ∈ V, W q) = (∑ q ∈ V.erase p, W q) + 1 := by
    rw [← Finset.sum_erase_add _ W hpV, show W p = 1 from hpWeight]
  have hSum : (∑ q ∈ V, W q) + (∑ q ∈ U, W q) = ∑ q ∈ S, W q := Finset.sum_sdiff hSub
  change (∑ q ∈ S, W q) ≤ (∑ q ∈ U, W q) + 1 + (11 - U.card) * 149
  omega

/-- In the short eleven branch a seeded small prime outside a checked prefix
can be charged weight one. The resulting budget excludes six large exteriors. -/
theorem core45_short_eleven_impossible_of_prefix_weight {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 18 → G.card ≤ 6 →
    (∃ U ⊆ S, (∀ p ∈ U, ¬ p ∣ Y) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) + 1 + (11 - U.card) * 149 ≤ 876) → False := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let m := padicValNat 2 n
  change T.card ≤ 18 → G.card ≤ 6 →
    (∃ U ⊆ S, (∀ p ∈ U, ¬ p ∣ Y) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) + 1 + (11 - U.card) * 149 ≤ 876) → False
  intro hCount hG ⟨U, hU, hUNo, hUWeight⟩
  have hmLo : 5114 ≤ m := by
    have hIndex := core45_nine_binary_half_indices_of_short_eleven_six_large
      h hS hm4 he4 hb hCore heShort hCount hG
    have hIndexLo : ∀ x ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083} : Finset ℕ),
        2557 ≤ x := by decide +kernel
    have hmHalf : 2557 ≤ m / 2 := hIndexLo _ hIndex
    omega
  obtain ⟨i, hi, hiD⟩ : ∃ i : ℕ, (i = 191 ∨ i = 193) ∧ i ∣ n.factorization 11 / 2 := by
    rcases heShort with he | he
    · exact ⟨191, Or.inl rfl, by rw [he]⟩
    · exact ⟨193, Or.inr rfl, by rw [he]⟩
  obtain ⟨y, hyG, hyY, _⟩ := core45_bounded_large_eleven_divisor h hS hm4 he4 hb hCore hCount hi hiD
  have h122 : 122 ∣ 1 + 11 ^ n.factorization 11 := by
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  have hyRaw := hyY.trans (Nat.div_dvd_of_dvd h122)
  have hPrime {p : ℕ} (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hTwo {p : ℕ} (hp : p ∈ T) : p ≠ 2 :=
    (Finset.mem_erase.mp (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1)).1
  obtain ⟨_, p, hpS, hpY⟩ := core45_short_eleven_large_complement h hS hm4 he4 hb hCore
    heShort hCount hG hyG hyRaw
  have hpU : p ∉ U := fun hpU => hUNo p hpU hpY
  have hpT := (Finset.mem_filter.mp hpS).1
  have hWeightP : padicValNat 2 (p + 1) = 1 := binary_weight_of_even_seed
    (hPrime hpT) (hTwo hpT) (by omega : n.factorization 11 % 2 = 0)
    (by simpa only [Nat.add_comm] using hpY.trans (Nat.div_dvd_of_dvd h122))
  have hSmall : S.card ≤ 12 := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hWeight := (weight_after_prefix_with_seed hU hSmall (fun q hq => (Finset.mem_filter.mp hq).2)
    hpS hpU hWeightP).trans hUWeight
  obtain ⟨_, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hyPrime := hPrime (Finset.mem_filter.mp hyG).1
  have hyLo : 5 < y := (by decide : (5 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  have hyNotB : ¬ y ∣ 2 ^ m + 1 := by
    intro hRaw
    have hyMul : y ∣ 5 * ((2 ^ m + 1) / 5) := by
      rwa [Nat.mul_div_cancel' (five_dvd_binary_seed hm4)]
    have hyX := (hyPrime.dvd_mul.mp hyMul).resolve_left
      (fun hd => hyLo.not_ge (Nat.le_of_dvd (by decide) hd))
    exact (hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm) hyX
  obtain ⟨hNE, hNCard, hBudget⟩ :=
    core45_six_large_nonseed_budget_of_small_weight (B := 876) (y := y)
      h hS hm4 he4 hb hCore hCount hG hyG hyRaw hyNotB hWeight
  have hm : 12 * (420 + 6) ≤ m := by omega
  obtain ⟨hGPrime, hNext, hNoBinary, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 420) h hS hm4 he4 hb hCore hm
  obtain ⟨r, _, z, hzG, hzRaw, hChain, hrWeight⟩ :=
    large_eleven_supplier_path_of_weight_budget (loss := 420) hm hNE hNCard hBudget
      hGPrime hNext hNoBinary hBinCap
  change m / 3 - 420 ≤ padicValNat 2 (r + 1) at hrWeight
  have hrPow : 2 ^ 666 ∣ r + 1 :=
    (pow_dvd_pow 2 (show 666 ≤ padicValNat 2 (r + 1) from by omega)).trans pow_padicValNat_dvd
  have hzY := (core45_short_eleven_large_complement h hS hm4 he4 hb hCore heShort
    hCount hG hzG hzRaw).1
  exact no_short_eleven_terminal_of_chain hrPow heShort hzY hChain

#print axioms core45_short_eleven_impossible_of_prefix_weight

end OMA.Erdos1052Z11ShortElevenSmallWeightClosure
