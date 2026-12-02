import Erdos1052Z11NineNonseedWeightBudget
import Erdos1052Z11NineBinaryTwoNonseedChainBound
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11FarHeavyThirdNonseed
import Erdos1052Z11Core45ElevenExponentCases

namespace OMA.Erdos1052Z11NineHeavyNonseedElevenPath

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineNonseedWeightBudget (core45_nine_nonseed_weight_budget)
open OMA.Erdos1052Z11NineBinaryTwoNonseedChainBound
open OMA.Erdos1052Z11FiveLargeElevenSupplier
  (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FarHeavyThirdNonseed
  (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

/-- With nine large exteriors and two primes outside the seeds, a heaviest
nonseed is supplied by an eleven factor or by the other nonseed, which is
then itself supplied by an eleven factor. -/
theorem core45_nine_heavy_nonseed_eleven_path {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 9 → N.card = 2 →
      ∃ r s, N = {r,s} ∧ r ≠ s ∧ w s ≤ w r ∧
        m ≤ 1446 + (w r + w s) ∧ m / 4 + 6 ≤ w r ∧
        ∃ y ∈ E, r < y ∧
          (r ∣ y + 1 ∨
            r < s ∧ s < y ∧ r ∣ s + 1 ∧ s ∣ y + 1 ∧
              2 ^ (w r + w s) < y + 1) := by
  intro P T G m e E N w hCount hNine hTwo
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp
        (Finset.mem_of_mem_filter _ hp)).1))
  have hLarge (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hOdd (p : ℕ) (hp : p ∈ G) : Odd p :=
    (hPrime p hp).odd_of_ne_two (by have := hLarge p hp; omega)
  have hNSub : N ⊆ G := Finset.filter_subset _ _
  have hEOfDvd {p : ℕ} (hp : p ∈ G) (hd : p ∣ 1 + 11 ^ e) : p ∈ E :=
    Finset.mem_filter.mpr ⟨hp, (eleven_normalized_dvd_iff he4
      (hPrime p hp) (hLarge p hp)).mpr hd⟩
  obtain ⟨a, b', hab, hParts⟩ := Finset.card_eq_two.mp hTwo
  have hOrdered : ∃ r s, N = {r,s} ∧ r ≠ s ∧ w s ≤ w r := by
    rcases le_total (w b') (w a) with hba | hab'
    · exact ⟨a, b', hParts, hab, hba⟩
    · exact ⟨b', a, hParts.trans (Finset.pair_comm _ _), hab.symm, hab'⟩
  obtain ⟨r, s, hPair, hrs, hWeightOrder⟩ := hOrdered
  have hrN : r ∈ N := hPair.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hPair.symm ▸
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hrG := hNSub hrN
  have hsG := hNSub hsN
  have hrPrime := hPrime r hrG
  obtain ⟨hmLo, hMass⟩ :=
    core45_nine_nonseed_weight_budget h hS hm4 he4 hb hCore hCount hNine
  change 5314 ≤ m at hmLo
  change m + N.card ≤ 1448 + ∑ p ∈ N, w p at hMass
  have hrNotS : r ∉ ({s} : Finset ℕ) := by simpa using hrs
  rw [hTwo, hPair, Finset.sum_insert hrNotS, Finset.sum_singleton] at hMass
  have hBudget : m ≤ 1446 + (w r + w s) := by omega
  have hHeavy : m / 4 + 6 ≤ w r := by omega
  refine ⟨r, s, hPair, hrs, hWeightOrder, hBudget, hHeavy, ?_⟩
  obtain ⟨q, hqG, hqAfter, hqDvd⟩ :=
    core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  change q ∈ G at hqG
  by_cases hqEleven : q ∣ 1 + 11 ^ e
  · exact ⟨q, hEOfDvd hqG hqEleven, by omega, Or.inl hqDvd⟩
  have hqNotBinary : ¬ q ∣ 2 ^ m + 1 := by
    intro hqBinary
    have hSmall : w r ≤ m / 4 + 5 :=
      binary_successor_weight_le_of_binary_supplier hm4 (by omega)
        (hPrime q hqG) hrPrime.pos hqBinary hqDvd
    omega
  have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG, hqNotBinary, hqEleven⟩
  have hqEq : q = s := by
    rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hqN
    exact hqN.resolve_left (by omega)
  subst q
  obtain ⟨y, hyG, hyAfter, hyDvd⟩ :=
    core45_large_nonseed_has_successor_supplier h hS hb hCore hsN
  change y ∈ G at hyG
  have hyPrime := hPrime y hyG
  have hrLo : 3 ≤ r := by have := hLarge r hrG; omega
  have hsLo : 3 ≤ s := by have := hLarge s hsG; omega
  have hChainSize : (2 : ℕ) ^ (w r + w s) < y + 1 :=
    binary_two_nonseed_chain_succ_lower (hOdd y hyG) (hOdd s hsG) (hOdd r hrG)
      hsLo hrLo hyDvd hqDvd
  by_cases hyEleven : y ∣ 1 + 11 ^ e
  · exact ⟨y, hEOfDvd hyG hyEleven, by omega, Or.inr
      ⟨by omega, by omega, hqDvd, hyDvd, hChainSize⟩⟩
  have hyBinary : y ∣ 2 ^ m + 1 := by
    by_contra hyNotBinary
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNotBinary, hyEleven⟩
    rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hyN
    rcases hyN with hyR | hyS <;> omega
  have hyBound : y + 1 ≤ (2 : ℕ) ^ (m / 2 + 1) :=
    binary_prime_succ_le_of_seed_dvd (by omega) (Nat.odd_iff.mpr (by omega)) hyPrime
      (by rwa [show 2 * (m / 2) = m by omega])
  have hSum : w r + w s < m / 2 + 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      (hChainSize.trans_le hyBound)
  omega

/-- The eleven source above the heavier nonseed rules out both small
eleven exponents for this profile. -/
theorem core45_nine_two_nonseeds_eleven_ge_838 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → N.card = 2 → 838 ≤ e := by
  intro P T G m e N hCount hNine hTwo
  by_contra! heSmall
  have heCap : e ≤ 386 := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    rcases hCases with hCase | hCase | hCase <;> omega
  obtain ⟨r, s, _, _, hOrder, hBudget, _, y, hy, hLarger, _⟩ :=
    core45_nine_heavy_nonseed_eleven_path h hS hm4 he4 hb hCore hCount hNine hTwo
  have hmLo := (core45_nine_nonseed_weight_budget h hS hm4 he4 hb hCore hCount hNine).1
  change 5314 ≤ m at hmLo
  change padicValNat 2 (s + 1) ≤ padicValNat 2 (r + 1) at hOrder
  change m ≤ 1446 + (padicValNat 2 (r + 1) + padicValNat 2 (s + 1)) at hBudget
  have hrDvd : (2 : ℕ) ^ 1934 ∣ r + 1 :=
    (pow_dvd_pow 2 (show 1934 ≤ padicValNat 2 (r + 1) by omega)).trans
      pow_padicValNat_dvd
  change e % 4 = 2 at he4
  have hYPos : 0 < (1 + (11 : ℕ) ^ e) / 122 := Nat.div_pos
    ((by decide : (122 : ℕ) ≤ 1 + 11 ^ (2 : ℕ)).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (show 2 ≤ e by omega)) 1))
    (by decide)
  have hyDvd : y ∣ (1 + (11 : ℕ) ^ e) / 122 := (Finset.mem_filter.mp hy).2
  have hBound : (2 : ℕ) ^ 1934 ≤ 1 + 11 ^ (386 : ℕ) := calc
    _ ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos _) hrDvd
    _ ≤ y := hLarger
    _ ≤ _ := Nat.le_of_dvd hYPos hyDvd
    _ ≤ 1 + (11 : ℕ) ^ e := Nat.div_le_self _ _
    _ ≤ _ := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heCap) 1
  exact (by decide +kernel : 1 + (11 : ℕ) ^ 386 < 2 ^ 1934).not_ge hBound

#print axioms core45_nine_heavy_nonseed_eleven_path
#print axioms core45_nine_two_nonseeds_eleven_ge_838

end OMA.Erdos1052Z11NineHeavyNonseedElevenPath
