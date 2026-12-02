import Erdos1052Z11NearSevenLargeSmallSeedSupportAtTwenty
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedSupportAtTwenty
  (core45_near_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

private def weight (p : ℕ) : ℕ := padicValNat 2 (p + 1)

private def heavyNearEight : Finset ℕ :=
  {553121341405555804589785087, 618970019642690137449562111, 6436321063628285726135681023,
    299581489507062026525588062207, 368102252705397387954501976063,
    2024562389879685633749760868351, 24726727294247722887009328431103}

private theorem close_weight {c : ℕ} (hc : c ∈ closePrimes) : weight c = 30 :=
  (by decide +kernel : ∀ p ∈ closePrimes, weight p = 30) c hc

private theorem heavy_coverage :
    nearEightPrimeList.all (fun p => decide ((p + 1) % 2 ^ 72 ≠ 0 ∨ p ∈ heavyNearEight)) = true := by
  decide +kernel

private theorem heavy_excess :
    (∑ p ∈ heavyNearEight, (weight p - 71)) = 60 := by
  decide +kernel

private theorem near_nine_catalog_weight_le {U : Finset ℕ} {c : ℕ}
    (hc : c ∈ closePrimes) (hcU : c ∈ U) (hCard : U.card = 9)
    (hCat : ∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearEightPrimeList) :
    (∑ p ∈ U, weight p) ≤ 658 := by
  let V := U.erase c
  have hVCard : V.card = 8 := by
    change (U.erase c).card = 8
    rw [Finset.card_erase_of_mem hcU, hCard]
  have hExceptional : V.filter (fun p => 71 < weight p) ⊆ heavyNearEight := by
    intro p hp
    obtain ⟨hpV, hpHigh⟩ := Finset.mem_filter.mp hp
    have hpU : p ∈ U := Finset.mem_of_mem_erase hpV
    rcases hCat p hpU with hpClose | hpCat
    · exact (hpHigh.not_ge ((close_weight hpClose).le.trans (by decide))).elim
    · have hCase : (p + 1) % 2 ^ 72 ≠ 0 ∨ p ∈ heavyNearEight :=
        of_decide_eq_true (List.all_eq_true.mp heavy_coverage p hpCat)
      have hpDvd : (2 : ℕ) ^ 72 ∣ p + 1 :=
        (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) (Nat.succ_ne_zero p)).mpr
          (by change 72 ≤ weight p; omega)
      exact hCase.resolve_left (fun hNo => hNo (Nat.dvd_iff_mod_eq_zero.mp hpDvd))
  have hExcess : (∑ p ∈ V, (weight p - 71)) ≤ 60 := calc
    _ = ∑ p ∈ V.filter (fun p => 71 < weight p), (weight p - 71) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : 71 < weight p
      · rw [if_pos hp]
      · rw [if_neg hp, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hp)]
    _ ≤ ∑ p ∈ heavyNearEight, (weight p - 71) :=
      Finset.sum_le_sum_of_subset_of_nonneg hExceptional (fun _ _ _ => Nat.zero_le _)
    _ = _ := heavy_excess
  have hVWeight : (∑ p ∈ V, weight p) ≤ 71 * 8 + ∑ p ∈ V, (weight p - 71) := calc
    _ ≤ ∑ p ∈ V, (71 + (weight p - 71)) := Finset.sum_le_sum fun p _ => by omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hVCard]
      norm_num
  have hSplit : (∑ p ∈ V, weight p) + weight c = ∑ p ∈ U, weight p :=
    Finset.sum_erase_add U weight hcU
  have hcWeight := close_weight hc
  omega

/-- Nine catalogued minima contribute at most 658 to the binary weight.
Each remaining small seed factor replaces one contribution of at most 149
with a contribution of one. -/
theorem core45_near_seven_large_small_seed_weight_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 →
      (∑ p ∈ S, padicValNat 2 (p + 1)) + 148 * K.card ≤ 1254 := by
  intro P T S G m e K hCount hG
  change (∑ p ∈ S, weight p) + 148 * K.card ≤ 1254
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨_, _, U, hUS, hUCard, hcU, hCat, hAvoid, _⟩ :=
    core45_near_seven_large_small_seed_support_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
  change U ⊆ S at hUS
  have hUWeight := near_nine_catalog_weight_le hc hcU hUCard hCat
  have hKSub : K ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hAvoid p hpU).1 (hAvoid p hpU).2⟩
  have hSCard : S.card ≤ 13 := by
    have hPartition : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  let R := (S \ U) \ K
  have hRestCard : R.card + K.card ≤ 4 := by
    have hUSizes := Finset.card_sdiff_add_card_eq_card hUS
    change (S \ U).card + U.card = S.card at hUSizes
    have hKSizes := Finset.card_sdiff_add_card_eq_card hKSub
    change R.card + K.card = (S \ U).card at hKSizes
    omega
  have hSeedWeight (p : ℕ) (hp : p ∈ K) : weight p = 1 := by
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpS).1).1
    obtain ⟨hpTwo, hpFactors⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hpP).1
    have hpPrime := Nat.prime_of_mem_primeFactors hpFactors
    rcases hpSeed with hpBinary | hpEleven
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpBinary
    · exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpEleven)
  have hKWeight : (∑ p ∈ K, weight p) = K.card := by
    rw [Finset.sum_congr rfl hSeedWeight]
    simp
  have hRWeight : (∑ p ∈ R, weight p) ≤ 149 * R.card := calc
    _ ≤ ∑ _p ∈ R, (149 : ℕ) := Finset.sum_le_sum fun p hp =>
      binary_weight_le_of_bound
        (Nat.lt_succ_of_le (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2)
        (by decide +kernel : 10 ^ 45 + 1 < 2 ^ (149 + 1))
    _ = _ := by simp [Nat.mul_comm]
  rw [← Finset.sum_sdiff hUS, ← Finset.sum_sdiff hKSub, hKWeight]
  change (∑ p ∈ R, weight p) + K.card + (∑ p ∈ U, weight p) + 148 * K.card ≤ 1254
  omega

#print axioms core45_near_seven_large_small_seed_weight_at_twenty

end OMA.Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty
