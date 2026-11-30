import Erdos1052Z11NearSixteenElevenHalfIndexSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeElevenWindowCounts

open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
  (nearSixteenElevenSurvivors nearUpperElevenExcluded near_sixteen_eleven_survivors_card)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11NearElevenWitnessCardinality (upper_witness_indices_subset)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fast_prime_check_iff)
open private upperIndicesList upper_indices_chain from Erdos1052Z11NearElevenWitnessCardinality
open private primeCount prime_count_split count_16800 count_18000 count_19200 count_20400
  from Erdos1052Z11NearUpperPrimeCount

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem filtered_list_card {xs : List ℕ} (hNodup : xs.Nodup)
    (P : ℕ → Prop) [DecidablePred P] :
    (xs.toFinset.filter P).card = (xs.filter (fun t => decide (P t))).length := by
  simpa only [List.toFinset_filter, decide_eq_true_eq] using
    List.toFinset_card_of_nodup (hNodup.filter (fun t => decide (P t)))

private theorem tail_prime_card {H : ℕ} (hH : 1382 ≤ H) :
    ((Finset.Ico H 20538).filter Nat.Prime).card = primeCount H 20538 := by
  unfold primeCount
  congr 1
  apply Finset.filter_congr
  intro t ht
  obtain ⟨hLo, hHi⟩ := Finset.mem_Ico.mp ht
  exact (fast_prime_check_iff (hH.trans hLo) hHi).symm

private theorem tail_prime_card_19445 :
    ((Finset.Ico (19445 : ℕ) 20538).filter Nat.Prime).card = 113 := by
  rw [tail_prime_card (by decide), prime_count_split (mid := 20400) (by decide) (by decide),
    count_20400, show primeCount 19445 20400 = 101 by decide +kernel]

private theorem tail_prime_card_16091 :
    ((Finset.Ico (16091 : ℕ) 20538).filter Nat.Prime).card = 445 := by
  rw [tail_prime_card (by decide), prime_count_split (mid := 16800) (by decide) (by decide),
    show primeCount 16091 16800 = 67 by decide +kernel]
  rw [prime_count_split (lo := 16800) (mid := 18000) (by decide) (by decide), count_16800]
  rw [prime_count_split (lo := 18000) (mid := 19200) (by decide) (by decide), count_18000]
  rw [prime_count_split (lo := 19200) (mid := 20400) (by decide) (by decide), count_19200,
    count_20400]

private theorem tail_witness_card (H : ℕ) :
    (nearUpperElevenExcluded.filter (fun t => H ≤ t)).card =
      (upperIndicesList.filter (fun t => decide (H ≤ t))).length :=
  filtered_list_card ((List.isChain_iff_pairwise.mp upper_indices_chain).imp Nat.ne_of_lt) _

private theorem tail_witness_card_19445 :
    (nearUpperElevenExcluded.filter (fun t => 19445 ≤ t)).card = 56 :=
  (tail_witness_card 19445).trans (by decide +kernel)

private theorem tail_witness_card_16091 :
    (nearUpperElevenExcluded.filter (fun t => 16091 ≤ t)).card = 208 :=
  (tail_witness_card 16091).trans (by decide +kernel)

private theorem old_window_card {H pCount wCount : ℕ} (hH : 1382 ≤ H)
    (hPrime : ((Finset.Ico H 20538).filter Nat.Prime).card = pCount)
    (hWitness : (nearUpperElevenExcluded.filter (fun t => H ≤ t)).card = wCount) :
    (nearSixteenElevenSurvivors.filter (fun t => t < H)).card = 1043 - (pCount - wCount) := by
  have hLow : ∀ t ∈ elevenSurvivors, t < 1382 := by decide +kernel
  have hTail : (nearSixteenElevenSurvivors.filter fun t => H ≤ t) =
      ((Finset.Ico H 20538).filter Nat.Prime) \
        (nearUpperElevenExcluded.filter (fun t => H ≤ t)) := by
    ext t
    simp only [nearSixteenElevenSurvivors, Finset.mem_filter, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_Ico]
    constructor
    · rintro ⟨ht | ⟨⟨⟨_, htHi⟩, htPrime⟩, htOld⟩, htLo⟩
      · exact ((hLow t ht).not_ge (hH.trans htLo)).elim
      · exact ⟨⟨⟨htLo, htHi⟩, htPrime⟩, fun he => htOld he.1⟩
    · rintro ⟨⟨⟨htLo, htHi⟩, htPrime⟩, htOut⟩
      exact ⟨Or.inr ⟨⟨⟨hH.trans htLo, htHi⟩, htPrime⟩, fun he => htOut ⟨he, htLo⟩⟩, htLo⟩
  have hSubset : (nearUpperElevenExcluded.filter (fun t => H ≤ t)) ⊆
      ((Finset.Ico H 20538).filter Nat.Prime) := by
    intro t ht
    obtain ⟨htOld, htLo⟩ := Finset.mem_filter.mp ht
    obtain ⟨htRange, htPrime⟩ := Finset.mem_filter.mp (upper_witness_indices_subset htOld)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨htLo, (Finset.mem_Ico.mp htRange).2⟩, htPrime⟩
  have hPartition : (nearSixteenElevenSurvivors.filter (fun t => t < H)).card +
      (nearSixteenElevenSurvivors.filter (fun t => H ≤ t)).card =
        nearSixteenElevenSurvivors.card := by
    simpa only [not_lt] using
      Finset.card_filter_add_card_filter_not (s := nearSixteenElevenSurvivors) (fun t => t < H)
  rw [hTail, Finset.card_sdiff_of_subset hSubset, hPrime, hWitness,
    near_sixteen_eleven_survivors_card] at hPartition
  omega

theorem old_eleven_window_card_19445 :
    (nearSixteenElevenSurvivors.filter (fun t => t < 19445)).card = 986 :=
  old_window_card (by decide) tail_prime_card_19445 tail_witness_card_19445

theorem old_eleven_window_card_16091 :
    (nearSixteenElevenSurvivors.filter (fun t => t < 16091)).card = 806 :=
  old_window_card (by decide) tail_prime_card_16091 tail_witness_card_16091

end OMA.Erdos1052Z11FiveLargeElevenWindowCounts
