import Erdos1052Z11FiveLargeBinaryHalfIndexSieve
import Erdos1052Z11FiveLargeElevenHalfIndexSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RefinedHalfIndexCatalogs

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
  (binarySurvivors9751 nearBinarySurvivors8063)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve
  (elevenSurvivors19445 nearElevenSurvivors16091)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
  (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses (fiveLargeElevenExcludedByDivisor)
open private primeCount prime_count_split from Erdos1052Z11NearUpperPrimeCount
open private tail_prime_card tail_prime_card_16091 tail_witness_card old_window_card
  from Erdos1052Z11FiveLargeElevenWindowCounts
open private excluded_filtered_card from Erdos1052Z11FiveLargeElevenExclusionData
open private survivor_card from Erdos1052Z11FiveLargeElevenHalfIndexSieve

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def farBinaryHalfIndices7571 : Finset ℕ := binarySurvivors9751.filter (fun s => s < 7571)

def farElevenHalfIndices15112 : Finset ℕ := elevenSurvivors19445.filter (fun t => t < 15112)

def nearBinaryHalfIndices7851 : Finset ℕ := nearBinarySurvivors8063.filter (fun s => s < 7851)

def nearElevenHalfIndices15669 : Finset ℕ := nearElevenSurvivors16091.filter (fun t => t < 15669)

private theorem filtered_difference_eq (base excluded : Finset ℕ) {H L : ℕ} (hLH : L ≤ H) :
    (((base.filter (fun t => t < H)) \ excluded).filter (fun t => t < L)) =
      (base.filter (fun t => t < L)) \ excluded := by
  apply Finset.Subset.antisymm
  · intro t ht
    obtain ⟨hOld, htL⟩ := Finset.mem_filter.mp ht
    obtain ⟨htH, htOut⟩ := Finset.mem_sdiff.mp hOld
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htH).1, htL⟩, htOut⟩
  · intro t ht
    obtain ⟨htBelow, htOut⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨htBase, htL⟩ := Finset.mem_filter.mp htBelow
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨htBase, htL.trans_le hLH⟩, htOut⟩, htL⟩

private theorem tail_prime_card_of_short_interval {H k : ℕ} (hH : 1382 ≤ H)
    (hHi : H ≤ 16091) (hShort : primeCount H 16091 = k) :
    ((Finset.Ico H 20538).filter Nat.Prime).card = k + 445 := by
  have hLast : primeCount 16091 20538 = 445 :=
    (tail_prime_card (H := 16091) (by decide)).symm.trans tail_prime_card_16091
  calc
    _ = primeCount H 20538 := tail_prime_card hH
    _ = primeCount H 16091 + primeCount 16091 20538 :=
      prime_count_split (lo := H) (mid := 16091) (hi := 20538) hHi (by decide)
    _ = _ := congrArg₂ Nat.add hShort hLast

private theorem old_window_card_15112 :
    (nearSixteenElevenSurvivors.filter (fun t => t < 15112)).card = 753 := by
  have hPrime : ((Finset.Ico (15112 : ℕ) 20538).filter Nat.Prime).card = 552 :=
    tail_prime_card_of_short_interval (by decide) (by decide)
      (show primeCount 15112 16091 = 107 by decide +kernel)
  have hWitness : (nearUpperElevenExcluded.filter (fun t => 15112 ≤ t)).card = 262 :=
    (tail_witness_card 15112).trans (by decide +kernel)
  exact old_window_card (by decide) hPrime hWitness

private theorem old_window_card_15669 :
    (nearSixteenElevenSurvivors.filter (fun t => t < 15669)).card = 783 := by
  have hPrime : ((Finset.Ico (15669 : ℕ) 20538).filter Nat.Prime).card = 489 :=
    tail_prime_card_of_short_interval (by decide) (by decide)
      (show primeCount 15669 16091 = 44 by decide +kernel)
  have hWitness : (nearUpperElevenExcluded.filter (fun t => 15669 ≤ t)).card = 229 :=
    (tail_witness_card 15669).trans (by decide +kernel)
  exact old_window_card (by decide) hPrime hWitness

private theorem filtered_eleven_card {H L k l : ℕ} (hLH : L ≤ H)
    (hOld : (nearSixteenElevenSurvivors.filter (fun t => t < L)).card = k)
    (hNew : ((insert 521 fiveLargeElevenExcludedByDivisor).filter (fun t => t < L)).card = l) :
    ((((nearSixteenElevenSurvivors.filter (fun t => t < H)) \
      insert 521 fiveLargeElevenExcludedByDivisor).filter (fun t => t < L))).card = k - l := by
  have hEq := filtered_difference_eq nearSixteenElevenSurvivors
    (insert 521 fiveLargeElevenExcludedByDivisor) hLH
  exact (congrArg Finset.card hEq).trans (survivor_card hOld hNew)

/-- The tighter valuation cutoffs give the four finite catalog sizes. -/
theorem refined_half_index_catalog_counts :
    farBinaryHalfIndices7571.card = 82 ∧ farElevenHalfIndices15112.card = 611 ∧
      nearBinaryHalfIndices7851.card = 87 ∧ nearElevenHalfIndices15669.card = 637 := by
  have hExcludeFar :
      ((insert 521 fiveLargeElevenExcludedByDivisor).filter (fun t => t < 15112)).card = 142 :=
    (excluded_filtered_card 15112).trans (by decide +kernel)
  have hExcludeNear :
      ((insert 521 fiveLargeElevenExcludedByDivisor).filter (fun t => t < 15669)).card = 146 :=
    (excluded_filtered_card 15669).trans (by decide +kernel)
  exact ⟨by decide +kernel, filtered_eleven_card (H := 19445) (by decide)
    old_window_card_15112 hExcludeFar, by decide +kernel,
    filtered_eleven_card (H := 16091) (by decide) old_window_card_15669 hExcludeNear⟩

#print axioms refined_half_index_catalog_counts

end OMA.Erdos1052Z11RefinedHalfIndexCatalogs
