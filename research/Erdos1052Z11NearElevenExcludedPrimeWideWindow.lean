import Erdos1052Z11NearElevenSmallDivisorData
import Erdos1052Z11NearElevenWidePrimeIndexCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenExcludedPrimeWideWindow

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck
  (nearElevenWidePrimeIndexPass near_eleven_wide_prime_index_pass_iff)

open private nearElevenSmallDivisorRowsLeftLeftLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftLeftRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftRightLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftRightRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightLeftLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightLeftRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightRightLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightRightRightRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightRightRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRight from Erdos1052Z11NearElevenSmallDivisorData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

private def allIndicesPrime {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (block : DivisorBlock lo hi count check) : Bool :=
  block.indices.all nearElevenWidePrimeIndexPass

private theorem allIndicesPrime_append {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (left : DivisorBlock lo mid m check) (right : DivisorBlock mid hi n check)
    (hL : lo ≤ mid) (hR : mid ≤ hi) :
    allIndicesPrime (left.append right hL hR) = (allIndicesPrime left && allIndicesPrime right) := by
  simp only [allIndicesPrime, DivisorBlock.indices, DivisorBlock.append, List.map_append, List.all_append]

private theorem prime00 : allIndicesPrime divisorRowsPart00 = true := by
  decide +kernel

private theorem prime01 : allIndicesPrime divisorRowsPart01 = true := by
  decide +kernel

private theorem prime02 : allIndicesPrime divisorRowsPart02 = true := by
  decide +kernel

private theorem prime03 : allIndicesPrime divisorRowsPart03 = true := by
  decide +kernel

private theorem prime04 : allIndicesPrime divisorRowsPart04 = true := by
  decide +kernel

private theorem prime05 : allIndicesPrime divisorRowsPart05 = true := by
  decide +kernel

private theorem prime06 : allIndicesPrime divisorRowsPart06 = true := by
  decide +kernel

private theorem prime07 : allIndicesPrime divisorRowsPart07 = true := by
  decide +kernel

private theorem prime08 : allIndicesPrime divisorRowsPart08 = true := by
  decide +kernel

private theorem prime09 : allIndicesPrime divisorRowsPart09 = true := by
  decide +kernel

private theorem prime10 : allIndicesPrime divisorRowsPart10 = true := by
  decide +kernel

private theorem prime11 : allIndicesPrime divisorRowsPart11 = true := by
  decide +kernel

private theorem prime12 : allIndicesPrime divisorRowsPart12 = true := by
  decide +kernel

private theorem prime13 : allIndicesPrime divisorRowsPart13 = true := by
  decide +kernel

private theorem prime14 : allIndicesPrime divisorRowsPart14 = true := by
  decide +kernel

private theorem prime15 : allIndicesPrime divisorRowsPart15 = true := by
  decide +kernel

private theorem prime16 : allIndicesPrime divisorRowsPart16 = true := by
  decide +kernel

private theorem primes_checked : allIndicesPrime nearElevenSmallDivisorRows = true := by
  simp only [nearElevenSmallDivisorRows,allIndicesPrime_append,Bool.true_and,
    nearElevenSmallDivisorRowsLeftLeftLeft, nearElevenSmallDivisorRowsLeftLeftRight, nearElevenSmallDivisorRowsLeftLeft,
    nearElevenSmallDivisorRowsLeftRightLeft, nearElevenSmallDivisorRowsLeftRightRight, nearElevenSmallDivisorRowsLeftRight,
    nearElevenSmallDivisorRowsLeft, nearElevenSmallDivisorRowsRightLeftLeft, nearElevenSmallDivisorRowsRightLeftRight,
    nearElevenSmallDivisorRowsRightLeft, nearElevenSmallDivisorRowsRightRightLeft, nearElevenSmallDivisorRowsRightRightRightRight,
    nearElevenSmallDivisorRowsRightRightRight, nearElevenSmallDivisorRowsRightRight, nearElevenSmallDivisorRowsRight,
    prime00, prime01, prime02,
    prime03, prime04, prime05,
    prime06, prime07, prime08,
    prime09, prime10, prime11,
    prime12, prime13, prime14,
    prime15, prime16]

private theorem interval_of_index {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (block : DivisorBlock lo hi count check) {s : ℕ} (hs : s ∈ block.indices) :
    lo ≤ s ∧ s < hi := by
  obtain ⟨row,hRow,rfl⟩ := List.mem_map.mp hs
  exact ⟨(block.checked row hRow).1,(block.checked row hRow).2.1⟩

/-- All checked eleven-divisor exclusions are primes in the wide window. -/
theorem eleven_excluded_index_in_wide_window {t : ℕ} (ht : t ∈ nearElevenSmallDivisorRows.indices) :
    191 ≤ t ∧ t ≤ 245817 ∧ t.Prime := by
  obtain ⟨hLo,hLt⟩ := interval_of_index nearElevenSmallDivisorRows ht
  have hHi : t ≤ 245817 := by omega
  have hCheck := List.all_eq_true.mp primes_checked t ht
  exact ⟨hLo,hHi,(near_eleven_wide_prime_index_pass_iff hHi).mp hCheck⟩

#print axioms eleven_excluded_index_in_wide_window

end OMA.Erdos1052Z11NearElevenExcludedPrimeWideWindow
