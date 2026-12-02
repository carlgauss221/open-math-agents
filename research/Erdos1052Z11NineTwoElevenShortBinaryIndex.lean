import Erdos1052Z11NineTwoElevenCleanTripleBudget
import Erdos1052Z11NineTwoElevenShortSophieRows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenShortBinaryIndex

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange mem_near_binary_prime_index_range)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (extendedBinaryCandidates)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11NineTwoElevenShortSophieRows
  (shortSophieIndices nine_two_eleven_short_sophie_cases)
open private binaryPrimeWindow window_eq_range from Erdos1052Z11NearNineBinaryRemainingWindow
open private oldWindow extendedWindow old_window_eq extended_window_eq
  from Erdos1052Z11NineTwoElevenShortSophieRows

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def middleCheck (u : ℕ) : Bool :=
  decide ((u % 8 = 1 ∨ u % 8 = 3) → u ∉ oldWindow → u ∉ extendedWindow →
    u ∈ nineTwoElevenShortIndices)

private theorem middle_checked :
    (nearBinaryPrimeIndexRange 4157 979).all middleCheck = true := by
  decide +kernel

private theorem outside_middle_checked :
    ∀ u ∈ shortSophieIndices, u ∈ nineTwoElevenShortIndices := by
  decide +kernel

/-- The binary half-index lies in the short catalogue used for the
cofactor bound. -/
theorem nine_two_eleven_short_index_mem {u : ℕ} (hMem : u ∈ extendedBinaryCandidates)
    (huLo : 2657 ≤ u) (huHi : u ≤ 5659) (huMod : u % 8 = 1 ∨ u % 8 = 3) :
    u ∈ nineTwoElevenShortIndices := by
  rcases nine_two_eleven_short_sophie_cases hMem huLo huHi huMod with ⟨hLo, hHi⟩ | hOutside
  · obtain ⟨hNear, hNoExtended⟩ := Finset.mem_sdiff.mp hMem
    obtain ⟨hPrimeWindow, hNoOld⟩ := Finset.mem_sdiff.mp hNear
    have hWide : u ≤ 106835 := by omega
    have hAll : u ∈ binaryPrimeWindow := List.mem_toFinset.mp hPrimeWindow
    rw [window_eq_range] at hAll
    have huPrime := ((mem_near_binary_prime_index_range hWide).mp hAll).2.2
    have hRange : u ∈ nearBinaryPrimeIndexRange 4157 979 :=
      (mem_near_binary_prime_index_range hWide).mpr ⟨hLo, by omega, huPrime⟩
    have hOld : u ∉ oldWindow := by
      rw [← old_window_eq, List.mem_filter]
      exact fun h => hNoOld (List.mem_toFinset.mpr h.1)
    have hExtended : u ∉ extendedWindow := by
      rw [← extended_window_eq, List.mem_filter]
      exact fun h => hNoExtended (List.mem_toFinset.mpr h.1)
    have hCheck := List.all_eq_true.mp middle_checked u hRange
    unfold middleCheck at hCheck
    exact of_decide_eq_true hCheck huMod hOld hExtended
  · exact outside_middle_checked u hOutside

#print axioms nine_two_eleven_short_index_mem

end OMA.Erdos1052Z11NineTwoElevenShortBinaryIndex
