import Erdos1052Z11NineBinaryChainGaps

namespace OMA.Erdos1052Z11NineBinary7522IdleGap

open private gapPage gap_of_pages from Erdos1052Z11NineBinaryChainGaps

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 380000

private def idleGapPage (page : ℕ) : Bool := gapPage (2 ^ 2576) (2 ^ 2440) page

private theorem page00 : idleGapPage 0 = true := by decide +kernel
private theorem page01 : idleGapPage 1 = true := by decide +kernel
private theorem page02 : idleGapPage 2 = true := by decide +kernel
private theorem page03 : idleGapPage 3 = true := by decide +kernel
private theorem page04 : idleGapPage 4 = true := by decide +kernel
private theorem page05 : idleGapPage 5 = true := by decide +kernel
private theorem page06 : idleGapPage 6 = true := by decide +kernel
private theorem page07 : idleGapPage 7 = true := by decide +kernel
private theorem page08 : idleGapPage 8 = true := by decide +kernel
private theorem page09 : idleGapPage 9 = true := by decide +kernel
private theorem page10 : idleGapPage 10 = true := by decide +kernel
private theorem page11 : idleGapPage 11 = true := by decide +kernel
private theorem page12 : idleGapPage 12 = true := by decide +kernel

private theorem idle_gap_page_checked (page : ℕ) (hp : page < 13) :
    idleGapPage page = true := by
  have hCases : page = 0 ∨ page = 1 ∨ page = 2 ∨ page = 3 ∨
      page = 4 ∨ page = 5 ∨ page = 6 ∨ page = 7 ∨
      page = 8 ∨ page = 9 ∨ page = 10 ∨ page = 11 ∨ page = 12 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact page00
  · exact page01
  · exact page02
  · exact page03
  · exact page04
  · exact page05
  · exact page06
  · exact page07
  · exact page08
  · exact page09
  · exact page10
  · exact page11
  · exact page12

/-- The residue modulo `2^2576` leaves a margin of `2^2440`. -/
theorem nine_binary_7522_idle_gap_2576 {e : ℕ} (heHi : e ≤ 379078) (he4 : e % 4 = 2) :
    (11 : ℕ) ^ e % 2 ^ 2576 + 2 ^ 2440 < 2 ^ 2576 :=
  gap_of_pages idle_gap_page_checked heHi he4

#print axioms nine_binary_7522_idle_gap_2576

end OMA.Erdos1052Z11NineBinary7522IdleGap
