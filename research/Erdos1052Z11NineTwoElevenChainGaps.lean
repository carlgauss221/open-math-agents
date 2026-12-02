import Erdos1052Z11NineBinaryChainGaps

namespace OMA.Erdos1052Z11NineTwoElevenChainGaps

open private gapPage gap_of_pages from Erdos1052Z11NineBinaryChainGaps

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 380000

private def elevenChainPage (page : ℕ) : Bool :=
  gapPage (2 ^ 512) (11 ^ 138) page &&
    (gapPage (2 ^ 2743) (2 ^ 511 * 11 ^ 275) page &&
      gapPage (2 ^ 2483) (11 ^ 704) page)

private theorem page00 : elevenChainPage 0 = true := by decide +kernel
private theorem page01 : elevenChainPage 1 = true := by decide +kernel
private theorem page02 : elevenChainPage 2 = true := by decide +kernel
private theorem page03 : elevenChainPage 3 = true := by decide +kernel
private theorem page04 : elevenChainPage 4 = true := by decide +kernel
private theorem page05 : elevenChainPage 5 = true := by decide +kernel
private theorem page06 : elevenChainPage 6 = true := by decide +kernel
private theorem page07 : elevenChainPage 7 = true := by decide +kernel
private theorem page08 : elevenChainPage 8 = true := by decide +kernel
private theorem page09 : elevenChainPage 9 = true := by decide +kernel
private theorem page10 : elevenChainPage 10 = true := by decide +kernel
private theorem page11 : elevenChainPage 11 = true := by decide +kernel
private theorem page12 : elevenChainPage 12 = true := by decide +kernel

private theorem eleven_chain_page_checked {page : ℕ} (hp : page < 13) :
    elevenChainPage page = true := by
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

private theorem gaps_checked {page : ℕ} (hp : page < 13) :
    gapPage (2 ^ 512) (11 ^ 138) page = true ∧
      gapPage (2 ^ 2743) (2 ^ 511 * 11 ^ 275) page = true ∧
      gapPage (2 ^ 2483) (11 ^ 704) page = true := by
  simpa only [elevenChainPage, Bool.and_eq_true_iff] using eleven_chain_page_checked hp

/-- The residue modulo `2^512` leaves a margin of `11^138`. -/
theorem nine_two_eleven_chain_gap_512 {e : ℕ} (heHi : e ≤ 379078) (he4 : e % 4 = 2) :
    (11 : ℕ) ^ e % 2 ^ 512 + 11 ^ 138 < 2 ^ 512 :=
  gap_of_pages (fun _ hp => (gaps_checked hp).1) heHi he4

/-- The residue modulo `2^2743` leaves a margin of `2^511 * 11^275`. -/
theorem nine_two_eleven_chain_gap_2743 {e : ℕ} (heHi : e ≤ 379078) (he4 : e % 4 = 2) :
    (11 : ℕ) ^ e % 2 ^ 2743 + 2 ^ 511 * 11 ^ 275 < 2 ^ 2743 :=
  gap_of_pages (fun _ hp => (gaps_checked hp).2.1) heHi he4

/-- The residue modulo `2^2483` leaves a margin of `11^704`. -/
theorem nine_two_eleven_chain_gap_2483 {e : ℕ} (heHi : e ≤ 379078) (he4 : e % 4 = 2) :
    (11 : ℕ) ^ e % 2 ^ 2483 + 11 ^ 704 < 2 ^ 2483 :=
  gap_of_pages (fun _ hp => (gaps_checked hp).2.2) heHi he4

#print axioms nine_two_eleven_chain_gap_512
#print axioms nine_two_eleven_chain_gap_2743
#print axioms nine_two_eleven_chain_gap_2483

end OMA.Erdos1052Z11NineTwoElevenChainGaps
