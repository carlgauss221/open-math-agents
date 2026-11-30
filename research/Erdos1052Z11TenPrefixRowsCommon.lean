import Erdos1052Z11TenPrefixHeads
import Erdos1052Z11TenPrefixTraversal

namespace OMA.Erdos1052Z11TenPrefixRows

open OMA.Erdos1052Z11TenPrefixHeads (tenPrefixHeads)
open OMA.Erdos1052Z11TenPrefixTraversal (headCheck)

/-- A numeric slice can use a total lookup because the symbolic proof supplies
a valid list index. -/
def headAt (b i : ℕ) : ℕ × ℕ × ℕ := (tenPrefixHeads b)[i]?.getD (0, 0, 0)

theorem head_at_index (b : ℕ) (i : Fin (tenPrefixHeads b).length) :
    headAt b i.val = (tenPrefixHeads b).get i := by
  simp only [headAt, List.getElem?_eq_getElem i.isLt, Option.getD_some, List.get_eq_getElem]

theorem check_in_slice {b lo len : ℕ}
    (hSlice : ∀ j : Fin len, headCheck b (headAt b (lo + j.val)) = true)
    (i : ℕ) (hLo : lo ≤ i) (hHi : i < lo + len) : headCheck b (headAt b i) = true := by
  let j : Fin len := ⟨i - lo, by omega⟩
  have hIdx : lo + j.val = i := by simp only [j]; omega
  simpa only [hIdx] using hSlice j

end OMA.Erdos1052Z11TenPrefixRows
