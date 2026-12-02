import Erdos1052Z11ProductTerminalChecks

/-! Packed pages of consecutive weights for the exact terminal product checker. -/

namespace OMA.Erdos1052Z11PackedProductTerminalPages

open OMA.Erdos1052Z11ProductTerminalChecks
  (ProductTerminalBand ProductTerminalWeightRow checkProductTerminalRow)

/-- Each row occupies `3 + bandSlots` base-65536 words of `payload`, least significant first.
The words are the two weight caps, the band count, the band endpoints, and any padding. -/
structure PackedProductTerminalPage where
  firstWeight : ℕ
  rowCount : ℕ
  bandSlots : ℕ
  payload : ℕ

private def wordBase : ℕ := 65536

private def decodeBands : ℕ → ℕ → ℕ → List ProductTerminalBand
  | 0, _, _ => []
  | count + 1, first, data =>
    let last := data % wordBase
    ⟨first, last⟩ :: decodeBands count (last + 1) (data / wordBase)

/-- Decode the row at zero-based index `i`. The bands start at zero and are contiguous. -/
def packedProductRowAt (page : PackedProductTerminalPage) (i : ℕ) : ProductTerminalWeightRow :=
  let rowData := page.payload / wordBase ^ ((3 + page.bandSlots) * i)
  let terminalData := rowData / wordBase
  let countData := terminalData / wordBase
  ⟨page.firstWeight + i, rowData % wordBase, terminalData % wordBase,
    decodeBands (min (countData % wordBase) page.bandSlots) 0 (countData / wordBase)⟩

@[simp] theorem packed_product_row_at_weight (page : PackedProductTerminalPage) (i : ℕ) :
    (packedProductRowAt page i).weight = page.firstWeight + i := rfl

def checkPackedProductPage (e k j : ℕ) (page : PackedProductTerminalPage) : Bool :=
  (List.range page.rowCount).all fun i => checkProductTerminalRow e k j (packedProductRowAt page i)

theorem packed_product_row_at_checked {e k j i : ℕ} {page : PackedProductTerminalPage}
    (hPage : checkPackedProductPage e k j page = true) (hi : i < page.rowCount) :
    checkProductTerminalRow e k j (packedProductRowAt page i) = true :=
  List.all_eq_true.mp hPage i (List.mem_range.mpr hi)

theorem packed_product_page_covers_weight {e k j w : ℕ} {page : PackedProductTerminalPage}
    (hPage : checkPackedProductPage e k j page = true) (hLo : page.firstWeight ≤ w)
    (hHi : w < page.firstWeight + page.rowCount) :
    ∃ row : ProductTerminalWeightRow, row.weight = w ∧ checkProductTerminalRow e k j row = true := by
  have hi : w - page.firstWeight < page.rowCount := by omega
  refine ⟨packedProductRowAt page (w - page.firstWeight), ?_, packed_product_row_at_checked hPage hi⟩
  rw [packed_product_row_at_weight, Nat.add_sub_of_le hLo]

end OMA.Erdos1052Z11PackedProductTerminalPages
