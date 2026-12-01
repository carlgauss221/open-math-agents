import Erdos1052Z11NearFourPairLinkKernel
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000

theorem near_link_check_of_contains {tree : NearLinkParts} {test : ℕ → Bool} {d : ℕ}
    (hCheck : tree.check test = true) (hd : tree.contains d = true) : test d = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck d (List.contains_iff_mem.mp hd)
  | branch cut left right ihLeft ihRight =>
      obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
      by_cases hlt : d < cut
      · exact ihLeft hLeft (by simpa only [NearLinkParts.contains, if_pos hlt] using hd)
      · exact ihRight hRight (by simpa only [NearLinkParts.contains, if_neg hlt] using hd)

theorem near_link_check_of_odd_part {rows : List NearLinkRow} {d a r : ℕ}
    (hCheck : nearLinkCheckOddPart rows d = true) (hdPos : 0 < d)
    (ha : 50 ≤ a) (hr : r + 1 = 2 ^ a * d) (hrLo : nearLinkFloor ≤ r)
    (hrHi : r + 1 ≤ nearLinkLowCap) : rows.all (fun row => row.checkPredecessor r) = true := by
  have hPow : (2 : ℕ) ^ a ≤ nearLinkLowCap / d := (Nat.le_div_iff_mul_le hdPos).mpr (hr ▸ hrHi)
  have hPos : 0 < nearLinkLowCap / d := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hPow
  have hLog := (Nat.le_log2 hPos.ne').mpr hPow
  have haMem : a ∈ List.range' 50 ((nearLinkLowCap / d).log2 + 1 - 50) :=
    List.mem_range'.mpr ⟨a - 50, by omega, by omega⟩
  have hRow := List.all_eq_true.mp hCheck a haMem
  have hrEq : (2 : ℕ) ^ a * d - 1 = r := by omega
  simpa only [hrEq, if_pos hrLo] using hRow

private theorem product_mod_one_of_order {r c t x : ℕ}
    (hxSize : 1 ≤ x) (hx : x + 1 = 2 * r * c) (hOrder : 4 * t ∣ x - 1) :
    r * c ≡ 1 [MOD t] := by
  obtain ⟨k, hk⟩ := hOrder
  rw [show 4 * t * k = 2 * (t * (2 * k)) by ring] at hk
  rw [Nat.mul_assoc] at hx
  have hEq : r * c = 1 + t * (2 * k) := by omega
  show (r * c) % t = 1 % t
  rw [hEq, Nat.add_mul_mod_self_left]

theorem near_link_check_row_not_dvd {row : NearLinkRow} {r c x : ℕ}
    (hCheck : row.checkPredecessor r = true) (hCover : row.coversMultiplier c = true)
    (hIndex : 1 < row.index) (hxSize : 1 ≤ x) (hxHi : x < nearLinkCap)
    (hx : x + 1 = 2 * r * c) (hOrder : 4 * row.index ∣ x - 1) :
    ¬ x ∣ 1 + row.base ^ (2 * row.index) := by
  have hResidue := product_mod_one_of_order hxSize hx hOrder
  have hC0 : c % row.index ≠ 0 := by
    intro hZero
    have hrEq : (r * c) % row.index = 1 % row.index := hResidue
    rw [Nat.mul_mod, hZero, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hIndex] at hrEq
    exact Nat.zero_ne_one hrEq
  unfold NearLinkRow.coversMultiplier at hCover
  rw [if_neg hC0] at hCover
  obtain ⟨hInverse, hBucket⟩ := Bool.and_eq_true_iff.mp hCover
  obtain ⟨hiLt, hi⟩ := of_decide_eq_true hInverse
  have hiEq : c * row.inverse c ≡ 1 [MOD row.index] := hi
  have hrInverse : r ≡ row.inverse c [MOD row.index] := calc
    r = r * 1 := (Nat.mul_one r).symm
    _ ≡ r * (c * row.inverse c) [MOD row.index] := hiEq.symm.mul_left r
    _ = (r * c) * row.inverse c := (Nat.mul_assoc _ _ _).symm
    _ ≡ 1 * row.inverse c [MOD row.index] := hResidue.mul_right _
    _ = row.inverse c := Nat.one_mul _
  have hrMod : r % row.index = row.inverse c := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hiLt] using hrInverse
  have hMem : c ∈ row.bucket (r % row.index) := hrMod.symm ▸ List.contains_iff_mem.mp hBucket
  have hResult := List.all_eq_true.mp hCheck c hMem
  have hxEq : 2 * r * c - 1 = x := by omega
  have hRem : (1 + row.base ^ (2 * row.index)) % x ≠ 0 := by
    exact of_decide_eq_true (by simpa only [hxEq, if_pos hxHi] using hResult)
  exact fun hd => hRem (Nat.dvd_iff_mod_eq_zero.mp hd)

end OMA.Erdos1052Z11NearFourPairLinkChecks
