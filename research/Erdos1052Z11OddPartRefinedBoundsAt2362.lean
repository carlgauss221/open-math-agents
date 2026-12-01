import Erdos1052Z11OddPartBoundsAt2362

namespace OMA.Erdos1052Z11OddPartRefinedBoundsAt2362

open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)

set_option exponentiation.threshold 5000
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def oddPartWindowCheck (w : ℕ) : Bool :=
  let q := oddPartLimit2362 w
  decide (0 < elevenSeed2362 % 2 ^ w ∧
    q ≤ 135930892282133326333628437586087754167809341956216304377948698975291408251799 ∧
    (3986 ≤ w → q ≤ 28465898649203814103304511737496143721059356686342024793698) ∧
    (4009 ≤ w → q ≤ 231064464749897217998878478233743292744548050) ∧
    (4018 ≤ w → q ≤ 2506999201691867133929583811123664361881))

/-- Exact upper bounds on the odd part over the full valuation window and three shorter windows. -/
theorem odd_part_limit_tight_caps_at_2362 {w : ℕ} (hLo : 3955 ≤ w) (hHi : w ≤ 4086) :
    0 < elevenSeed2362 % 2 ^ w ∧
    oddPartLimit2362 w ≤
      135930892282133326333628437586087754167809341956216304377948698975291408251799 ∧
    (3986 ≤ w → oddPartLimit2362 w ≤ 28465898649203814103304511737496143721059356686342024793698) ∧
    (4009 ≤ w → oddPartLimit2362 w ≤ 231064464749897217998878478233743292744548050) ∧
    (4018 ≤ w → oddPartLimit2362 w ≤ 2506999201691867133929583811123664361881) := by
  have hChecked : ((List.range' 3955 132).all oddPartWindowCheck) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 3955 132 := List.mem_range'_1.mpr ⟨hLo, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

theorem odd_part_refined_bounds_at_2362 {w : ℕ} (hLo : 3955 ≤ w) (hHi : w ≤ 4086) :
    0 < elevenSeed2362 % 2 ^ w ∧
    oddPartLimit2362 w < 2 * 10 ^ 77 ∧
    oddPartLimit2362 w < (58900000000000000000 : ℕ) ^ 4 ∧
    oddPartLimit2362 w < ((10 : ℕ) ^ 45) ^ 2 := by
  obtain ⟨hRem, hCap, _⟩ := odd_part_limit_tight_caps_at_2362 hLo hHi
  have hBroad : oddPartLimit2362 w < 2 * 10 ^ 77 := hCap.trans_lt (by decide +kernel)
  exact ⟨hRem, hBroad, hBroad.trans (by decide +kernel), hBroad.trans (by decide +kernel)⟩

theorem odd_part_lt_twice_pow77_at_2362 {w : ℕ} (hLo : 3955 ≤ w) (hHi : w ≤ 4086) :
    oddPartLimit2362 w < 2 * 10 ^ 77 :=
  (odd_part_refined_bounds_at_2362 hLo hHi).2.1

theorem odd_part_lt_floor_fourth_at_2362 {w : ℕ} (hLo : 3955 ≤ w) (hHi : w ≤ 4086) :
    oddPartLimit2362 w < (58900000000000000000 : ℕ) ^ 4 :=
  (odd_part_refined_bounds_at_2362 hLo hHi).2.2.1

theorem odd_part_lt_small_cap_square_at_2362 {w : ℕ} (hLo : 3955 ≤ w) (hHi : w ≤ 4086) :
    oddPartLimit2362 w < ((10 : ℕ) ^ 45) ^ 2 :=
  (odd_part_refined_bounds_at_2362 hLo hHi).2.2.2

theorem odd_part_lt_floor_cube_at_2362 {w : ℕ} (hLo : 3986 ≤ w) (hHi : w ≤ 4086) :
    oddPartLimit2362 w < (58900000000000000000 : ℕ) ^ 3 := by
  have hCap := (odd_part_limit_tight_caps_at_2362 (by omega) hHi).2.2.1 hLo
  exact hCap.trans_lt (by decide +kernel)

theorem odd_part_lt_small_cap_at_2362 {w : ℕ} (hLo : 4009 ≤ w) (hHi : w ≤ 4086) :
    oddPartLimit2362 w < 10 ^ 45 := by
  have hCap := (odd_part_limit_tight_caps_at_2362 (by omega) hHi).2.2.2.1 hLo
  exact hCap.trans_lt (by decide +kernel)

theorem odd_part_lt_floor_square_at_2362 {w : ℕ} (hLo : 4018 ≤ w) (hHi : w ≤ 4086) :
    oddPartLimit2362 w < (58900000000000000000 : ℕ) ^ 2 := by
  have hCap := (odd_part_limit_tight_caps_at_2362 (by omega) hHi).2.2.2.2 hLo
  exact hCap.trans_lt (by decide +kernel)

#print axioms odd_part_limit_tight_caps_at_2362
#print axioms odd_part_refined_bounds_at_2362
#print axioms odd_part_lt_twice_pow77_at_2362
#print axioms odd_part_lt_floor_fourth_at_2362
#print axioms odd_part_lt_small_cap_square_at_2362
#print axioms odd_part_lt_floor_cube_at_2362
#print axioms odd_part_lt_small_cap_at_2362
#print axioms odd_part_lt_floor_square_at_2362

end OMA.Erdos1052Z11OddPartRefinedBoundsAt2362
