import Erdos1052Z11Weight4042Through4044ChecksKernel
import Erdos1052Z11Weight4048And4049ChecksSoundness
import Erdos1052Z11ExteriorCatalogAt4043Data

namespace OMA.Erdos1052Z11Weight4042Through4044Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11ExteriorCatalogAt4043Data (exteriorPrimeCatalog4043)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362 fermatRowGood2362)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)
open private no_terminal_of_complement_check from Erdos1052Z11Weight4048And4049ChecksSoundness
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 7000

theorem odd_part_limit_eq_at_4042_4044 {w : ℕ} (hw : 4042 ≤ w ∧ w ≤ 4044) :
    0 < elevenSeed2362 % 2 ^ w ∧ oddPartLimit2362 w = weight4042Through4044Cap w := by
  rcases weight_4042_through_4044_cases hw with rfl | rfl | rfl <;> decide +kernel

theorem odd_part_limit_at_4042_4044 {w : ℕ} (hw : 4042 ≤ w ∧ w ≤ 4044) :
    0 < elevenSeed2362 % 2 ^ w ∧ oddPartLimit2362 w ≤ 3068098564953091840551460 := by
  obtain ⟨hRem, hEq⟩ := odd_part_limit_eq_at_4042_4044 hw
  refine ⟨hRem, ?_⟩
  rw [hEq]
  rcases weight_4042_through_4044_cases hw with rfl | rfl | rfl <;> decide +kernel

theorem odd_part_limit_at_4042 :
    0 < elevenSeed2362 % 2 ^ 4042 ∧ oddPartLimit2362 4042 = 3068098564953091840551460 :=
  odd_part_limit_eq_at_4042_4044 (w := 4042) (by decide)

theorem odd_part_limit_at_4043 :
    0 < elevenSeed2362 % 2 ^ 4043 ∧ oddPartLimit2362 4043 = 1534049282476545920275730 :=
  odd_part_limit_eq_at_4042_4044 (w := 4043) (by decide)

theorem odd_part_limit_at_4044 :
    0 < elevenSeed2362 % 2 ^ 4044 ∧ oddPartLimit2362 4044 = 767024641238272960137865 :=
  odd_part_limit_eq_at_4042_4044 (w := 4044) (by decide)

private theorem weight_4042_4044_fits {w q : ℕ} (hw : 4042 ≤ w ∧ w ≤ 4044)
    (hQ : q ≤ oddPartLimit2362 w) (hMod : nonseedValue2362 w q % 3 = 1) :
    weight4042Through4044Fits w q = true :=
  decide_eq_true ⟨(odd_part_limit_eq_at_4042_4044 hw).2 ▸ hQ, hMod⟩

theorem no_terminal_of_weight_4042_4044_core_checked {w j A r y : ℕ}
    (hChecked : weight4042Through4044CoreCheck w = true)
    (hFermat : (weight4042Through4044FermatRows w).all
      (fun row => decide (fermatRowGood2362 (w, row.1, row.2))) = true)
    (hw : 4042 ≤ w ∧ w ≤ 4044) (hj : j ≤ 23) (hA : A ∈ farTwoFreeMultiplierList)
    (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * A)) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False := by
  subst r
  let q := 11 ^ j * A
  let r := nonseedValue2362 w q
  have hjMem : j ∈ List.range 24 := List.mem_range.mpr (Nat.lt_succ_of_le hj)
  unfold weight4042Through4044CoreCheck at hChecked
  have hAtJ := List.all_eq_true.mp hChecked j hjMem
  have hAtA := List.all_eq_true.mp hAtJ A hA
  have hFit : weight4042Through4044Fits w q = true := weight_4042_4044_fits hw hQ hrMod
  change (if weight4042Through4044Fits w q then
    weight4048And4049ComplementCheck r || (weight4042Through4044DivisorCheck w q ||
      ((weight4042Through4044FermatRows w).map Prod.fst).contains q) else true) = true at hAtA
  rw [if_pos hFit] at hAtA
  rcases Bool.or_eq_true_iff.mp hAtA with hComp | hComposite
  · exact no_terminal_of_complement_check hComp hy hDvd hSeed
  rcases Bool.or_eq_true_iff.mp hComposite with hSmall | hBig
  · obtain ⟨⟨s, d⟩, _, hs⟩ := List.any_eq_true.mp hSmall
    obtain ⟨_, hOne, hLess, hDiv⟩ := of_decide_eq_true hs
    exact (hrPrime.eq_one_or_self_of_dvd d hDiv).elim (fun hEq => hOne.ne hEq.symm) hLess.ne
  · obtain ⟨⟨s, a⟩, hMem, hs⟩ := List.mem_map.mp (List.contains_iff_mem.mp hBig)
    change s = q at hs
    subst s
    obtain ⟨hPos, hLess, hBad⟩ : fermatRowGood2362 (w, q, a) :=
      of_decide_eq_true (List.all_eq_true.mp hFermat (q, a) hMem)
    exact not_prime_of_fermat_check hPos hLess hBad hrPrime

theorem no_terminal_of_weight_4042_4044_exterior_checked {w j d r y : ℕ}
    (hChecked : weight4042Through4044ExteriorCheck w exteriorPrimeCatalog4043 = true)
    (hw : 4042 ≤ w ∧ w ≤ 4044) (hj : j ≤ 4) (hd : d ∈ exteriorPrimeCatalog4043)
    (hQ : 11 ^ j * d ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * d)) (hrMod : r % 3 = 1)
    (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) : False := by
  let q := 11 ^ j * d
  have hjMem : j ∈ List.range 5 := List.mem_range.mpr (Nat.lt_succ_of_le hj)
  unfold weight4042Through4044ExteriorCheck at hChecked
  have hAtD := List.all_eq_true.mp hChecked d hd
  have hAtJ := List.all_eq_true.mp hAtD j hjMem
  have hFit : weight4042Through4044Fits w q = true := weight_4042_4044_fits hw hQ (hr ▸ hrMod)
  change (if weight4042Through4044Fits w q then
    weight4048And4049ComplementCheck (nonseedValue2362 w q) else true) = true at hAtJ
  rw [if_pos hFit, ← hr] at hAtJ
  exact no_terminal_of_complement_check hAtJ hy hDvd hSeed

#print axioms odd_part_limit_eq_at_4042_4044
#print axioms odd_part_limit_at_4042_4044
#print axioms no_terminal_of_weight_4042_4044_core_checked
#print axioms no_terminal_of_weight_4042_4044_exterior_checked

end OMA.Erdos1052Z11Weight4042Through4044Checks
