import Erdos1052Z11Weight4036And4037ChecksKernel
import Erdos1052Z11Weight4048And4049ChecksSoundness
import Erdos1052Z11TerminalTightOddDataAt2362
import Erdos1052Z11ExteriorCatalogAt4037Data

namespace OMA.Erdos1052Z11Weight4036And4037Checks

open OMA.Erdos1052Z11ThreeFreeMultipliers (farThreeFreeMultiplierList)
open OMA.Erdos1052Z11ExteriorCatalogAt4037Data (exteriorPrimeCatalog4037)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11TerminalTightOddDataAt2362 (tightOddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362 fermatRowGood2362)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)
open private no_terminal_of_complement_check from Erdos1052Z11Weight4048And4049ChecksSoundness
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 7000

theorem odd_part_limit_eq_at_4036_4037 {w : ℕ} (hw : 4036 ≤ w ∧ w ≤ 4037) :
    0 < elevenSeed2362 % 2 ^ w ∧ tightOddPartLimit2362 w = weight4036And4037Cap w := by
  rcases weight_4036_4037_cases hw with rfl | rfl <;> decide +kernel

theorem odd_part_limit_at_4036_4037 {w : ℕ} (hw : 4036 ≤ w ∧ w ≤ 4037) :
    0 < elevenSeed2362 % 2 ^ w ∧ tightOddPartLimit2362 w ≤ 10515774820564765099490072723 := by
  obtain ⟨hRem, hEq⟩ := odd_part_limit_eq_at_4036_4037 hw
  refine ⟨hRem, ?_⟩
  rw [hEq]
  rcases weight_4036_4037_cases hw with rfl | rfl <;> decide +kernel

theorem odd_part_limit_at_4036 :
    0 < elevenSeed2362 % 2 ^ 4036 ∧ tightOddPartLimit2362 4036 = 10515774820564765099490072723 :=
  odd_part_limit_eq_at_4036_4037 (w := 4036) (by decide)

theorem odd_part_limit_at_4037 :
    0 < elevenSeed2362 % 2 ^ 4037 ∧ tightOddPartLimit2362 4037 = 2406029856610282077760558322 :=
  odd_part_limit_eq_at_4036_4037 (w := 4037) (by decide)

private theorem weight_4036_4037_fits {w q : ℕ} (hw : 4036 ≤ w ∧ w ≤ 4037)
    (hQ : q ≤ tightOddPartLimit2362 w) (hMod : nonseedValue2362 w q % 3 = 1) :
    weight4036And4037Fits w q = true :=
  decide_eq_true ⟨(odd_part_limit_eq_at_4036_4037 hw).2 ▸ hQ, hMod⟩

theorem no_terminal_of_weight_4036_4037_core_checked {w j A r y : ℕ}
    (hChecked : weight4036And4037CoreCheck w = true)
    (hFermat : (weight4036And4037FermatRows w).all
      (fun row => decide (fermatRowGood2362 (w, row.1, row.2))) = true)
    (hw : 4036 ≤ w ∧ w ≤ 4037) (hj : j ≤ 26) (hA : A ∈ farThreeFreeMultiplierList)
    (hQ : 11 ^ j * A ≤ tightOddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * A)) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False := by
  subst r
  let q := 11 ^ j * A
  let r := nonseedValue2362 w q
  have hjMem : j ∈ List.range 27 := List.mem_range.mpr (Nat.lt_succ_of_le hj)
  unfold weight4036And4037CoreCheck at hChecked
  have hAtJ := List.all_eq_true.mp hChecked j hjMem
  have hAtA := List.all_eq_true.mp hAtJ A hA
  have hFit : weight4036And4037Fits w q = true := weight_4036_4037_fits hw hQ hrMod
  change (if weight4036And4037Fits w q then
    weight4048And4049ComplementCheck r || (weight4036And4037DivisorCheck w q ||
      ((weight4036And4037FermatRows w).map Prod.fst).contains q) else true) = true at hAtA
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

theorem no_terminal_of_weight_4036_4037_exterior_checked {w j d r y : ℕ}
    (hChecked : weight4036And4037ExteriorCheck w exteriorPrimeCatalog4037 = true)
    (hw : 4036 ≤ w ∧ w ≤ 4037) (hj : j ≤ 8) (hd : d ∈ exteriorPrimeCatalog4037)
    (hQ : 11 ^ j * d ≤ tightOddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * d)) (hrMod : r % 3 = 1)
    (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) : False := by
  let q := 11 ^ j * d
  have hjMem : j ∈ List.range 9 := List.mem_range.mpr (Nat.lt_succ_of_le hj)
  unfold weight4036And4037ExteriorCheck at hChecked
  have hAtD := List.all_eq_true.mp hChecked d hd
  have hAtJ := List.all_eq_true.mp hAtD j hjMem
  have hFit : weight4036And4037Fits w q = true := weight_4036_4037_fits hw hQ (hr ▸ hrMod)
  change (if weight4036And4037Fits w q then
    weight4048And4049ComplementCheck (nonseedValue2362 w q) else true) = true at hAtJ
  rw [if_pos hFit, ← hr] at hAtJ
  exact no_terminal_of_complement_check hAtJ hy hDvd hSeed

#print axioms odd_part_limit_eq_at_4036_4037
#print axioms odd_part_limit_at_4036_4037
#print axioms no_terminal_of_weight_4036_4037_core_checked
#print axioms no_terminal_of_weight_4036_4037_exterior_checked

end OMA.Erdos1052Z11Weight4036And4037Checks
