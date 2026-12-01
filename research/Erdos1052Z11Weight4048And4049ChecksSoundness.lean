import Erdos1052Z11Weight4048And4049ChecksKernel

namespace OMA.Erdos1052Z11Weight4048And4049Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11ElevenTerminalOddPart (complement_eq_of_large_supplier)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362 fermatRowGood2362)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 7000

theorem odd_part_limit_at_4048_4049 {w : ℕ} (hw : w = 4048 ∨ w = 4049) :
    0 < elevenSeed2362 % 2 ^ w ∧ oddPartLimit2362 w = weight4048And4049Cap w := by
  rcases hw with rfl | rfl <;> decide +kernel

theorem odd_part_limit_at_4048 :
    0 < elevenSeed2362 % 2 ^ 4048 ∧ oddPartLimit2362 4048 = 1549184843701463617711 :=
  odd_part_limit_at_4048_4049 (Or.inl rfl)

theorem odd_part_limit_at_4049 :
    0 < elevenSeed2362 % 2 ^ 4049 ∧ oddPartLimit2362 4049 = 241167077249648952964 :=
  odd_part_limit_at_4048_4049 (Or.inr rfl)

private theorem weight_4048_4049_fits {w q : ℕ} (hw : w = 4048 ∨ w = 4049)
    (hQ : q ≤ oddPartLimit2362 w) (hMod : nonseedValue2362 w q % 3 = 1) :
    weight4048And4049Fits w q = true :=
  decide_eq_true ⟨(odd_part_limit_at_4048_4049 hw).2 ▸ hQ, hMod⟩

private theorem no_terminal_of_complement_check {r y : ℕ}
    (hComp : weight4048And4049ComplementCheck r = true)
    (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) : False := by
  obtain ⟨hPos, hRem, hSquare, hNotDvd⟩ : 0 < r ∧ 0 < elevenSeed2362 % r ∧
      elevenSeed2362 < r * r ∧ ¬ (r - elevenSeed2362 % r) ∣ elevenSeed2362 :=
    of_decide_eq_true hComp
  obtain ⟨d, hd⟩ := hSeed
  have hEq := complement_eq_of_large_supplier hPos hRem hSquare hy hDvd hd
  apply hNotDvd
  rw [← hEq, hd]
  exact dvd_mul_left d y

theorem no_terminal_of_weight_4048_4049_core_checked {w j A r y : ℕ}
    (hChecked : weight4048And4049CoreCheck w 0 23 = true)
    (hFermat : (weight4048And4049FermatRows w).all
      (fun row => decide (fermatRowGood2362 (w, row.1, row.2))) = true)
    (hw : w = 4048 ∨ w = 4049) (hj : j ≤ 22) (hA : A ∈ farTwoFreeMultiplierList)
    (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * A)) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False := by
  subst r
  let q := 11 ^ j * A
  let r := nonseedValue2362 w q
  have hjMem : j ∈ List.range' 0 23 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
  unfold weight4048And4049CoreCheck at hChecked
  have hCheckJ := List.all_eq_true.mp hChecked j hjMem
  have hRow := List.all_eq_true.mp hCheckJ A hA
  have hFit : weight4048And4049Fits w q = true := weight_4048_4049_fits hw hQ hrMod
  have hOk : (weight4048And4049ComplementCheck r || (weight4048And4049DivisorCheck w q ||
      ((weight4048And4049FermatRows w).map Prod.fst).contains q)) = true := by
    change (if weight4048And4049Fits w q then
      weight4048And4049ComplementCheck r || (weight4048And4049DivisorCheck w q ||
        ((weight4048And4049FermatRows w).map Prod.fst).contains q) else true) = true at hRow
    rwa [if_pos hFit] at hRow
  rcases Bool.or_eq_true_iff.mp hOk with hComp | hComposite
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

private theorem base_le_of_transform {base p c d : ℕ}
    (hPair : (c,d) ∈ weight4048And4049Transforms) (hBase : 1 ≤ base)
    (hp : p = c * base - d) : base ≤ p := by
  simp only [weight4048And4049Transforms, List.mem_cons, List.not_mem_nil, or_false] at hPair
  rcases hPair with h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> omega

private theorem base_exponent_mem {a n : ℕ} (ha : 1 ≤ a) (haHi : a ≤ 67)
    (hn : 0 < n) (hCap : (2 : ℕ) ^ a * n - 1 ≤ weight4048And4049ExteriorCap) :
    a ∈ weight4048And4049BaseExponents n := by
  have hPow : (2 : ℕ) ^ a ≤ (weight4048And4049ExteriorCap + 1) / n :=
    (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hPos : 0 < (weight4048And4049ExteriorCap + 1) / n :=
    (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hPow
  have hLog := (Nat.le_log2 hPos.ne').mpr hPow
  have hMin := le_min haHi hLog
  exact List.mem_range'_1.mpr ⟨ha, by omega⟩

theorem no_terminal_of_weight_4048_4049_exterior_checked {w a j A c d p q r y : ℕ}
    (hChecked : weight4048And4049ExteriorCheck w 0 20 = true)
    (hw : w = 4048 ∨ w = 4049)
    (hPair : (c,d) ∈ ([(1,0),(2,1),(4,3),(8,7),(8,1)] : List (ℕ × ℕ)))
    (ha : 1 ≤ a) (haHi : a ≤ 67) (hj : j ≤ 19) (hA : A ∈ farTwoFreeMultiplierList)
    (hBase : 25364273089539473407 ≤ 2 ^ a * 11 ^ j * A - 1)
    (hp : p = c * (2 ^ a * 11 ^ j * A - 1) - d)
    (hpLo : 25364273089539473407 ≤ p) (hpHi : p ≤ 241167077249648952964)
    (hq : q = if w = 4048 then 11 * p else p)
    (hQ : q ≤ oddPartLimit2362 w) (hr : r = nonseedValue2362 w q) (hrMod : r % 3 = 1)
    (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) : False := by
  let n := 11 ^ j * A
  let base := 2 ^ a * n - 1
  have hBaseLo : weight4048And4049ExteriorFloor ≤ base := by
    simpa only [weight4048And4049ExteriorFloor, base, n, Nat.mul_assoc] using hBase
  have hpEq : p = c * base - d := by simpa only [base, n, Nat.mul_assoc] using hp
  have hqEq : q = weight4048And4049ExteriorPart w p := hq
  have hBasePos : 0 < base := (by decide : 0 < weight4048And4049ExteriorFloor).trans_le hBaseLo
  have hBaseCap : base ≤ weight4048And4049ExteriorCap :=
    (base_le_of_transform hPair hBasePos hpEq).trans hpHi
  have hnPos : 0 < n := by
    by_contra! h
    have hZero : n = 0 := Nat.eq_zero_of_le_zero h
    simp [base, hZero] at hBasePos
  have haMem := base_exponent_mem ha haHi hnPos hBaseCap
  have hjMem : j ∈ List.range' 0 20 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
  unfold weight4048And4049ExteriorCheck at hChecked
  have hAtJ := List.all_eq_true.mp hChecked j hjMem
  have hAtA := List.all_eq_true.mp hAtJ A hA
  have hAtBase := List.all_eq_true.mp hAtA a haMem
  rw [show 2 ^ a * (11 ^ j * A) - 1 = base by rfl, if_pos hBaseLo] at hAtBase
  have hAtP := List.all_eq_true.mp hAtBase (c,d) hPair
  have hP : weight4048And4049ExteriorFloor ≤ p ∧ p ≤ weight4048And4049ExteriorCap :=
    ⟨hpLo, hpHi⟩
  have hFit : weight4048And4049Fits w q = true := weight_4048_4049_fits hw hQ (hr ▸ hrMod)
  have hComp : weight4048And4049ComplementCheck r = true := by
    simpa only [Prod.fst, Prod.snd, ← hpEq, ← hqEq, ← hr, if_pos hP, if_pos hFit] using hAtP
  exact no_terminal_of_complement_check hComp hy hDvd hSeed

#print axioms odd_part_limit_at_4048_4049
#print axioms no_terminal_of_weight_4048_4049_core_checked
#print axioms no_terminal_of_weight_4048_4049_exterior_checked

end OMA.Erdos1052Z11Weight4048And4049Checks
