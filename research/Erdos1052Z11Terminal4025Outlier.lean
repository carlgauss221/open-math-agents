import Erdos1052Z11SingleNonseedCandidatesAt2362Base
import Erdos1052Z11TerminalOddPartMod1181
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Terminal4025Outlier

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11TerminalOddPartMod1181 (eleven_seed2362_divisor_mod1181)
open private complement_le_of_dvd_add from Erdos1052Z11ElevenTerminalOddPart

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 5000

private def outlier : ℕ := nonseedValue2362 4025 38330783477767

private def firstCorrection : ℕ := outlier - elevenSeed2362 % outlier

private def divisorCandidate (i : ℕ) : ℕ :=
  firstCorrection + outlier * (172 + 1181 * i)

private theorem cancel_outlier_mod1181 {a t : ℕ} (h : 855 * t ≡ a [MOD 1181]) :
    t ≡ a * 192 [MOD 1181] := by
  have hInv : 855 * 192 ≡ 1 [MOD 1181] := by decide +kernel
  calc
    t = 1 * t := (Nat.one_mul t).symm
    _ ≡ (855 * 192) * t [MOD 1181] := hInv.symm.mul_right t
    _ = 855 * t * 192 := by ac_rfl
    _ ≡ a * 192 [MOD 1181] := h.mul_right 192

private theorem not_dvd_of_divisor_candidate {i : ℕ} (hi : i < 37) :
    ¬ divisorCandidate i ∣ elevenSeed2362 := by
  have hChecked : ((List.range 37).all fun t =>
      decide (elevenSeed2362 % divisorCandidate t ≠ 0)) = true := by decide +kernel
  have hNotZero : elevenSeed2362 % divisorCandidate i ≠ 0 :=
    of_decide_eq_true (List.all_eq_true.mp hChecked i (List.mem_range.mpr hi))
  exact fun h => hNotZero (Nat.mod_eq_zero_of_dvd h)

/-- The outlier at weight 4025 cannot have a larger supplier dividing the
normalized eleven seed. -/
theorem no_terminal_4025_outlier {y : ℕ}
    (_hry : nonseedValue2362 4025 38330783477767 < y)
    (hrDiv : nonseedValue2362 4025 38330783477767 ∣ y + 1)
    (hySeed : y ∣ elevenSeed2362) : False := by
  let r := outlier
  let Y := elevenSeed2362
  let d0 := firstCorrection
  change r ∣ y + 1 at hrDiv
  change y ∣ Y at hySeed
  have hrMod : r ≡ 855 [MOD 1181] := by decide +kernel
  have hyMod : y ≡ 1 [MOD 1181] := eleven_seed2362_divisor_mod1181 hySeed
  obtain ⟨k, hkEq⟩ := hrDiv
  have hkRelation : 855 * k ≡ 2 [MOD 1181] := by
    calc
      855 * k ≡ r * k [MOD 1181] := hrMod.symm.mul_right k
      _ = y + 1 := hkEq.symm
      _ ≡ 2 [MOD 1181] := hyMod.add_right 1
  have hkMod : k % 1181 = 384 := cancel_outlier_mod1181 hkRelation
  have hkLower : 384 ≤ k := hkMod ▸ Nat.mod_le k 1181
  have hyLower : 384 * r - 1 ≤ y := by
    have hMul : 384 * r ≤ y + 1 := by
      rw [hkEq, Nat.mul_comm 384 r]
      exact Nat.mul_le_mul_left r hkLower
    exact Nat.sub_le_iff_le_add.mpr hMul
  obtain ⟨d, hY⟩ := hySeed
  have hDvd : r ∣ Y + d := by
    simpa only [Nat.add_mul, Nat.one_mul, ← hY] using (show r ∣ y + 1 from ⟨k, hkEq⟩).mul_right d
  have hdDvd : d ∣ Y := by rw [hY]; exact dvd_mul_left d y
  have hdMod : d ≡ 1 [MOD 1181] := eleven_seed2362_divisor_mod1181 hdDvd
  have hrPos : 0 < r := by decide +kernel
  have hRem : 0 < Y % r := by decide +kernel
  have hd0Le : d0 ≤ d := complement_le_of_dvd_add hRem hDvd
  have hd0Dvd : r ∣ Y + d0 := by
    refine ⟨Y / r + 1, ?_⟩
    have hDiv := Nat.mod_add_div Y r
    have hLt := Nat.mod_lt Y hrPos
    change Y + (r - Y % r) = r * (Y / r + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hDiff : Y + d - (Y + d0) = d - d0 := by omega
  obtain ⟨t, ht⟩ : r ∣ d - d0 := by
    rw [← hDiff]
    exact Nat.dvd_sub hDvd hd0Dvd
  have hdEq : d = d0 + r * t := by omega
  have hd0Mod : d0 ≡ 566 [MOD 1181] := by decide +kernel
  have htr : 855 * t ≡ 616 [MOD 1181] := by
    have hdCongr := hd0Mod.add (hrMod.mul_right t)
    rw [← hdEq] at hdCongr
    have hLeft := hdCongr.symm.trans hdMod
    exact Nat.ModEq.add_left_cancel' 566 (hLeft.trans (by decide +kernel))
  have htRem : t % 1181 = 172 :=
    (cancel_outlier_mod1181 htr).trans (by decide +kernel : 616 * 192 ≡ 172 [MOD 1181])
  let i := t / 1181
  have htEq : t = 172 + 1181 * i := by
    have hDiv := Nat.mod_add_div t 1181
    rw [htRem] at hDiv
    exact hDiv.symm
  have hdCandidate : d = divisorCandidate i := by
    rw [hdEq, htEq]
    rfl
  have hYBound : (384 * r - 1) * d ≤ Y := by
    rw [hY]
    exact Nat.mul_le_mul_right d hyLower
  have hi : i < 37 := by
    by_contra! hBig
    have hLower : divisorCandidate 37 ≤ d := by
      rw [hdCandidate]
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left r (Nat.add_le_add_left (Nat.mul_le_mul_left 1181 hBig) 172)) d0
    have hStrict : Y < (384 * r - 1) * divisorCandidate 37 := by decide +kernel
    exact hStrict.not_ge ((Nat.mul_le_mul_left _ hLower).trans hYBound)
  exact not_dvd_of_divisor_candidate hi (hdCandidate ▸ hdDvd)

#print axioms no_terminal_4025_outlier

end OMA.Erdos1052Z11Terminal4025Outlier
