import Erdos1052Z11SingleNonseedCandidatesAt2362Base
import Erdos1052Z11TerminalOddPartMod1181
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalCRTAt2362

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11PrimeElevenSeedOrder
  (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11TerminalOddPartMod1181 (eleven_seed2362_divisor_mod1181)
open private complement_le_of_dvd_add from Erdos1052Z11ElevenTerminalOddPart
open private prime1181 from Erdos1052Z11TerminalOddPartMod1181

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 5000

local instance : Fact (Nat.Prime 1181) := ⟨prime1181⟩

private def providerIndex (r : ℕ) : ℕ :=
  let x : ZMod 1181 := r
  ((2 - 2 * x) / (12 * x)).val

private def providerFloor (r : ℕ) : ℕ :=
  2 + 12 * providerIndex r

private def firstCorrection (r : ℕ) : ℕ :=
  r - elevenSeed2362 % r

private def divisorIndex (r : ℕ) : ℕ :=
  ((1 - (firstCorrection r : ZMod 1181)) / (r : ZMod 1181)).val

private def divisorFloor (r : ℕ) : ℕ :=
  firstCorrection r + r * divisorIndex r

/-- Check the least divisor from the two congruences, and test the remaining
progression only when it lies within the given length limit. -/
def terminalCRTCheck (w q : ℕ) (limit : ℕ := 12) : Bool :=
  let r := nonseedValue2362 w q
  if r % 1181 = 0 then true
  else
    let lower := divisorFloor r
    let upper := elevenSeed2362 / (providerFloor r * r - 1)
    if upper < lower then true
    else
      let step := 1181 * r
      let count := (upper - lower) / step + 1
      if count ≤ limit then
        (List.range count).all (fun i => decide (elevenSeed2362 % (lower + step * i) ≠ 0))
      else false

private theorem eleven_seed2362_divisor_mod_four {d : ℕ} (hd : d ∣ elevenSeed2362) :
    d % 4 = 1 := by
  induction d using Nat.recOnMul with
  | zero =>
    exact ((by decide +kernel : 0 < elevenSeed2362).ne' (Nat.zero_dvd.mp hd)).elim
  | one => decide
  | prime p hp =>
    have hPLarge : 61 < p := by
      by_contra! hpSmall
      have hGcd := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hpSmall)
      rw [(by decide +kernel : Nat.gcd elevenSeed2362 (Nat.factorial 61) = 1)] at hGcd
      exact hp.ne_one (Nat.dvd_one.mp hGcd)
    have hNormalized : elevenSeed2362 ∣ 1 + 11 ^ (2 * 1181) :=
      Nat.div_dvd_of_dvd (by decide +kernel : (122 : ℕ) ∣ 1 + 11 ^ 2362)
    have hOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hp hPLarge
      prime1181 (by decide) (hd.trans hNormalized)
    have hFour : 4 ∣ p - 1 := (dvd_mul_right 4 1181).trans hOrder
    have hpLo := hp.two_le
    omega
  | mul a b ha hb =>
    have ha' := ha ((dvd_mul_right a b).trans hd)
    have hb' := hb ((dvd_mul_left b a).trans hd)
    rw [Nat.mul_mod, ha', hb']

private theorem provider_mod_twelve {r k y : ℕ} (hr4 : r % 4 = 3) (hr3 : r % 3 = 1)
    (hy3 : y % 3 = 1) (hySeed : y ∣ elevenSeed2362) (hEq : y + 1 = r * k) :
    k % 12 = 2 := by
  have hCoprime : Nat.Coprime 4 3 := by decide
  have hrMod : r ≡ 7 [MOD 12] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hCoprime).mp ⟨hr4, hr3⟩
  have hyMod : y ≡ 1 [MOD 12] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hCoprime).mp ⟨eleven_seed2362_divisor_mod_four hySeed, hy3⟩
  have hRel : 7 * k ≡ 2 [MOD 12] := by
    calc
      7 * k ≡ r * k [MOD 12] := hrMod.symm.mul_right k
      _ = y + 1 := hEq.symm
      _ ≡ 2 [MOD 12] := hyMod.add_right 1
  have hMod : k ≡ 2 [MOD 12] := by
    calc
      k = 1 * k := (Nat.one_mul k).symm
      _ ≡ (7 * 7) * k [MOD 12] := (by decide : (1 : ℕ) ≡ 7 * 7 [MOD 12]).mul_right k
      _ = (7 * k) * 7 := by ac_rfl
      _ ≡ 2 * 7 [MOD 12] := hRel.mul_right 7
      _ ≡ 2 [MOD 12] := by decide
  exact hMod

private theorem remainder_of_linear_equation {t : ℕ} {a b : ZMod 1181}
    (ha : a ≠ 0) (ht : (t : ZMod 1181) * a = b) :
    t % 1181 = (b / a).val := by
  rw [← ZMod.val_natCast]
  exact congrArg ZMod.val ((eq_div_iff ha).mpr ht)

private theorem terminal_crt_provider_floor {r k : ℕ}
    (hr : (r : ZMod 1181) ≠ 0) (hk12 : k % 12 = 2)
    (hk1181 : (r : ZMod 1181) * (k : ZMod 1181) = 2) :
    providerFloor r ≤ k := by
  let u := k / 12
  have hkEq : k = 2 + 12 * u := by
    have hDiv := Nat.mod_add_div k 12
    rw [hk12] at hDiv
    exact hDiv.symm
  have hkZ : (k : ZMod 1181) = 2 + 12 * (u : ZMod 1181) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun z : ℕ => (z : ZMod 1181)) hkEq
  rw [hkZ] at hk1181
  have huEq : (u : ZMod 1181) * (12 * (r : ZMod 1181)) = 2 - 2 * (r : ZMod 1181) := by
    linear_combination hk1181
  have hCoefficient : (12 : ZMod 1181) * (r : ZMod 1181) ≠ 0 :=
    mul_ne_zero (by decide) hr
  have huRem : u % 1181 = providerIndex r := remainder_of_linear_equation hCoefficient huEq
  have huLe : providerIndex r ≤ u := huRem ▸ Nat.mod_le u 1181
  rw [hkEq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 12 huLe) 2

private theorem terminal_crt_divisor_progression {r d : ℕ} (hr : 0 < r)
    (hrNonzero : (r : ZMod 1181) ≠ 0) (hRem : 0 < elevenSeed2362 % r)
    (hDvd : r ∣ elevenSeed2362 + d) (hdDvd : d ∣ elevenSeed2362) :
    ∃ i : ℕ, d = divisorFloor r + (1181 * r) * i := by
  let Y := elevenSeed2362
  let d0 := firstCorrection r
  have hd0Le : d0 ≤ d := complement_le_of_dvd_add hRem hDvd
  have hd0Dvd : r ∣ Y + d0 := by
    refine ⟨Y / r + 1, ?_⟩
    have hDiv := Nat.mod_add_div Y r
    have hLt := Nat.mod_lt Y hr
    change Y + (r - Y % r) = r * (Y / r + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hDiff : Y + d - (Y + d0) = d - d0 := by omega
  obtain ⟨t, ht⟩ : r ∣ d - d0 := by
    rw [← hDiff]
    exact Nat.dvd_sub hDvd hd0Dvd
  have hdEq : d = d0 + r * t := by omega
  have hdMod : d ≡ 1 [MOD 1181] := eleven_seed2362_divisor_mod1181 hdDvd
  have hdZ : (d : ZMod 1181) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hdMod
  have hdEqZ : (d : ZMod 1181) = (d0 : ZMod 1181) + (r : ZMod 1181) * (t : ZMod 1181) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (fun z : ℕ => (z : ZMod 1181)) hdEq
  rw [hdEqZ] at hdZ
  have htZ : (t : ZMod 1181) * (r : ZMod 1181) = 1 - (d0 : ZMod 1181) := by
    linear_combination hdZ
  have htRem : t % 1181 = divisorIndex r := remainder_of_linear_equation hrNonzero htZ
  let i := t / 1181
  have htEq : t = divisorIndex r + 1181 * i := by
    have hDiv := Nat.mod_add_div t 1181
    rw [htRem] at hDiv
    exact hDiv.symm
  refine ⟨i, ?_⟩
  calc
    d = d0 + r * t := hdEq
    _ = d0 + r * (divisorIndex r + 1181 * i) := congrArg (fun z : ℕ => d0 + r * z) htEq
    _ = divisorFloor r + (1181 * r) * i := by
      change d0 + r * (divisorIndex r + 1181 * i) = d0 + r * divisorIndex r + (1181 * r) * i
      ring

/-- The CRT check excludes a larger supplier in the eleven seed when the
exterior primes have residue one modulo three. -/
theorem terminal_crt_check_sound {w q limit y : ℕ}
    (hCheck : terminalCRTCheck w q limit = true) (hw : 2 ≤ w)
    (hrPrime : (nonseedValue2362 w q).Prime) (hrMod3 : nonseedValue2362 w q % 3 = 1)
    (_hry : nonseedValue2362 w q < y) (hrDiv : nonseedValue2362 w q ∣ y + 1)
    (hySeed : y ∣ elevenSeed2362) (hyMod3 : y % 3 = 1) : False := by
  let r := nonseedValue2362 w q
  let Y := elevenSeed2362
  change r % 3 = 1 at hrMod3
  change r ∣ y + 1 at hrDiv
  have hrTwo : 2 ≤ r := hrPrime.two_le
  have hrFour : r % 4 = 3 := by
    have hrPos : 1 ≤ 2 ^ w * q := by
      change 2 ≤ 2 ^ w * q - 1 at hrTwo
      omega
    have hrEq : r + 1 = 2 ^ w * q := Nat.sub_add_cancel hrPos
    have hDvd : (4 : ℕ) ∣ r + 1 := by
      rw [hrEq]
      exact (show (4 : ℕ) ∣ 2 ^ w from pow_dvd_pow 2 hw).mul_right q
    have hRem := Nat.mod_eq_zero_of_dvd hDvd
    omega
  obtain ⟨k, hkEq⟩ := hrDiv
  have hk12 := provider_mod_twelve hrFour hrMod3 hyMod3 hySeed hkEq
  have hyMod : y ≡ 1 [MOD 1181] := eleven_seed2362_divisor_mod1181 hySeed
  have hkMod : r * k ≡ 2 [MOD 1181] := hkEq ▸ hyMod.add_right 1
  have hkZ : (r : ZMod 1181) * (k : ZMod 1181) = 2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hkMod
  have hrNonzero : (r : ZMod 1181) ≠ 0 := by
    intro hZero
    rw [hZero, zero_mul] at hkZ
    exact (by decide : (0 : ZMod 1181) ≠ 2) hkZ
  have hrMod : r % 1181 ≠ 0 := fun h =>
    hrNonzero ((ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hKFloor := terminal_crt_provider_floor hrNonzero hk12 hkZ
  let lower := divisorFloor r
  let size := providerFloor r * r - 1
  let upper := Y / size
  let step := 1181 * r
  let count := (upper - lower) / step + 1
  have hyLower : size ≤ y := by
    apply Nat.sub_le_iff_le_add.mpr
    rw [hkEq, Nat.mul_comm (providerFloor r) r]
    exact Nat.mul_le_mul_left r hKFloor
  have hSize : 0 < size := by
    apply Nat.sub_pos_of_lt
    have hKTwo : 2 ≤ providerFloor r := Nat.le_add_right _ _
    exact (by decide : 1 < 2 * 2).trans_le (Nat.mul_le_mul hKTwo hrTwo)
  obtain ⟨d, hY⟩ := hySeed
  change Y = y * d at hY
  have hDvd : r ∣ Y + d := by
    simpa only [Nat.add_mul, Nat.one_mul, ← hY] using
      (show r ∣ y + 1 from ⟨k, hkEq⟩).mul_right d
  have hdDvd : d ∣ Y := by rw [hY]; exact dvd_mul_left d y
  have hRem : 0 < Y % r := by
    by_contra! hZero
    have hrSeed : r ∣ Y := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hSeedMod := eleven_seed2362_divisor_mod_four hrSeed
    omega
  obtain ⟨i, hiEq⟩ := terminal_crt_divisor_progression (by omega : 0 < r) hrNonzero hRem hDvd hdDvd
  change d = lower + step * i at hiEq
  have hdUpper : d ≤ upper := by
    apply (Nat.le_div_iff_mul_le hSize).2
    rw [Nat.mul_comm d, hY]
    exact Nat.mul_le_mul_right d hyLower
  have hLower : lower ≤ upper := (hiEq.symm ▸ Nat.le_add_right lower (step * i)).trans hdUpper
  have hStep : 0 < step := Nat.mul_pos (by decide) (by omega)
  have hi : i < count := by
    apply Nat.lt_succ_iff.mpr
    apply (Nat.le_div_iff_mul_le hStep).2
    rw [Nat.mul_comm i]
    have hAdd : lower + step * i ≤ upper := hiEq ▸ hdUpper
    omega
  change (if r % 1181 = 0 then true else if upper < lower then true else
    if count ≤ limit then (List.range count).all (fun z => decide (Y % (lower + step * z) ≠ 0))
    else false) = true at hCheck
  simp only [if_neg hrMod, if_neg hLower.not_gt] at hCheck
  have hAll : (List.range count).all (fun z => decide (Y % (lower + step * z) ≠ 0)) = true := by
    split at hCheck
    · exact hCheck
    · contradiction
  have hNotZero := of_decide_eq_true (List.all_eq_true.mp hAll i (List.mem_range.mpr hi))
  exact hNotZero (Nat.mod_eq_zero_of_dvd (hiEq ▸ hdDvd))

#print axioms terminal_crt_check_sound

end OMA.Erdos1052Z11TerminalCRTAt2362
