import Erdos1052Z11NineTwoElevenAsymCongruenceSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineDistinctElevenCongruence

open OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport (Row)
open private checkRow no_congruence_of_checked_row from Erdos1052Z11NineTwoElevenAsymCongruenceSupport

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6000

-- Negative Euclidean convergents for 2^2483 and 2^3805 modulo 11^504.
private def lowerRow : Row := ⟨2483, 3804,
    123207309525820405854156833536503362454711554323299637121052306058107935210284416494489833522009541947357392827860865676346822077895537226049676643511257705536113194627769108101370018035049229687861771603250722097570143627403394617762833422784046201283240287415480487133791187989175024887039637086736159315364812412291108648443403305137688875680358602458101313710905032874544159617912627769382637560276303040863635320589858082154287562061798818730714554427707413,
    1914275561643219713197070401517471388378125438890649062406274860⟩

private def upperRow : Row := ⟨3805, 4933,
    141840119681333696694077070724884293080004652004138627353139617127006468310413755632554004121745340982633283142226338425431981993648491702831752852628565653004766361133681994499413593342240818278741365535890902587544883036658128890016145981952716656834160479263652175889023481997066636074498362416623561305225090245870769050956211504108737926609088308992949044162687483786452254177973390753953700616548495113566611485255412008918825425184213107049151952791553235,
    1375384125867747043591890602359119659105515993999384607484046959⟩

private theorem lower_row_checked : checkRow (2 ^ 211) (2 ^ 211) (11 ^ 504) lowerRow = true := by
  decide +kernel

private theorem upper_row_checked : checkRow (2 ^ 211) (2 ^ 211) (11 ^ 504) upperRow = true := by
  decide +kernel

private theorem no_small_distinct_eleven_congruence {alpha x v : ℕ}
    (hAlphaLo : 2483 ≤ alpha) (hAlphaHi : alpha ≤ 4933)
    (hxPos : 0 < x) (hxCap : x ≤ 2 ^ 211)
    (hvPos : 0 < v) (hvCap : v ≤ 2 ^ 211)
    (hMod : x * (2 : ℕ) ^ alpha ≡ v [MOD 11 ^ 504]) : False := by
  by_cases hLower : alpha ≤ 3804
  · exact no_congruence_of_checked_row lower_row_checked hAlphaLo hLower
      hxPos hxCap hvPos hvCap hMod
  · have hUpper : 3805 ≤ alpha := by omega
    exact no_congruence_of_checked_row upper_row_checked hUpper hAlphaHi
      hxPos hxCap hvPos hvCap hMod

/-- A bounded cofactor cannot give the required congruence for a direct child of an eleven factor. -/
theorem nine_distinct_eleven_congruence_impossible {alpha k ell A F r : ℕ}
    (hAlphaLo : 2483 ≤ alpha) (hAlphaHi : alpha ≤ 4933) (hk : 566 ≤ k)
    (hA : 0 < A) (hF : 0 < F) (hAF : A * F ≤ 2 ^ 203)
    (hr : r + 1 = 2 ^ alpha * 11 ^ ell * F)
    (hDvd : (11 : ℕ) ^ (k - 2) ∣ 244 * A * r - 1) : False := by
  let x := 244 * A * F
  let c := 244 * A * r - 1
  let d := 244 * A + 1
  have hPowPos : 0 < (11 : ℕ) ^ ell := Nat.pow_pos (by decide)
  have hTwo : 2 ≤ (2 : ℕ) ^ alpha :=
    (show 2 = (2 : ℕ) ^ 1 by rfl).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have hPowLe : (2 : ℕ) ^ alpha ≤ r + 1 := by
    rw [hr]
    exact (Nat.le_mul_of_pos_right _ hPowPos).trans (Nat.le_mul_of_pos_right _ hF)
  have hrPos : 0 < r := by omega
  have hIdentity : 11 ^ ell * (x * 2 ^ alpha) = c + d := calc
    _ = 244 * A * (r + 1) := by rw [hr]; dsimp only [x]; ac_rfl
    _ = _ := by
      rw [Nat.mul_add, Nat.mul_one]
      dsimp only [c, d]
      have hrOne : 1 ≤ 244 * A * r := Nat.mul_pos (Nat.mul_pos (by decide) hA) hrPos
      omega
  have hdPos : 0 < d := Nat.succ_pos _
  have hdCap : d ≤ 244 * 2 ^ 203 + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 244 ((Nat.le_mul_of_pos_right A hF).trans hAF)) 1
  have hEll : ell ≤ 60 := by
    by_contra! hLarge
    have hc61 : (11 : ℕ) ^ 61 ∣ c :=
      (pow_dvd_pow 11 (show 61 ≤ k - 2 by omega)).trans hDvd
    have hSum61 : (11 : ℕ) ^ 61 ∣ c + d :=
      hIdentity ▸ (pow_dvd_pow 11 (show 61 ≤ ell by omega)).mul_right _
    have hd61 := (Nat.dvd_add_iff_right hc61).mpr hSum61
    exact (by decide +kernel : 244 * 2 ^ 203 + 1 < (11 : ℕ) ^ 61).not_ge
      ((Nat.le_of_dvd hdPos hd61).trans hdCap)
  have hcDvd : (11 : ℕ) ^ ell ∣ c :=
    (pow_dvd_pow 11 (show ell ≤ k - 2 by omega)).trans hDvd
  have hSumDvd : (11 : ℕ) ^ ell ∣ c + d := hIdentity ▸ dvd_mul_right _ _
  have hdDvd : (11 : ℕ) ^ ell ∣ d := (Nat.dvd_add_iff_right hcDvd).mpr hSumDvd
  let v := d / 11 ^ ell
  have hvEq : 11 ^ ell * v = d := Nat.mul_div_cancel' hdDvd
  have hvPos : 0 < v := Nat.div_pos (Nat.le_of_dvd hdPos hdDvd) hPowPos
  have hvCap : v ≤ 2 ^ 211 := calc
    _ ≤ d := Nat.div_le_self _ _
    _ ≤ 244 * 2 ^ 203 + 1 := hdCap
    _ ≤ _ := by decide +kernel
  have hxPos : 0 < x := Nat.mul_pos (Nat.mul_pos (by decide) hA) hF
  have hxCap : x ≤ 2 ^ 211 := calc
    _ = 244 * (A * F) := Nat.mul_assoc 244 A F
    _ ≤ 244 * 2 ^ 203 := Nat.mul_le_mul_left 244 hAF
    _ ≤ _ := by decide +kernel
  have hcLarge : (11 : ℕ) ^ (ell + 504) ∣ c :=
    (pow_dvd_pow 11 (show ell + 504 ≤ k - 2 by omega)).trans hDvd
  have hScaled : (11 : ℕ) ^ ell * (x * 2 ^ alpha) ≡ 11 ^ ell * v [MOD 11 ^ ell * 11 ^ 504] := by
    rw [← pow_add (11 : ℕ) ell 504, hIdentity, hvEq]
    simpa only [Nat.zero_add] using hcLarge.modEq_zero_nat.add_right d
  exact no_small_distinct_eleven_congruence hAlphaLo hAlphaHi hxPos hxCap hvPos hvCap
    (Nat.ModEq.mul_left_cancel' hPowPos.ne' hScaled)

#print axioms nine_distinct_eleven_congruence_impossible

end OMA.Erdos1052Z11NineDistinctElevenCongruence
