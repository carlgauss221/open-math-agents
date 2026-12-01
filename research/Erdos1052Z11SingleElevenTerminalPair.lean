import Erdos1052Z11TwoElevenTerminalWeightBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleElevenTerminalPair

open OMA.Erdos1052Z11ElevenTerminalCorrection (terminal_eleven_correction_bound)
open private cast_eq_neg_one_of_dvd_succ cast_raw_seed_eq_one dvd_sub_one_of_cast_eq_one
  from Erdos1052Z11TwoElevenTerminalWeightBound

set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2000

private def magnitudeFactor : ℕ := 11 ^ 778 * 2 ^ 1412

private theorem direct_terminal_weight_le_1187 {e s y Y j : ℕ}
    (hs : 0 < s) (hsy : s < y) (hSupplier : s ∣ y + 1) (hj : j ≤ e)
    (hDvd : 11 ^ j ∣ s + 1) (hSeed : 122 * Y = 1 + 11 ^ e) (hyY : y ∣ Y)
    (hMagnitude : 11 ^ e ≤ 2 * magnitudeFactor * (s + 1)) :
    j ≤ 1187 := by
  have hePos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  have hBound : s * (11 ^ j - 1) ≤ s * (16 * magnitudeFactor) := calc
    _ ≤ 244 * Y := terminal_eleven_correction_bound hDvd hj hSeed hyY hsy hSupplier
    _ = 2 * (122 * Y) := by ring
    _ = 2 * (1 + (11 : ℕ) ^ e) := by rw [hSeed]
    _ ≤ 4 * 11 ^ e := by omega
    _ ≤ 4 * (2 * magnitudeFactor * (s + 1)) := Nat.mul_le_mul_left _ hMagnitude
    _ ≤ 4 * (2 * magnitudeFactor * (2 * s)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have hCap := Nat.le_of_mul_le_mul_left hBound hs
  by_contra! hLarge
  have hLower : (11 : ℕ) ^ 1188 - 1 ≤ 11 ^ j - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hLarge) _
  exact (by decide +kernel : 16 * magnitudeFactor < 11 ^ 1188 - 1).not_ge (hLower.trans hCap)

private theorem terminal_weight_le_half_of_correction {e x j : ℕ}
    (heEven : e % 2 = 0) (hx : 0 < x) (hxCap : x ≤ 1 + 11 ^ e)
    (hj : 11 ^ j ∣ x + 1) (hCorr : x * (11 ^ j - 1) ≤ 4 * (1 + 11 ^ e)) :
    j ≤ e / 2 := by
  have hePos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  have hjPos : 0 < (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hPower : (11 : ℕ) ^ j ≤ 2 * x := (Nat.le_of_dvd (Nat.succ_pos x) hj).trans (by omega)
  have hExpand : x * (11 ^ j - 1) + x = x * 11 ^ j := calc
    _ = x * ((11 ^ j - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ (11 : ℕ) ^ j)]
  have hSquare : (11 : ℕ) ^ (j + j) ≤ 20 * 11 ^ e := calc
    _ = (11 : ℕ) ^ j * 11 ^ j := pow_add _ _ _
    _ ≤ (2 * x) * 11 ^ j := Nat.mul_le_mul_right _ hPower
    _ = 2 * (x * (11 ^ j - 1) + x) := by rw [hExpand, Nat.mul_assoc]
    _ ≤ 2 * (4 * (1 + 11 ^ e) + (1 + 11 ^ e)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hCorr hxCap)
    _ ≤ _ := by omega
  have hStrict : (11 : ℕ) ^ (j + j) < 11 ^ (e + 2) := hSquare.trans_lt (by
    rw [pow_add]
    simpa only [Nat.mul_comm 20 (11 ^ e)] using
      Nat.mul_lt_mul_of_pos_left (by decide : (20 : ℕ) < 11 ^ 2) hePos)
  have hExp := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp hStrict
  omega

private theorem two_step_terminal_correction_bound {e c y s t j : ℕ}
    (hts : t < s) (hsy : s < y) (htSup : t ∣ s + 1) (hsSup : s ∣ y + 1)
    (hc : c * y = 1 + 11 ^ e) (hjLe : j ≤ e) (hj : 11 ^ j ∣ t + 1) :
    t * (11 ^ j - 1) ≤ 4 * (1 + 11 ^ e) := by
  obtain ⟨l, hl⟩ := htSup
  obtain ⟨k, hk⟩ := hsSup
  let Q := k * l + k + 1
  have hFactor : y + Q = (k * l) * (t + 1) := calc
    _ = (y + 1) + k * l + k := by dsimp only [Q]; ac_rfl
    _ = k * (s + 1) + k * l := by rw [hk]; ring
    _ = _ := by rw [hl]; ring
  have hDvd : 11 ^ j ∣ c * (y + Q) := by
    rw [hFactor]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hj _) _
  rw [Nat.mul_add, hc, Nat.add_comm 1, Nat.add_assoc] at hDvd
  have hCorrection := (Nat.dvd_add_right (pow_dvd_pow 11 hjLe)).mp hDvd
  have hSize := Nat.le_of_dvd (by omega : 0 < 1 + c * Q) hCorrection
  have hKSize : k * (t + 1) ≤ y + 1 := by
    rw [hk, Nat.mul_comm s k]
    exact Nat.mul_le_mul_left _ hts
  have hQSize : t * Q ≤ 4 * y := calc
    _ = k * (s + 1) + k * t + t := by dsimp only [Q]; rw [hl]; ring
    _ = (y + 1) + k * (t + 1) + t := by rw [hk]; ring
    _ ≤ _ := by omega
  calc
    _ ≤ t * (c * Q) := Nat.mul_le_mul_left _ (by omega)
    _ = c * (t * Q) := by ac_rfl
    _ ≤ c * (4 * y) := Nat.mul_le_mul_left _ hQSize
    _ = 4 * (c * y) := by ac_rfl
    _ = _ := by rw [hc]

private theorem fork_terminal_min_weight_le_1187 {e c y s t j k u : ℕ}
    (hc : 1 < c) (hs : 0 < s) (ht : 0 < t) (hy : 0 < y)
    (hRaw : c * y = 1 + 11 ^ e) (hyEq : y + 1 = s * t * u)
    (hjLe : j ≤ e) (hj : 11 ^ j ∣ s + 1) (hk : 11 ^ k ∣ t + 1)
    (hMagnitude : 11 ^ e ≤ magnitudeFactor * ((s + 1) * (t + 1))) :
    min j k ≤ 1187 := by
  let M : ℕ := 11 ^ min j k
  have hKPos : 0 < magnitudeFactor := by decide +kernel
  have hePos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  have hCUpper : c ≤ 1 + 11 ^ e := (Nat.le_mul_of_pos_right _ hy).trans_eq hRaw
  have hPairSize : (s + 1) * (t + 1) ≤ 4 * (s * t) := calc
    _ ≤ (2 * s) * (2 * t) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have hProd : (s * t) * (c * u) ≤ (s * t) * (16 * magnitudeFactor) := calc
    _ = c * (y + 1) := by rw [hyEq]; ac_rfl
    _ = (1 + 11 ^ e) + c := by rw [Nat.mul_add, hRaw, mul_one]
    _ ≤ 4 * 11 ^ e := by omega
    _ ≤ 4 * (magnitudeFactor * ((s + 1) * (t + 1))) := Nat.mul_le_mul_left _ hMagnitude
    _ ≤ 4 * (magnitudeFactor * (4 * (s * t))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPairSize)
    _ = _ := by ring
  have hCu := Nat.le_of_mul_le_mul_left hProd (Nat.mul_pos hs ht)
  have hsNeg : (s : ZMod M) = -1 :=
    cast_eq_neg_one_of_dvd_succ ((pow_dvd_pow 11 (min_le_left j k)).trans hj)
  have htNeg : (t : ZMod M) = -1 :=
    cast_eq_neg_one_of_dvd_succ ((pow_dvd_pow 11 (min_le_right j k)).trans hk)
  have hyCast : (y : ZMod M) + 1 = (u : ZMod M) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, hsNeg, htNeg,
      neg_mul_neg, one_mul] using congrArg (fun n : ℕ => (n : ZMod M)) hyEq
  have huPos : 0 < u := by
    by_contra! hNo
    have hZero : u = 0 := by omega
    rw [hZero, mul_zero] at hyEq
    omega
  have hySub : (y : ZMod M) = ((u - 1 : ℕ) : ZMod M) := by
    rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one, ← hyCast]
    ring
  have hCMod : ((c * (u - 1) : ℕ) : ZMod M) = 1 := by
    rw [Nat.cast_mul, ← hySub]
    have hEq : 1 + (11 : ℕ) ^ e = c * y * 1 := by rw [mul_one, hRaw]
    simpa only [Nat.cast_one, mul_one] using cast_raw_seed_eq_one hEq
      (pow_dvd_pow 11 ((min_le_left j k).trans hjLe) : M ∣ 11 ^ e)
  have hModBound : M ≤ 16 * magnitudeFactor := by
    by_cases huOne : u = 1
    · have hZero : (1 : ZMod M) = 0 := by
        simpa only [huOne, Nat.sub_self, mul_zero, Nat.cast_zero] using hCMod.symm
      have hOneCast : ((1 : ℕ) : ZMod M) = 0 := Nat.cast_one.trans hZero
      have hDvd : M ∣ 1 := (ZMod.natCast_eq_zero_iff 1 M).mp hOneCast
      have hOne := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hDvd
      omega
    · have hPos : 1 < c * (u - 1) := hc.trans_le (Nat.le_mul_of_pos_right _ (by omega))
      have hDvd := dvd_sub_one_of_cast_eq_one hPos.le hCMod
      calc
        _ ≤ c * (u - 1) - 1 := Nat.le_of_dvd (by omega) hDvd
        _ ≤ c * u := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ ≤ _ := hCu
  by_contra! hLarge
  have hLargePow : (11 : ℕ) ^ 1188 ≤ M := Nat.pow_le_pow_right (by decide) hLarge
  exact (by decide +kernel : 16 * magnitudeFactor < 11 ^ 1188).not_ge
    (hLargePow.trans hModBound)

/-- The eleven weights of two nonseed primes reaching the same eleven
seed divisor are bounded in terms of the eleven exponent. -/
theorem eleven_two_nonseed_terminal_weight_sum_le {e y Y s t a b j k : ℕ}
    (heEven : e % 2 = 0) (hs : s.Prime) (ht : t.Prime)
    (ht2 : t ≠ 2) (ht11 : t ≠ 11) (hst : s ≠ t)
    (hsy : s < y) (hsDvd : s ∣ y + 1)
    (htChain : (t < s ∧ t ∣ s + 1) ∨ (t < y ∧ t ∣ y + 1))
    (hj : j ≤ e) (hk : k ≤ e)
    (hsPow : (2 : ℕ) ^ a * 11 ^ j ∣ s + 1) (htPow : (2 : ℕ) ^ b * 11 ^ k ∣ t + 1)
    (hSeed : 122 * Y = 1 + 11 ^ e) (hyY : y ∣ Y)
    (hMagnitude : (11 : ℕ) ^ e ≤ (11 ^ 778 * 2 ^ 1412) * (2 ^ (a + b) * 11 ^ (j + k))) :
    j + k ≤ 1187 + e / 2 := by
  have hFact : ∃ c : ℕ, 1 < c ∧ c * y = 1 + 11 ^ e := by
    obtain ⟨d, hd⟩ := hyY
    have hdPos : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hd0
      have hY0 : Y = 0 := by simpa only [hd0, mul_zero] using hd
      have hBad : 0 = 1 + 11 ^ e := by simpa only [hY0, mul_zero] using hSeed
      have hPos : 0 < 1 + (11 : ℕ) ^ e := by rw [Nat.add_comm 1]; exact Nat.succ_pos _
      exact hPos.ne' hBad.symm
    refine ⟨122 * d, (by decide : 1 < 122).trans_le (Nat.le_mul_of_pos_right _ hdPos), ?_⟩
    rw [← hSeed, hd]
    ac_rfl
  obtain ⟨c, hc, hRaw⟩ := hFact
  have hyPos := hs.pos.trans hsy
  have hyCap : y ≤ 1 + 11 ^ e := (Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans_eq hRaw
  have hsEleven : 11 ^ j ∣ s + 1 := (dvd_mul_left _ _).trans hsPow
  have htEleven : 11 ^ k ∣ t + 1 := (dvd_mul_left _ _).trans htPow
  have hProduct : ((2 : ℕ) ^ a * 11 ^ j) * (2 ^ b * 11 ^ k) = 2 ^ (a + b) * 11 ^ (j + k) := by
    rw [pow_add (2 : ℕ), pow_add (11 : ℕ)]
    ac_rfl
  have hMagnitude' : (11 : ℕ) ^ e ≤ magnitudeFactor * (((2 : ℕ) ^ a * 11 ^ j) * (2 ^ b * 11 ^ k)) := by
    rw [hProduct]
    exact hMagnitude
  rcases htChain with ⟨hts, htSup⟩ | ⟨hty, htSup⟩
  · have htCoprime : t.Coprime ((2 : ℕ) ^ a * 11 ^ j) :=
      Nat.coprime_mul_iff_right.mpr
        ⟨((Nat.coprime_primes ht Nat.prime_two).mpr ht2).pow_right _,
          ((Nat.coprime_primes ht (by decide : Nat.Prime 11)).mpr ht11).pow_right _⟩
    have hJoint : ((2 : ℕ) ^ a * 11 ^ j) * t ∣ s + 1 :=
      htCoprime.symm.mul_dvd_of_dvd_of_dvd hsPow htSup
    have htBound : (2 : ℕ) ^ b * 11 ^ k ≤ 2 * t :=
      (Nat.le_of_dvd (Nat.succ_pos t) htPow).trans (by have := ht.pos; omega)
    have hTop : ((2 : ℕ) ^ a * 11 ^ j) * (2 ^ b * 11 ^ k) ≤ 2 * (s + 1) := calc
      _ ≤ ((2 : ℕ) ^ a * 11 ^ j) * (2 * t) := Nat.mul_le_mul_left _ htBound
      _ = 2 * (((2 : ℕ) ^ a * 11 ^ j) * t) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos s) hJoint)
    have hTopMagnitude : 11 ^ e ≤ 2 * magnitudeFactor * (s + 1) := calc
      _ ≤ magnitudeFactor * (((2 : ℕ) ^ a * 11 ^ j) * (2 ^ b * 11 ^ k)) := hMagnitude'
      _ ≤ magnitudeFactor * (2 * (s + 1)) := Nat.mul_le_mul_left _ hTop
      _ = _ := by ac_rfl
    have hJ := direct_terminal_weight_le_1187 hs.pos hsy hsDvd hj hsEleven hSeed hyY hTopMagnitude
    have hCorrection := two_step_terminal_correction_bound hts hsy htSup hsDvd hRaw hk htEleven
    have hK := terminal_weight_le_half_of_correction heEven ht.pos (hts.le.trans (hsy.le.trans hyCap))
      htEleven hCorrection
    omega
  · have hST := ((Nat.coprime_primes hs ht).mpr hst).mul_dvd_of_dvd_of_dvd hsDvd htSup
    obtain ⟨u, hu⟩ := hST
    have hPairMagnitude : 11 ^ e ≤ magnitudeFactor * ((s + 1) * (t + 1)) :=
      hMagnitude'.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.le_of_dvd (Nat.succ_pos s) hsPow) (Nat.le_of_dvd (Nat.succ_pos t) htPow)))
    have hMin := fork_terminal_min_weight_le_1187 hc hs.pos ht.pos hyPos hRaw hu hj
      hsEleven htEleven hPairMagnitude
    have hHalf (x w : ℕ) (hx : 0 < x) (hxy : x < y) (hxSup : x ∣ y + 1)
        (hw : w ≤ e) (hwDvd : 11 ^ w ∣ x + 1) : w ≤ e / 2 := by
      have hCorr : x * (11 ^ w - 1) ≤ 4 * (1 + 11 ^ e) := calc
        _ ≤ 244 * Y := terminal_eleven_correction_bound hwDvd hw hSeed hyY hxy hxSup
        _ = 2 * (122 * Y) := by ring
        _ = 2 * (1 + (11 : ℕ) ^ e) := by rw [hSeed]
        _ ≤ _ := by omega
      exact terminal_weight_le_half_of_correction heEven hx (hxy.le.trans hyCap) hwDvd hCorr
    have hJ := hHalf s j hs.pos hsy hsDvd hj hsEleven
    have hK := hHalf t k ht.pos hty htSup hk htEleven
    rcases le_total j k with h | h
    · rw [min_eq_left h] at hMin
      omega
    · rw [min_eq_right h] at hMin
      omega

#print axioms eleven_two_nonseed_terminal_weight_sum_le

end OMA.Erdos1052Z11SingleElevenTerminalPair
