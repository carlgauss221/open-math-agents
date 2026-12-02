import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineThreeNonseedTreeElevenPower

set_option Elab.async false
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 5000

/-- Three ways for the nonseeds to supply one another. -/
inductive TreeShape where
  | pair
  | fork
  | chain

/-- The product of the roots after the other factors have been substituted. -/
def TreeShape.rootProduct : TreeShape → ℤ → ℤ → ℤ → ℤ
  | .pair, U, V, W => (U * (W - 1) - 1) * (V - 1)
  | .fork, U, V, W => U * (V - 1) * (W - 1) - 1
  | .chain, U, V, W => U * (V * (W - 1) - 1) - 1

private theorem TreeShape.rootProduct_modEq (shape : TreeShape)
    {M U V W U' V' W' : ℤ}
    (hU : U ≡ U' [ZMOD M]) (hV : V ≡ V' [ZMOD M]) (hW : W ≡ W' [ZMOD M]) :
    shape.rootProduct U V W ≡ shape.rootProduct U' V' W' [ZMOD M] := by
  cases shape
  · exact ((hU.mul (hW.sub_right 1)).sub_right 1).mul (hV.sub_right 1)
  · exact ((hU.mul (hV.sub_right 1)).mul (hW.sub_right 1)).sub_right 1
  · exact (hU.mul ((hV.mul (hW.sub_right 1)).sub_right 1)).sub_right 1

private theorem natAbs_sub_one_le_two_mul {x : ℤ} {X : ℕ} (hX : 1 ≤ X)
    (hx : x.natAbs ≤ X) : (x - 1).natAbs ≤ 2 * X := by
  have h : (x - 1).natAbs ≤ x.natAbs + 1 := by simpa using Int.natAbs_sub_le x 1
  omega

private theorem natAbs_mul_le_mul {x y : ℤ} {X Y : ℕ}
    (hx : x.natAbs ≤ X) (hy : y.natAbs ≤ Y) : (x * y).natAbs ≤ X * Y := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx hy

private theorem TreeShape.rootProduct_natAbs_le (shape : TreeShape)
    {U V W : ℤ} {X Y Z : ℕ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (hU : U.natAbs ≤ X) (hV : V.natAbs ≤ Y) (hW : W.natAbs ≤ Z) :
    (shape.rootProduct U V W).natAbs ≤ 8 * (X * Y * Z) := by
  have hV' := natAbs_sub_one_le_two_mul hY hV
  have hW' := natAbs_sub_one_le_two_mul hZ hW
  cases shape
  · have hUW : 1 ≤ X * (2 * Z) := Nat.mul_pos hX (Nat.mul_pos (by decide) hZ)
    calc
      _ ≤ (2 * (X * (2 * Z))) * (2 * Y) :=
        natAbs_mul_le_mul (natAbs_sub_one_le_two_mul hUW (natAbs_mul_le_mul hU hW')) hV'
      _ = _ := by ring
  · have hUVW : 1 ≤ X * (2 * Y) * (2 * Z) :=
      Nat.mul_pos (Nat.mul_pos hX (Nat.mul_pos (by decide) hY)) (Nat.mul_pos (by decide) hZ)
    calc
      _ ≤ 2 * (X * (2 * Y) * (2 * Z)) :=
        natAbs_sub_one_le_two_mul hUVW (natAbs_mul_le_mul (natAbs_mul_le_mul hU hV') hW')
      _ = _ := by ring
  · have hVW : 1 ≤ Y * (2 * Z) := Nat.mul_pos hY (Nat.mul_pos (by decide) hZ)
    have hUVW : 1 ≤ X * (2 * (Y * (2 * Z))) := Nat.mul_pos hX (Nat.mul_pos (by decide) hVW)
    calc
      _ ≤ 2 * (X * (2 * (Y * (2 * Z)))) :=
        natAbs_sub_one_le_two_mul hUVW
          (natAbs_mul_le_mul hU (natAbs_sub_one_le_two_mul hVW (natAbs_mul_le_mul hV hW')))
      _ = _ := by ring

private def maskedTerm (keep : Bool) (x : ℕ) : ℕ := if keep then x else 0

private def maskedFactor (keep : Bool) (x : ℕ) : ℕ := if keep then x else 1

private theorem maskedFactor_pos (keep : Bool) {x : ℕ} (hx : 0 < x) :
    0 < maskedFactor keep x := by cases keep <;> simp [maskedFactor, hx]

private theorem maskedFactor_le (keep : Bool) {x : ℕ} (hx : 1 ≤ x) :
    maskedFactor keep x ≤ x := by cases keep <;> simp [maskedFactor, hx]

private theorem maskedFactor_mul (keep : Bool) (x y : ℕ) :
    maskedFactor keep (x * y) = maskedFactor keep x * maskedFactor keep y := by
  cases keep <;> simp [maskedFactor]

private theorem natAbs_maskedTerm_le (keep : Bool) {x d : ℕ}
    (hx : 0 < x) (hd : 0 < d) :
    1 ≤ maskedFactor keep x * d ∧
      ((maskedTerm keep (x * d) : ℕ) : ℤ).natAbs ≤ maskedFactor keep x * d := by
  constructor
  · exact Nat.mul_pos (maskedFactor_pos keep hx) hd
  · cases keep <;> simp [maskedTerm, maskedFactor, Int.natAbs_mul]

private theorem intModEq_maskedTerm {m x : ℕ} (keep : Bool)
    (hDvd : keep = false → m ∣ x) :
    (x : ℤ) ≡ (maskedTerm keep x : ℤ) [ZMOD (m : ℤ)] := by
  cases keep
  · change (x : ℤ) ≡ 0 [ZMOD (m : ℤ)]
    exact (Int.natCast_dvd_natCast.mpr (hDvd rfl)).modEq_zero_int
  · exact Int.ModEq.rfl

private theorem masked_tree_power_lt
    (shape : TreeShape) {e x a b c j k l A D F J C L : ℕ} (keepU keepV keepW : Bool)
    (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J) (hCap : A * D * F * J ≤ C)
    (hCut : 244 * 8 * C + 123 < L) (hx : x ≤ e)
    (hU : keepU = false → x ≤ j) (hV : keepV = false → x ≤ k) (hW : keepW = false → x ≤ l)
    (hRaw : 244 * (A : ℤ) * shape.rootProduct ((2 ^ a * 11 ^ j * D : ℕ) : ℤ)
      ((2 ^ b * 11 ^ k * F : ℕ) : ℤ) ((2 ^ c * 11 ^ l * J : ℕ) : ℤ) = ((11 ^ e : ℕ) : ℤ) + 123) :
    (11 : ℕ) ^ x < L * (maskedFactor keepU (2 ^ a * 11 ^ j) *
      maskedFactor keepV (2 ^ b * 11 ^ k) * maskedFactor keepW (2 ^ c * 11 ^ l)) := by
  let U : ℕ := 2 ^ a * 11 ^ j
  let V : ℕ := 2 ^ b * 11 ^ k
  let W : ℕ := 2 ^ c * 11 ^ l
  let M : ℕ := 11 ^ x
  let X := maskedFactor keepU U
  let Y := maskedFactor keepV V
  let Z := maskedFactor keepW W
  let masked := shape.rootProduct (maskedTerm keepU (U * D) : ℤ)
    (maskedTerm keepV (V * F) : ℤ) (maskedTerm keepW (W * J) : ℤ)
  change M < L * (X * Y * Z)
  change 244 * (A : ℤ) * shape.rootProduct ((U * D : ℕ) : ℤ)
    ((V * F : ℕ) : ℤ) ((W * J : ℕ) : ℤ) = ((11 ^ e : ℕ) : ℤ) + 123 at hRaw
  have modulus_dvd {q p d : ℕ} (h : x ≤ q) : M ∣ p * 11 ^ q * d :=
    (pow_dvd_pow 11 h).trans (by
      rw [show p * 11 ^ q * d = 11 ^ q * (p * d) by ac_rfl]
      exact dvd_mul_right _ _)
  have hCongr := shape.rootProduct_modEq
    (intModEq_maskedTerm keepU (fun h => modulus_dvd (p := 2 ^ a) (d := D) (hU h)))
    (intModEq_maskedTerm keepV (fun h => modulus_dvd (p := 2 ^ b) (d := F) (hV h)))
    (intModEq_maskedTerm keepW (fun h => modulus_dvd (p := 2 ^ c) (d := J) (hW h)))
  have hRawMod : 244 * (A : ℤ) * masked ≡ 123 [ZMOD (M : ℤ)] := by
    have he : ((11 ^ e : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 11 hx)).modEq_zero_int
    calc
      _ ≡ 244 * (A : ℤ) * shape.rootProduct ((U * D : ℕ) : ℤ)
          ((V * F : ℕ) : ℤ) ((W * J : ℕ) : ℤ) [ZMOD (M : ℤ)] := hCongr.symm.mul_left _
      _ ≡ 123 [ZMOD (M : ℤ)] := by
        rw [hRaw]
        simpa only [zero_add] using he.add_right 123
  have hNonzero : 244 * (A : ℤ) * masked - 123 ≠ 0 := by
    intro h
    exact (by decide : ¬ (244 : ℤ) ∣ 123)
      ⟨(A : ℤ) * masked, by rw [← mul_assoc, sub_eq_zero.mp h]⟩
  have hDvd : M ∣ (244 * (A : ℤ) * masked - 123).natAbs := by
    apply Int.ofNat_dvd_left.mp
    exact Int.modEq_zero_iff_dvd.mp (by simpa only [sub_self] using hRawMod.sub_right 123)
  have hUPos : 0 < U := by dsimp only [U]; positivity
  have hVPos : 0 < V := by dsimp only [V]; positivity
  have hWPos : 0 < W := by dsimp only [W]; positivity
  have hXYZPos : 0 < X * Y * Z :=
    Nat.mul_pos (Nat.mul_pos (maskedFactor_pos keepU hUPos) (maskedFactor_pos keepV hVPos))
      (maskedFactor_pos keepW hWPos)
  have hUB := natAbs_maskedTerm_le keepU hUPos hD
  have hVB := natAbs_maskedTerm_le keepV hVPos hF
  have hWB := natAbs_maskedTerm_le keepW hWPos hJ
  have hAbs : masked.natAbs ≤ 8 * ((X * D) * (Y * F) * (Z * J)) :=
    shape.rootProduct_natAbs_le hUB.1 hVB.1 hWB.1 hUB.2 hVB.2 hWB.2
  calc
    M ≤ (244 * (A : ℤ) * masked - 123).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hNonzero) hDvd
    _ ≤ 244 * A * masked.natAbs + 123 := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast, show (244 : ℤ).natAbs = 244 from rfl,
        show (123 : ℤ).natAbs = 123 from rfl] using
        Int.natAbs_sub_le (244 * (A : ℤ) * masked) 123
    _ ≤ 244 * A * (8 * ((X * D) * (Y * F) * (Z * J))) + 123 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hAbs) _
    _ = 244 * 8 * (A * D * F * J) * (X * Y * Z) + 123 := by ac_rfl
    _ ≤ 244 * 8 * C * (X * Y * Z) + 123 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCap)) _
    _ ≤ (244 * 8 * C + 123) * (X * Y * Z) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hXYZPos) _
    _ < L * (X * Y * Z) := Nat.mul_lt_mul_of_pos_right hCut hXYZPos

private theorem tree_power_lt_of_sorted_mask_bounds {E X Y Z L H : ℕ}
    (hX : X ≤ L) (hY : Y ≤ L * H * X) (hZ : Z ≤ L * H * (X * Y))
    (hFull : E < L * H * (X * Y * Z)) : E < L ^ 8 * H ^ 4 := by
  have hSecond : Y ≤ L ^ 2 * H := calc
    Y ≤ L * H * X := hY
    _ ≤ L * H * L := Nat.mul_le_mul_left _ hX
    _ = _ := by ring
  have hThird : Z ≤ L ^ 4 * H ^ 2 := calc
    Z ≤ L * H * (X * Y) := hZ
    _ ≤ L * H * (L * (L ^ 2 * H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hX hSecond)
    _ = _ := by ring
  calc
    E < L * H * (X * Y * Z) := hFull
    _ ≤ L * H * (L * (L ^ 2 * H) * (L ^ 4 * H ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hX hSecond) hThird)
    _ = _ := by ring

private theorem three_nonseed_tree_eleven_power_lt_of_cut
    (shape : TreeShape) {e a b c j k l A D F J C L : ℕ}
    (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J) (hCap : A * D * F * J ≤ C)
    (hCut : 244 * 8 * C + 123 < L) (hj : j ≤ e) (hk : k ≤ e) (hl : l ≤ e)
    (hRaw : 244 * (A : ℤ) * shape.rootProduct ((2 ^ a * 11 ^ j * D : ℕ) : ℤ)
      ((2 ^ b * 11 ^ k * F : ℕ) : ℤ) ((2 ^ c * 11 ^ l * J : ℕ) : ℤ) = ((11 ^ e : ℕ) : ℤ) + 123) :
    (11 : ℕ) ^ e < L ^ 8 * 2 ^ (4 * (a + b + c)) := by
  let H : ℕ := 2 ^ a * 2 ^ b * 2 ^ c
  have hMask (keepU keepV keepW : Bool) {x : ℕ} (hx : x ≤ e)
      (hU : keepU = false → x ≤ j) (hV : keepV = false → x ≤ k) (hW : keepW = false → x ≤ l) :=
    masked_tree_power_lt shape keepU keepV keepW hD hF hJ hCap hCut hx hU hV hW hRaw
  have hEmpty {x : ℕ} (hx : x ≤ e) (hU : x ≤ j) (hV : x ≤ k) (hW : x ≤ l) :
      (11 : ℕ) ^ x ≤ L := by
    simpa [maskedFactor] using
      (hMask false false false hx (fun _ => hU) (fun _ => hV) (fun _ => hW)).le
  have hPartial (keepU keepV keepW : Bool) {x : ℕ} (hx : x ≤ e)
      (hU : keepU = false → x ≤ j) (hV : keepV = false → x ≤ k) (hW : keepW = false → x ≤ l) :
      (11 : ℕ) ^ x < L * H * (maskedFactor keepU (11 ^ j) *
        maskedFactor keepV (11 ^ k) * maskedFactor keepW (11 ^ l)) := by
    let I : ℕ := maskedFactor keepU (11 ^ j) * maskedFactor keepV (11 ^ k) *
      maskedFactor keepW (11 ^ l)
    change (11 : ℕ) ^ x < L * H * I
    have hBinaryA : maskedFactor keepU (2 ^ a) ≤ 2 ^ a :=
      maskedFactor_le _ (Nat.one_le_pow _ _ (by decide))
    have hBinaryB : maskedFactor keepV (2 ^ b) ≤ 2 ^ b :=
      maskedFactor_le _ (Nat.one_le_pow _ _ (by decide))
    have hBinaryC : maskedFactor keepW (2 ^ c) ≤ 2 ^ c :=
      maskedFactor_le _ (Nat.one_le_pow _ _ (by decide))
    have hBinary :
        maskedFactor keepU (2 ^ a) * maskedFactor keepV (2 ^ b) *
          maskedFactor keepW (2 ^ c) ≤ H :=
      Nat.mul_le_mul (Nat.mul_le_mul hBinaryA hBinaryB) hBinaryC
    calc
      (11 : ℕ) ^ x < L * (maskedFactor keepU (2 ^ a * 11 ^ j) *
        maskedFactor keepV (2 ^ b * 11 ^ k) * maskedFactor keepW (2 ^ c * 11 ^ l)) :=
        hMask keepU keepV keepW hx hU hV hW
      _ = L * (maskedFactor keepU (2 ^ a) * maskedFactor keepV (2 ^ b) *
          maskedFactor keepW (2 ^ c)) * I := by
        simp only [maskedFactor_mul, I]
        ac_rfl
      _ ≤ L * H * I := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBinary)
  have hAll : (11 : ℕ) ^ e < L * H * (11 ^ j * 11 ^ k * 11 ^ l) := by
    simpa [maskedFactor] using hPartial true true true (le_refl e) (by simp) (by simp) (by simp)
  have hOrdered {u v w : ℕ}
      (hU : (11 : ℕ) ^ u ≤ L)
      (hV : (11 : ℕ) ^ v ≤ L * H * 11 ^ u)
      (hW : (11 : ℕ) ^ w ≤ L * H * (11 ^ u * 11 ^ v))
      (hReorder : (11 : ℕ) ^ u * 11 ^ v * 11 ^ w = 11 ^ j * 11 ^ k * 11 ^ l) :
      (11 : ℕ) ^ e < L ^ 8 * H ^ 4 :=
    tree_power_lt_of_sorted_mask_bounds hU hV hW (by rwa [hReorder])
  have hBound : (11 : ℕ) ^ e < L ^ 8 * H ^ 4 := by
    by_cases hjk : j ≤ k
    · by_cases hkl : k ≤ l
      · exact hOrdered (u := j) (v := k) (w := l)
          (hEmpty hj (le_refl j) hjk (hjk.trans hkl))
          (by simpa [maskedFactor] using
            (hPartial true false false hk (by simp) (fun _ => le_refl k) (fun _ => hkl)).le)
          (by simpa [maskedFactor] using
            (hPartial true true false hl (by simp) (by simp) (fun _ => le_refl l)).le)
          rfl
      · by_cases hjl : j ≤ l
        · exact hOrdered (u := j) (v := l) (w := k)
            (hEmpty hj (le_refl j) hjk hjl)
            (by simpa [maskedFactor] using
              (hPartial true false false hl (by simp) (fun _ => by omega) (fun _ => le_refl l)).le)
            (by simpa [maskedFactor] using
              (hPartial true false true hk (by simp) (fun _ => le_refl k) (by simp)).le)
            (by ac_rfl)
        · exact hOrdered (u := l) (v := j) (w := k)
            (hEmpty hl (by omega) (by omega) (le_refl l))
            (by simpa [maskedFactor] using
              (hPartial false false true hj (fun _ => le_refl j) (fun _ => hjk) (by simp)).le)
            (by simpa [maskedFactor, mul_comm] using
              (hPartial true false true hk (by simp) (fun _ => le_refl k) (by simp)).le)
            (by ac_rfl)
    · by_cases hjl : j ≤ l
      · exact hOrdered (u := k) (v := j) (w := l)
          (hEmpty hk (by omega) (le_refl k) (by omega))
          (by simpa [maskedFactor] using
            (hPartial false true false hj (fun _ => le_refl j) (by simp) (fun _ => hjl)).le)
          (by simpa [maskedFactor, mul_comm] using
            (hPartial true true false hl (by simp) (by simp) (fun _ => le_refl l)).le)
          (by ac_rfl)
      · by_cases hkl : k ≤ l
        · exact hOrdered (u := k) (v := l) (w := j)
            (hEmpty hk (by omega) (le_refl k) hkl)
            (by simpa [maskedFactor] using
              (hPartial false true false hl (fun _ => by omega) (by simp) (fun _ => le_refl l)).le)
            (by simpa [maskedFactor] using
              (hPartial false true true hj (fun _ => le_refl j) (by simp) (by simp)).le)
            (by ac_rfl)
        · exact hOrdered (u := l) (v := k) (w := j)
            (hEmpty hl (by omega) (by omega) (le_refl l))
            (by simpa [maskedFactor] using
              (hPartial false false true hk (fun _ => by omega) (fun _ => le_refl k) (by simp)).le)
            (by simpa [maskedFactor, mul_comm] using
              (hPartial false true true hj (fun _ => le_refl j) (by simp) (by simp)).le)
            (by ac_rfl)
  calc
    (11 : ℕ) ^ e < L ^ 8 * H ^ 4 := hBound
    _ = L ^ 8 * 2 ^ (4 * (a + b + c)) := by
      dsimp only [H]
      rw [← pow_add, ← pow_add, ← pow_mul, Nat.mul_comm (a + b + c) 4]

private theorem tree_eleven_coefficient_cut : 244 * 8 * (10 : ℕ) ^ 508 + 123 < 11 ^ 491 := by
  decide +kernel

/-- The eleven seed bound for each nonseed supplier tree. -/
theorem three_nonseed_tree_eleven_power_lt
    (shape : TreeShape) {e a b c j k l A D F J : ℕ}
    (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J) (hCap : A * D * F * J ≤ 10 ^ 508)
    (hj : j ≤ e) (hk : k ≤ e) (hl : l ≤ e)
    (hRaw : 244 * (A : ℤ) * shape.rootProduct ((2 ^ a * 11 ^ j * D : ℕ) : ℤ)
      ((2 ^ b * 11 ^ k * F : ℕ) : ℤ) ((2 ^ c * 11 ^ l * J : ℕ) : ℤ) = ((11 ^ e : ℕ) : ℤ) + 123) :
    (11 : ℕ) ^ e < 11 ^ 3928 * 2 ^ (4 * (a + b + c)) := by
  simpa only [← pow_mul (11 : ℕ) 491 8, show 491 * 8 = 3928 by decide] using
    three_nonseed_tree_eleven_power_lt_of_cut shape hD hF hJ hCap tree_eleven_coefficient_cut hj hk hl hRaw

#print axioms three_nonseed_tree_eleven_power_lt

end OMA.Erdos1052Z11NineThreeNonseedTreeElevenPower
