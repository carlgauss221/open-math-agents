import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11NestedSophieDivisibility

namespace OMA.Erdos1052Z11FourSophieBinaryBlocks

open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2600

private theorem base_block_cut : 5 * (10 : ℕ) ^ 751 < 2 ^ 2502 := by
  decide +kernel

private theorem sophie_pair_bounds {s : ℕ} (hs : 3 ≤ s) :
    2 ^ (s - 1) ≤ 2 ^ s + 1 - 2 ^ ((s + 1) / 2) ∧
    2 ^ (s - 1) ≤ 2 ^ s + 1 + 2 ^ ((s + 1) / 2) ∧
    2 ^ s + 1 - 2 ^ ((s + 1) / 2) ≤ 2 ^ (s + 1) ∧
    2 ^ s + 1 + 2 ^ ((s + 1) / 2) ≤ 2 ^ (s + 1) := by
  let R := (2 : ℕ) ^ ((s + 1) / 2)
  have hR : R ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hCenter : (2 : ℕ) ^ s = 2 ^ (s - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hMinusLo : 2 ^ (s - 1) ≤ 2 ^ s + 1 - R := by
    apply Nat.le_sub_of_add_le
    rw [hCenter]
    omega
  have hPlusHi : 2 ^ s + 1 + R ≤ 2 ^ (s + 1) := by
    rw [pow_succ (2 : ℕ) s, hCenter]
    have hPositive : 0 < (2 : ℕ) ^ (s - 1) := Nat.pow_pos Nat.zero_lt_two
    omega
  exact ⟨hMinusLo, hMinusLo.trans ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)),
    (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans hPlusHi), hPlusHi⟩

private theorem sophie_product {s : ℕ} (hsOdd : Odd s) :
    (2 : ℕ) ^ (2 * s) + 1 =
      (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) * (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) := by
  let C := (2 : ℕ) ^ s + 1
  let R := (2 : ℕ) ^ ((s + 1) / 2)
  let F := C - R
  let G := C + R
  have hsMod := Nat.odd_iff.mp hsOdd
  have hR : R ≤ C :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : (s + 1) / 2 ≤ s)).trans
      (Nat.le_add_right _ _)
  have hF : F + R = C := Nat.sub_add_cancel hR
  have hRadSq : R ^ 2 = 2 ^ s * 2 := by
    dsimp only [R]
    rw [← pow_mul, show (s + 1) / 2 * 2 = s + 1 by omega, pow_succ]
  have hExpand : F * G + R ^ 2 = C ^ 2 := by
    change F * (C + R) + R ^ 2 = C ^ 2
    rw [← hF]
    ring
  have hSeed : ((2 : ℕ) ^ (2 * s) + 1) + R ^ 2 = C ^ 2 := by
    rw [hRadSq, Nat.mul_comm 2 s, pow_mul]
    dsimp only [C]
    ring
  exact Nat.add_right_cancel (hSeed.trans hExpand.symm)

private theorem nested_factor_quotient_bounds {p q F H d : ℕ}
    (hpLo : 2503 ≤ p) (hqLo : 2503 ≤ q)
    (hFHi : F ≤ 2 ^ (p + 1)) (hHLo : 2 ^ (p * q - 1) ≤ H)
    (hEq : H = F * d) :
    10 ^ 751 < d ∧ 2 ^ (p * q - p - 2) ≤ d := by
  have hTriple : p * 3 ≤ p * q := Nat.mul_le_mul_left p (by omega)
  have hExp : (p + 1) + (p * q - p - 2) = p * q - 1 := by omega
  have hLower : (2 : ℕ) ^ (p + 1) * 2 ^ (p * q - p - 2) ≤ F * d := by
    rw [← pow_add, hExp, ← hEq]
    exact hHLo
  have hSize : (2 : ℕ) ^ (p * q - p - 2) ≤ d :=
    Nat.le_of_mul_le_mul_left (hLower.trans (Nat.mul_le_mul_right d hFHi))
      (Nat.pow_pos Nat.zero_lt_two)
  have hCut : (10 : ℕ) ^ 751 < 2 ^ 2502 :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < (5 : ℕ))).trans_lt base_block_cut
  have hCutLe : (2 : ℕ) ^ 2502 ≤ 2 ^ (p * q - p - 2) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact ⟨hCut.trans_le (hCutLe.trans hSize), hSize⟩

private theorem binary_seed_four_sophie_blocks_with_sizes_of_divisibility {p q : ℕ}
    (hpOdd : Odd p) (hqOdd : Odd q) (hpLo : 2503 ≤ p) (hqLo : 2503 ≤ q)
    (hNested :
      let pm := (2 : ℕ) ^ p + 1 - 2 ^ ((p + 1) / 2)
      let pp := (2 : ℕ) ^ p + 1 + 2 ^ ((p + 1) / 2)
      let qm := (2 : ℕ) ^ (p * q) + 1 - 2 ^ ((p * q + 1) / 2)
      let qp := (2 : ℕ) ^ (p * q) + 1 + 2 ^ ((p * q + 1) / 2)
      (pm ∣ qm ∧ pp ∣ qp) ∨ (pm ∣ qp ∧ pp ∣ qm)) :
    ∃ A B C D : ℕ, A * B = (2 ^ (2 * p) + 1) / 5 ∧
      (A * B) * (C * D) = (2 ^ (2 * (p * q)) + 1) / 5 ∧
      10 ^ 751 < A ∧ 10 ^ 751 < B ∧ 10 ^ 751 < C ∧ 10 ^ 751 < D ∧
      2 ^ (p * q - p - 2) ≤ C ∧ 2 ^ (p * q - p - 2) ≤ D := by
  let pm := (2 : ℕ) ^ p + 1 - 2 ^ ((p + 1) / 2)
  let pp := (2 : ℕ) ^ p + 1 + 2 ^ ((p + 1) / 2)
  let qm := (2 : ℕ) ^ (p * q) + 1 - 2 ^ ((p * q + 1) / 2)
  let qp := (2 : ℕ) ^ (p * q) + 1 + 2 ^ ((p * q + 1) / 2)
  change (pm ∣ qm ∧ pp ∣ qp) ∨ (pm ∣ qp ∧ pp ∣ qm) at hNested
  obtain ⟨A, B, hBase, hALo, hBLo, _, _, _, _⟩ :=
    normalized_sophie_binary_blocks hpOdd hpLo
  have hCut : 5 * (10 : ℕ) ^ 751 < 2 ^ (p - 1) :=
    base_block_cut.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hABig := Nat.lt_of_mul_lt_mul_left (hCut.trans_le hALo)
  have hBBig := Nat.lt_of_mul_lt_mul_left (hCut.trans_le hBLo)
  have hpqLo : 3 ≤ p * q := (by omega : 3 ≤ p).trans
    (Nat.le_mul_of_pos_right p (by omega))
  obtain ⟨_, _, hpMinus, hpPlus⟩ := sophie_pair_bounds (show 3 ≤ p by omega)
  obtain ⟨hqMinus, hqPlus, _, _⟩ := sophie_pair_bounds hpqLo
  obtain ⟨C, D, hPair, hCBig, hDBig, hCSize, hDSize⟩ :
      ∃ C D, qm * qp = (pm * pp) * (C * D) ∧ 10 ^ 751 < C ∧ 10 ^ 751 < D ∧
        2 ^ (p * q - p - 2) ≤ C ∧ 2 ^ (p * q - p - 2) ≤ D := by
    rcases hNested with ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ | ⟨⟨C, hC⟩, ⟨D, hD⟩⟩
    · obtain ⟨hCBig, hCSize⟩ := nested_factor_quotient_bounds hpLo hqLo hpMinus hqMinus hC
      obtain ⟨hDBig, hDSize⟩ := nested_factor_quotient_bounds hpLo hqLo hpPlus hqPlus hD
      refine ⟨C, D, ?_, hCBig, hDBig, hCSize, hDSize⟩
      rw [hC, hD]
      ac_rfl
    · obtain ⟨hCBig, hCSize⟩ := nested_factor_quotient_bounds hpLo hqLo hpMinus hqPlus hC
      obtain ⟨hDBig, hDSize⟩ := nested_factor_quotient_bounds hpLo hqLo hpPlus hqMinus hD
      refine ⟨C, D, ?_, hCBig, hDBig, hCSize, hDSize⟩
      rw [hC, hD]
      ac_rfl
  have hpMod := Nat.odd_iff.mp hpOdd
  have hFive : 5 ∣ 2 ^ (2 * p) + 1 := five_dvd_binary_seed (by omega)
  have hRawBase : pm * pp = 5 * (A * B) := calc
    _ = 2 ^ (2 * p) + 1 := (sophie_product hpOdd).symm
    _ = 5 * ((2 ^ (2 * p) + 1) / 5) := (Nat.mul_div_cancel' hFive).symm
    _ = _ := by rw [hBase]
  have hFull : 2 ^ (2 * (p * q)) + 1 = 5 * ((A * B) * (C * D)) := calc
    _ = qm * qp := sophie_product (hpOdd.mul hqOdd)
    _ = (pm * pp) * (C * D) := hPair
    _ = _ := by rw [hRawBase, Nat.mul_assoc]
  have hNormalized : (A * B) * (C * D) = (2 ^ (2 * (p * q)) + 1) / 5 := by
    rw [hFull, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
  exact ⟨A, B, C, D, hBase.symm, hNormalized, hABig, hBBig, hCBig, hDBig, hCSize, hDSize⟩

/-- The four Sophie blocks retain the normalized base product. Each of the
other two blocks also satisfies the lower bound from the nested quotient. -/
theorem binary_seed_four_sophie_blocks_with_sizes {p q : ℕ}
    (hpOdd : Odd p) (hqOdd : Odd q) (hpLo : 2503 ≤ p) (hqLo : 2503 ≤ q) :
    ∃ A B C D : ℕ, A * B = (2 ^ (2 * p) + 1) / 5 ∧
      (A * B) * (C * D) = (2 ^ (2 * (p * q)) + 1) / 5 ∧
      10 ^ 751 < A ∧ 10 ^ 751 < B ∧ 10 ^ 751 < C ∧ 10 ^ 751 < D ∧
      2 ^ (p * q - p - 2) ≤ C ∧ 2 ^ (p * q - p - 2) ≤ D :=
  binary_seed_four_sophie_blocks_with_sizes_of_divisibility hpOdd hqOdd hpLo hqLo
    (OMA.Erdos1052Z11NestedSophieDivisibility.nested_sophie_divisibility hpOdd hqOdd)

/-- A product of two large odd indices gives four large normalized binary blocks. -/
theorem binary_seed_four_sophie_blocks {p q : ℕ}
    (hpOdd : Odd p) (hqOdd : Odd q) (hpLo : 2503 ≤ p) (hqLo : 2503 ≤ q) :
    ∃ D : List ℕ, D.length = 4 ∧ D.prod = (2 ^ (2 * (p * q)) + 1) / 5 ∧
      ∀ d ∈ D, 10 ^ 751 < d := by
  obtain ⟨A, B, C, D, _, hProd, hABig, hBBig, hCBig, hDBig, _, _⟩ :=
    binary_seed_four_sophie_blocks_with_sizes hpOdd hqOdd hpLo hqLo
  refine ⟨[A, B, C, D], rfl, ?_, ?_⟩
  · simpa only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc] using hProd
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hABig
    · exact hBBig
    · exact hCBig
    · exact hDBig

end OMA.Erdos1052Z11FourSophieBinaryBlocks
