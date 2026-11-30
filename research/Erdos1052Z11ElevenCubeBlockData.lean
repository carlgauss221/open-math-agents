import Erdos1052Z11NearElevenBlocks
import Erdos1052Z11ElevenSeedQuotientChain
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenCubeBlockData

open OMA.Erdos1052Z11NearElevenBlocks (NearElevenBlocks)
open private seedAt seed_quotient_step_of_floor from Erdos1052Z11ElevenSeedQuotientChain

set_option exponentiation.threshold 512

private theorem seed_quotient_le {x y v : ℕ} (hxy : x ≤ y)
    (hFactor : seedAt y = seedAt x * v) : v ≤ 11 ^ (2 * y - 2 * x) := by
  have hExp : 2 * x + (2 * y - 2 * x) = 2 * y := by omega
  have hPos : 0 < seedAt x := by
    unfold seedAt
    exact Nat.add_pos_left Nat.zero_lt_one _
  refine Nat.le_of_mul_le_mul_left ?_ hPos
  rw [← hFactor]
  unfold seedAt
  rw [Nat.add_mul, Nat.one_mul, ← pow_add, hExp]
  exact Nat.add_le_add_right (Nat.pow_pos (by decide : 0 < (11 : ℕ))) _

private theorem seed_modEq_one {x : ℕ} (hx : 191 ≤ x) :
    Nat.ModEq (11 ^ 382) (seedAt x) 1 := by
  have hDvd : (11 : ℕ) ^ 382 ∣ 11 ^ (2 * x) := Nat.pow_dvd_pow _ (by omega)
  have hZero := Nat.modEq_zero_iff_dvd.mpr hDvd
  simpa only [seedAt, Nat.add_zero] using (Nat.ModEq.refl 1).add hZero

private theorem seed_quotient_modEq_one {x y v : ℕ} (hx : 191 ≤ x) (hy : 191 ≤ y)
    (hFactor : seedAt y = seedAt x * v) : Nat.ModEq (11 ^ 382) v 1 := by
  have hProduct : Nat.ModEq (11 ^ 382) (seedAt x * v) v := by
    simpa only [Nat.one_mul] using (seed_modEq_one hx).mul_right v
  exact hProduct.symm.trans (hFactor ▸ seed_modEq_one hy)

/-- Three successive quotients give the eleven blocks at a cubed odd index. -/
theorem eleven_cube_block_data_of_odd {q : ℕ} (hqOdd : Odd q) (hqLo : 191 ≤ q) :
    Nonempty (NearElevenBlocks (2 * q ^ 3)) := by
  have hFloor : 122 * (10 : ℕ) ^ 266 < 11 ^ 382 := by decide +kernel
  have hqPos : 0 < q := by omega
  have hqSquarePos : 0 < q ^ 2 := Nat.pow_pos hqPos
  have hqSquare : q ≤ q ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hqPos
  have hqCube : 2 * q ^ 2 ≤ q ^ 3 := by
    rw [pow_succ q 2, Nat.mul_comm 2 (q ^ 2)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hqSquareCount : 751 ≤ 2 * q ^ 2 :=
    (by decide : 751 ≤ 2 * (191 : ℕ) ^ 2).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqLo 2))
  obtain ⟨a, haLo, haRaw⟩ :=
    seed_quotient_step_of_floor (a := 1) (by decide) hqOdd (by decide) hqLo hFloor
  obtain ⟨b, hbLo, hbRaw⟩ :=
    seed_quotient_step_of_floor (a := q) hqPos hqOdd (by decide) hqLo hFloor
  obtain ⟨c, hcLo, hcRaw⟩ :=
    seed_quotient_step_of_floor (a := q ^ 2) hqSquarePos hqOdd (by decide) hqLo hFloor
  have ha : seedAt q = seedAt 1 * a := by simpa only [Nat.one_mul] using haRaw
  have haNorm : seedAt q = 122 * a := by simpa only [show seedAt 1 = 122 by decide] using ha
  have hb : seedAt (q ^ 2) = seedAt q * b := by simpa only [pow_two] using hbRaw
  have hc : seedAt (q ^ 3) = seedAt (q ^ 2) * c := by simpa only [pow_succ q 2] using hcRaw
  have hProduct : seedAt (q ^ 3) = 122 * (a * b * c) := by
    rw [hc, hb, haNorm]
    ac_rfl
  have haHi : a ≤ 11 ^ (2 * q ^ 3 - 751) :=
    (seed_quotient_le (by omega : 1 ≤ q) ha).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hbHi : b ≤ 11 ^ (2 * q ^ 3 - 751) :=
    (seed_quotient_le hqSquare hb).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hcHi : c ≤ 11 ^ (2 * q ^ 3 - 751) :=
    (seed_quotient_le (by omega : q ^ 2 ≤ q ^ 3) hc).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨{ a := a, b := b, c := c, prod_eq := ?_, large := ?_, bound := ?_, residue := ?_ }⟩
  · change [a,b,c].prod = seedAt (q ^ 3) / 122
    rw [hProduct, Nat.mul_div_cancel_left _ (by decide : 0 < 122)]
    simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc]
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact haLo
    · exact hbLo
    · exact hcLo
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact haHi
    · exact hbHi
    · exact hcHi
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨122, 1, by decide, by decide, by decide, by decide, haNorm ▸ seed_modEq_one hqLo⟩
    · exact ⟨1, 1, by decide, by decide, by decide, by decide, by
        simpa only [Nat.one_mul] using seed_quotient_modEq_one hqLo (hqLo.trans hqSquare) hb⟩
    · exact ⟨1, 1, by decide, by decide, by decide, by decide, by
        simpa only [Nat.one_mul] using
          seed_quotient_modEq_one (hqLo.trans hqSquare) (by omega : 191 ≤ q ^ 3) hc⟩

theorem eleven_cube_block_data {q : ℕ} (hq : q = 191 ∨ q = 193) :
    Nonempty (NearElevenBlocks (2 * q ^ 3)) :=
  eleven_cube_block_data_of_odd (Nat.odd_iff.mpr (by omega)) (by omega)

#print axioms eleven_cube_block_data_of_odd
#print axioms eleven_cube_block_data

end OMA.Erdos1052Z11ElevenCubeBlockData
