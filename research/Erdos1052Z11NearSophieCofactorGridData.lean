import Erdos1052Z11SophieBinaryCofactorResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSophieCofactorGrid

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 7300

open private blockBase digitsGood digit_of_check residue_of_digit from
  Erdos1052Z11SophieBinaryCofactorResidues

private theorem residue_of_check {F j : ℕ} (h : digitsGood 104 (F % blockBase ^ 104) = true)
    (hjLo : 1 ≤ j) (hjHi : j ≤ 104) :
    F % 11 ^ (8 * j) + 5 * 11 ^ (8 * (j - 1)) < 11 ^ (8 * j) := by
  have hRow := residue_of_digit (digit_of_check h (show j - 1 < 104 by omega))
  rw [Nat.sub_add_cancel hjLo, Nat.mod_mod_of_dvd F (pow_dvd_pow blockBase hjHi)] at hRow
  simpa only [blockBase, ← pow_mul] using hRow

private def validAtIndex (i : ℕ) : Bool :=
  let s := 2851 + 2 * i
  let minus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % blockBase ^ 104
  let plus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % blockBase ^ 104
  digitsGood 104 minus && digitsGood 104 plus

private def checkChunk (start count : ℕ) : Bool :=
  (List.range count).all fun i => validAtIndex (start + i)

private theorem check_chunk_at {start count i : ℕ} (h : checkChunk start count = true)
    (hi : i < count) : validAtIndex (start + i) = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

end OMA.Erdos1052Z11NearSophieCofactorGrid
