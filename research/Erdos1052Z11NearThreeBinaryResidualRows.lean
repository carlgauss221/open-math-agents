import Erdos1052Z11NearEighteenThreeBinaryCoverage
import Erdos1052Z11NearSophieWitnessTable
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearThreeBinaryResidualRows

open OMA.Erdos1052Z11NearEighteenThreeBinaryCoverage (binarySurvivorIndices binarySurvivorTree)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open private witnessBatches batches_checked from Erdos1052Z11NearSophieWitnessTable

set_option maxRecDepth 24000
set_option maxHeartbeats 0

/-- Small divisors of the normalized binary seed, indexed by the half-exponent. -/
def smallDivisorRows : List (ℕ × ℕ) := [
  (14411, 691729), (16811, 134489), (16993, 407833),
  (17401, 68708196521), (17497, 15817289), (19603, 470473),
  (20123, 3859430417), (20681, 165449), (20921, 3179993),
  (21211, 1866569), (22153, 229712077633), (24371, 779873),
  (25057, 10022801), (27017, 20924342297), (27299, 689245153),
  (29201, 28266569), (29339, 234713), (29633, 21335761),
  (29683, 322713577), (29753, 73549417), (32579, 781897),
  (33073, 113506537), (33857, 13001089), (34361, 4945784897),
  (34841, 5295833), (35963, 2109445729), (37561, 2704393),
  (37889, 29098753), (38891, 51336121), (39241, 1315490483689),
  (40283, 3490119121), (41011, 38386297), (41131, 2130256753),
  (41299, 134381329337), (41513, 14280473), (42337, 475190489),
  (42937, 3778457), (43457, 1867288188481), (43777, 700433),
  (44651, 18574817), (46051, 6974305506829), (46099, 447713489),
  (46337, 32305044313), (47057, 107666417), (48449, 256425053321),
  (48563, 51241735081), (48673, 778769), (52361, 1252636810769),
  (52363, 3366301233593)
]

/-- The prior checked successor witness for the other block at each remaining index. -/
def residualSuccessorRows : List (ℕ × Bool × ℕ) := [
  (14401, true, 23), (14657, true, 23), (14699, true, 7),
  (15497, false, 241), (15641, false, 241), (15739, true, 73),
  (16033, false, 1153), (16481, false, 193), (17683, true, 73),
  (20563, true, 73), (21577, false, 433), (21601, true, 67),
  (21713, false, 97), (21817, false, 1297), (21841, false, 577),
  (22291, true, 73), (22643, true, 7), (23297, false, 419329),
  (24049, true, 59), (25097, false, 241), (25793, false, 129793),
  (25873, false, 577), (26041, false, 433), (26177, true, 223),
  (27961, false, 433), (28657, true, 23), (29179, true, 262657),
  (30859, true, 73), (31321, false, 1297), (31337, false, 241),
  (31393, true, 70691449), (31721, false, 241), (32843, true, 7),
  (33161, false, 241), (33211, true, 487), (34171, true, 73),
  (34819, true, 73), (34939, true, 2593), (35603, true, 7),
  (35993, false, 241), (36299, true, 7), (36353, true, 5801),
  (36697, false, 433), (37619, true, 7), (37993, false, 433),
  (38281, false, 433), (38737, false, 209924353), (40609, true, 67),
  (40961, true, 1637), (42131, true, 7), (42257, false, 97),
  (42379, true, 73), (42499, true, 2593), (43003, true, 262657),
  (44257, false, 1153), (45433, false, 817777), (48073, false, 433),
  (49193, false, 241), (52673, true, 23), (53161, false, 433),
  (54193, false, 577), (54721, false, 282617857)
]

private def binaryPowerMod (q k : ℕ) : ℕ :=
  if k = 0 then 1 % q else
    let r := binaryPowerMod q (k / 2)
    (r * r * (if k % 2 = 0 then 1 else 2)) % q
termination_by k
decreasing_by omega

private theorem binary_power_mod_sound (q k : ℕ) :
    binaryPowerMod q k ≡ (2 : ℕ) ^ k [MOD q] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [binaryPowerMod]
    split
    · rename_i hZero
      rw [hZero, pow_zero]
      exact Nat.mod_modEq 1 q
    · rename_i hNonzero
      let r := binaryPowerMod q (k / 2)
      have hr : r ≡ (2 : ℕ) ^ (k / 2) [MOD q] := ih _ (by omega)
      have hStep : (2 : ℕ) ^ (k % 2) = if k % 2 = 0 then 1 else 2 := by
        have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hk with hk | hk <;> simp [hk]
      rw [← hStep]
      exact (Nat.mod_modEq _ _).trans (by
        convert (hr.mul hr).mul_right ((2 : ℕ) ^ (k % 2)) using 1
        rw [← pow_add, ← pow_add]
        congr 1
        omega)

private def smallDivisorCheck (row : ℕ × ℕ) : Bool :=
  let q := 5 * row.2
  decide (1 < row.2 ∧ row.2 < 25364273089539473407 ∧
    (binaryPowerMod q (2 * row.1) + 1) % q = 0)

private theorem small_divisor_rows_checked : smallDivisorRows.all smallDivisorCheck = true := by
  decide +kernel

theorem small_binary_divisor_of_mem {s d : ℕ} (h : (s, d) ∈ smallDivisorRows) :
    1 < d ∧ d < 25364273089539473407 ∧ d ∣ ((2 : ℕ) ^ (2 * s) + 1) / 5 := by
  have hChecked := List.all_eq_true.mp small_divisor_rows_checked (s, d) h
  change decide (1 < d ∧ d < 25364273089539473407 ∧
    (binaryPowerMod (5 * d) (2 * s) + 1) % (5 * d) = 0) = true at hChecked
  obtain ⟨hLo, hHi, hZero⟩ := of_decide_eq_true hChecked
  have hModEq : (2 : ℕ) ^ (2 * s) + 1 ≡ 0 [MOD 5 * d] :=
    ((binary_power_mod_sound (5 * d) (2 * s)).add_right 1).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr hZero))
  obtain ⟨k, hk⟩ := Nat.modEq_zero_iff_dvd.mp hModEq
  refine ⟨hLo, hHi, k, ?_⟩
  rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]

private theorem residual_rows_in_prior :
    residualSuccessorRows.all (fun row => witnessBatches.any (·.contains row)) = true := by
  decide +kernel

theorem residual_successor_check_of_mem {s p : ℕ} {sign : Bool}
    (h : (s, sign, p) ∈ residualSuccessorRows) : sophieSuccessorRowCheck s sign p = true := by
  obtain ⟨batch, hBatch, hContains⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp residual_rows_in_prior (s, sign, p) h)
  exact List.all_eq_true.mp (List.all_eq_true.mp batches_checked batch hBatch) (s, sign, p)
    (List.contains_iff_mem.mp hContains)

private theorem covers_binary_survivors : binarySurvivorTree.toList.all (fun s =>
    smallDivisorRows.any (fun row => row.1 == s) ||
      residualSuccessorRows.any (fun row => row.1 == s)) = true := by
  decide +kernel

theorem small_divisor_or_residual_successor_of_mem {s : ℕ} (h : s ∈ binarySurvivorIndices) :
    (∃ d, (s, d) ∈ smallDivisorRows) ∨ ∃ sign p, (s, sign, p) ∈ residualSuccessorRows := by
  have hList : s ∈ binarySurvivorTree.toList := List.mem_toFinset.mp h
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp covers_binary_survivors s hList) with hSmall | hRow
  · obtain ⟨⟨j, d⟩, hMem, hEq⟩ := List.any_eq_true.mp hSmall
    have hs : j = s := beq_iff_eq.mp hEq
    exact Or.inl ⟨d, hs ▸ hMem⟩
  · obtain ⟨⟨j, sign, p⟩, hMem, hEq⟩ := List.any_eq_true.mp hRow
    have hs : j = s := beq_iff_eq.mp hEq
    exact Or.inr ⟨sign, p, hs ▸ hMem⟩

#print axioms small_binary_divisor_of_mem
#print axioms residual_successor_check_of_mem
#print axioms small_divisor_or_residual_successor_of_mem

end OMA.Erdos1052Z11NearThreeBinaryResidualRows
