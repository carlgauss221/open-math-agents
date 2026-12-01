import Erdos1052Z11ElevenSeedCompositenessThrough10179Data
import Erdos1052Z11SingleExteriorGapData
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeNonseedNewElevenSuccessorRows

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179 (normalizedElevenSeed)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts core_products_eq)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

/-- The new eleven half-indices with a small divisor of the normalized seed's successor. -/
def farThreeNonseedNewElevenSuccessorRows : List (ℕ × ℕ) := [
    (5099, 53), (5101, 29), (5153, 73), (5171, 29), (5179, 293),
    (5189, 47), (5209, 103), (5227, 29), (5233, 1733), (5279, 719),
    (5297, 29), (5303, 12404677), (5309, 8677261), (5333, 53), (5399, 59141),
    (5431, 584099), (5519, 983791), (5521, 29), (5557, 47), (5639, 521),
    (5641, 2568331), (5657, 73), (5701, 233), (5711, 1493), (5737, 64333),
    (5801, 29), (5821, 103), (5851, 137), (5857, 29), (5903, 5407),
    (5927, 29), (6011, 29), (6029, 367), (6043, 90847), (6053, 29),
    (6067, 29), (6073, 149), (6133, 433), (6151, 29), (6163, 15667),
    (6203, 8714789), (6263, 29), (6287, 304151), (6337, 11789), (6361, 29),
    (6379, 2777), (6389, 29), (6397, 233), (6427, 203911), (6451, 53),
    (6491, 6389), (6529, 29), (6551, 587), (6553, 167), (6581, 53),
    (6599, 29), (6607, 53), (6637, 103), (6689, 55873799), (6691, 6491),
    (6733, 51899), (6763, 53), (6791, 21817), (6793, 17713), (6803, 137),
    (6823, 29), (6869, 803939), (6883, 19717), (6907, 29), (6911, 347),
    (6917, 73), (6947, 75337), (6967, 1055863), (6971, 53), (6983, 47),
    (6991, 29), (7019, 29), (7039, 4057), (7127, 53), (7159, 29),
    (7187, 29), (7207, 32297), (7213, 47), (7247, 29129), (7283, 53),
    (7309, 53), (7321, 433), (7349, 73), (7351, 47), (7369, 29),
    (7411, 29), (7451, 1231), (7487, 317), (7541, 139), (7559, 3389),
    (7583, 5807), (7603, 347), (7723, 587), (7727, 1319), (7759, 103),
    (7789, 29), (7793, 19855993), (7877, 1259), (7883, 1140493), (7901, 29),
    (7907, 53), (7919, 37919807), (7949, 47), (7963, 103), (8053, 3517),
    (8089, 53), (8093, 139), (8111, 29), (8123, 15122143), (8179, 47),
    (8219, 53), (8221, 152389), (8231, 137), (8237, 29), (8269, 103),
    (8293, 29), (8317, 47), (8329, 14437), (8369, 139), (8377, 29),
    (8387, 5087), (8419, 29), (8447, 29), (8461, 29), (8513, 159769),
    (8521, 58391), (8597, 929), (8629, 29), (8693, 20154089), (8699, 29),
    (8707, 137), (8747, 17509), (8753, 73), (8779, 103), (8783, 29),
    (8821, 263), (8831, 1283), (8861, 73), (8863, 4523), (8923, 29),
    (8951, 29), (8969, 73), (9049, 29), (9059, 139), (9103, 53),
    (9127, 7621), (9133, 29), (9161, 29), (9181, 53), (9203, 29),
    (9241, 3053629), (9311, 53), (9343, 29), (9377, 145193), (9391, 103),
    (9403, 149), (9431, 26501)]

private def SuccessorRowCheck (row : ℕ × ℕ) : Prop :=
  2 * row.1 < 2 ^ 15 ∧ 1 < row.2 ∧ row.2 < 10 ^ 8 ∧
    (squarePower (122 * row.2) 11 15 (2 * row.1) + 123) % (122 * row.2) = 0 ∧
    ∀ b ∈ partners, row.2.Coprime (22 * (coreProducts b).2)

private instance (row : ℕ × ℕ) : Decidable (SuccessorRowCheck row) := by
  unfold SuccessorRowCheck
  infer_instance

private theorem successor_rows_checked :
    farThreeNonseedNewElevenSuccessorRows.all (fun row => decide (SuccessorRowCheck row)) = true := by
  decide +kernel

theorem far_three_nonseed_new_eleven_successor_rows_length :
    farThreeNonseedNewElevenSuccessorRows.length = 162 := by
  decide +kernel

/-- Each row certifies a forbidden successor divisor for either far core. -/
theorem far_three_nonseed_new_eleven_successor_valid {b t d : ℕ} (hb : b ∈ partners)
    (hRow : (t, d) ∈ farThreeNonseedNewElevenSuccessorRows) :
    1 < d ∧ d < 25364273089539473407 ∧
      d.Coprime (22 * ∏ p ∈ coreWith2179742219647188991 b, p) ∧
      d ∣ normalizedElevenSeed t + 1 := by
  obtain ⟨hBits, hd, hdHi, hRem, hCoprime⟩ : SuccessorRowCheck (t, d) :=
    of_decide_eq_true (List.all_eq_true.mp successor_rows_checked (t, d) hRow)
  refine ⟨hd, hdHi.trans (by decide), ?_, ?_⟩
  · simpa only [core_products_eq hb] using hCoprime b hb
  · have hPow := squarePower_modEq (122 * d) 11 15 (2 * t) hBits
    have hZero : squarePower (122 * d) 11 15 (2 * t) + 123 ≡ 0 [MOD (122 * d)] := by
      simpa only [Nat.ModEq, Nat.zero_mod] using hRem
    have hDvd := Nat.modEq_zero_iff_dvd.mp
      ((hPow.add (Nat.ModEq.refl (123 : ℕ))).symm.trans hZero)
    rw [show (11 : ℕ) ^ (2 * t) + 123 = (1 + 11 ^ (2 * t)) + 122 by omega] at hDvd
    simpa only [normalizedElevenSeed, Nat.add_div_right _ (by decide : 0 < (122 : ℕ))] using
      Nat.dvd_div_of_mul_dvd hDvd

#print axioms far_three_nonseed_new_eleven_successor_rows_length
#print axioms far_three_nonseed_new_eleven_successor_valid

end OMA.Erdos1052Z11FarThreeNonseedNewElevenSuccessorRows
