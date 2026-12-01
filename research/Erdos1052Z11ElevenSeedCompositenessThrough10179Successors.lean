import Erdos1052Z11ElevenSeedCompositenessThrough10179Data
import Erdos1052Z11SingleExteriorGapData
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts core_products_eq)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private def SuccessorRowCheck (row : ℕ × ℕ) : Prop :=
  1 < row.2 ∧ row.2 < 10 ^ 8 ∧
    (squarePower (122 * row.2) 11 14 (2 * row.1) + 123) % (122 * row.2) = 0 ∧
    ∀ b ∈ partners, row.2.Coprime (22 * (coreProducts b).2)

private instance (row : ℕ × ℕ) : Decidable (SuccessorRowCheck row) := by
  unfold SuccessorRowCheck
  infer_instance

private theorem successor_rows_checked :
    elevenSuccessorRowsThrough10179.all (fun row => decide (SuccessorRowCheck row)) = true := by
  decide +kernel

/-- Each checked row gives a small successor divisor coprime to either core and to 22. -/
theorem eleven_successor_row_valid {b t d : ℕ} (hb : b ∈ partners)
    (ht : 2 * t ≤ 10179) (hRow : (t, d) ∈ elevenSuccessorRowsThrough10179) :
    1 < d ∧ d < 10 ^ 8 ∧ d.Coprime (22 * ∏ p ∈ coreWith2179742219647188991 b, p) ∧
      d ∣ normalizedElevenSeed t + 1 := by
  obtain ⟨hd, hdHi, hRem, hCoprime⟩ : SuccessorRowCheck (t, d) :=
    of_decide_eq_true (List.all_eq_true.mp successor_rows_checked _ hRow)
  refine ⟨hd, hdHi, ?_, ?_⟩
  · simpa only [core_products_eq hb] using hCoprime b hb
  · have hBits : 2 * t < (2 : ℕ) ^ 14 := ht.trans_lt (by decide)
    have hPow := squarePower_modEq (122 * d) 11 14 (2 * t) hBits
    have hZero : squarePower (122 * d) 11 14 (2 * t) + 123 ≡ 0 [MOD (122 * d)] := by
      simpa only [Nat.ModEq, Nat.zero_mod] using hRem
    have hDvd := Nat.modEq_zero_iff_dvd.mp
      ((hPow.add (Nat.ModEq.refl (123 : ℕ))).symm.trans hZero)
    rw [show (11 : ℕ) ^ (2 * t) + 123 = (1 + 11 ^ (2 * t)) + 122 by omega] at hDvd
    simpa only [normalizedElevenSeed, Nat.add_div_right _ (by decide : 0 < (122 : ℕ))] using
      Nat.dvd_div_of_mul_dvd hDvd

#print axioms eleven_successor_row_valid

end OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179
