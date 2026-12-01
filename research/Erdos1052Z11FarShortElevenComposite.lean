import Erdos1052Z11ShortElevenLargeComplement
import Erdos1052Z11EarlyElevenBinaryIndices
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Erdos1052Z11CompositeSeedBlocksThrough1726
import Erdos1052Z11CompositeSeedBlocksThrough1954
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenComposite

open OMA.Erdos1052Z11EarlyElevenBinaryIndices (early_normalized_eleven_seed_composite)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294 (eleven_seed_composite_through_1294)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1726 (eleven_seed_composite_through_1726)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1954 (eleven_seed_composite_through_1954)
open private short_eleven_normalized_not_prime from Erdos1052Z11ShortElevenLargeComplement

set_option exponentiation.threshold 10000

/-- The short far half-indices left by the universal core obstructions. -/
def farShortElevenRefinedHalves : List ℕ :=
  [191, 193, 419, 421, 449, 457, 569, 607, 647, 787, 823, 829, 953]

theorem far_short_eleven_refined_halves_card : farShortElevenRefinedHalves.toFinset.card = 13 := by
  decide +kernel

/-- All thirteen surviving normalized eleven seeds have existing composite certificates. -/
theorem far_short_eleven_seed_composite {t : ℕ} (ht : t ∈ farShortElevenRefinedHalves) :
    let Y := (1 + 11 ^ (2 * t)) / 122
    1 < Y ∧ ¬ Y.Prime := by
  simp only [farShortElevenRefinedHalves, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, short_eleven_normalized_not_prime (e := 382) (Or.inl rfl)⟩
  · exact ⟨by decide +kernel, short_eleven_normalized_not_prime (e := 386) (Or.inr rfl)⟩
  · exact early_normalized_eleven_seed_composite (e := 838) (by decide)
  · exact early_normalized_eleven_seed_composite (e := 842) (by decide)
  · exact early_normalized_eleven_seed_composite (e := 898) (by decide)
  · exact early_normalized_eleven_seed_composite (e := 914) (by decide)
  · exact eleven_seed_composite_through_1294 (e := 1138) (Or.inl rfl)
  · exact eleven_seed_composite_through_1294 (e := 1214) (Or.inr (Or.inl rfl))
  · exact eleven_seed_composite_through_1294 (e := 1294) (Or.inr (Or.inr rfl))
  · exact eleven_seed_composite_through_1726 (e := 1574) (Or.inl rfl)
  · exact eleven_seed_composite_through_1726 (e := 1646) (Or.inr (Or.inl rfl))
  · exact eleven_seed_composite_through_1726 (e := 1658) (Or.inr (Or.inr rfl))
  · exact eleven_seed_composite_through_1954 (e := 1906) (Or.inl rfl)

theorem far_short_eleven_seed_not_prime {t : ℕ} (ht : t ∈ farShortElevenRefinedHalves) :
    ¬ ((1 + (11 : ℕ) ^ (2 * t)) / 122).Prime :=
  (far_short_eleven_seed_composite ht).2

#print axioms far_short_eleven_refined_halves_card
#print axioms far_short_eleven_seed_composite
#print axioms far_short_eleven_seed_not_prime

end OMA.Erdos1052Z11FarShortElevenComposite
