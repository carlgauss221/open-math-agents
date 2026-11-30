import Erdos1052Z11NearExactTwelveEighthSourceData
import Erdos1052Z11NearExactTwelveSixthCandidateCases
import Erdos1052Z11NearExactTenSeedFifthCover

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearFifthSourceCandidates (nearFifthSourceCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthSourceCandidates (nearExactTwelveSixthSourceCandidates)

/-- The cached lists cover the certified source catalogues at this base. -/
def eighthSourceCheck (d : ℕ) : Prop :=
  (∀ x ∈ nearFifthSourceCandidates d, x ∈ cachedFifthSources d) ∧
  ∀ x ∈ nearExactTwelveSixthSourceCandidates d, x ∈ cachedSixthSources d

instance (d : ℕ) : Decidable (eighthSourceCheck d) := by
  unfold eighthSourceCheck
  infer_instance

theorem source_checks_of_slice {i n : ℕ}
    (hChunk : (((eighthSourceKeys.drop i).take n).all fun d=>decide (eighthSourceCheck d)) = true)
    (hRest : ((eighthSourceKeys.drop (i+n)).all fun d=>decide (eighthSourceCheck d)) = true) :
    ((eighthSourceKeys.drop i).all fun d=>decide (eighthSourceCheck d)) = true := by
  calc
    _ = (((eighthSourceKeys.drop i).take n) ++ (eighthSourceKeys.drop i).drop n).all
        (fun d => decide (eighthSourceCheck d)) := by rw [List.take_append_drop]
    _ = true := by simp only [List.all_append,hChunk,List.drop_drop,hRest,Bool.and_self]

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
