import Erdos1052Z11ShortNinthExterior

namespace OMA.Erdos1052Z11FarSevenExteriorCandidates

open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)

/-- The seven initial far exteriors belong to this union after applying
the existing size cutoffs to their individual catalogs. -/
def farSevenExteriorCandidates (b : ℕ) : Finset ℕ :=
  farFirsts b ∪ (weightedSecondPairs b).image Prod.snd ∪
    (secondCandidates b).filter (fun p => p < (10 : ℕ) ^ 26) ∪
    (shortFourthCandidates b).filter (fun p => p < (10 : ℕ) ^ 26) ∪
    (fifthCandidates b).filter (fun p => p < (10 : ℕ) ^ 26) ∪
    (sixthCandidates b).filter (fun p => p < (10 : ℕ) ^ 26) ∪
    (seventhCandidates b).filter (fun p => p < 12 * (10 : ℕ) ^ 26)

end OMA.Erdos1052Z11FarSevenExteriorCandidates
