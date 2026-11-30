import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11FarLatePrimeCatalogGenerator

namespace OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows

open OMA.Erdos1052Z11FarNineCatalogData (farEighthPrimeTree farNinePrimeTree)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (farPrimeShapeCandidates)

/-- Check the ninth candidates supplied by the indexed eighth or earlier prime. -/
def rowCheck (i : ℕ) : Bool :=
  match farEighthPrimeTree.atIndex i with
  | none => true
  | some d => (farPrimeShapeCandidates (18 * 10 ^ 28) 8 d).all farNinePrimeTree.contains

/-- Check a consecutive block of earlier primes without rebuilding the list. -/
def blockCheck (start count : ℕ) : Bool :=
  (List.range' start count).all rowCheck

theorem block_check_append {start first second : ℕ}
    (hFirst : blockCheck start first = true)
    (hSecond : blockCheck (start + first) second = true) :
    blockCheck start (first + second) = true := by
  unfold blockCheck at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

end OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows
