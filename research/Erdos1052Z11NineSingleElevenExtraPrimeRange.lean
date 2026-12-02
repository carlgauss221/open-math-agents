import Erdos1052Z11NineSingleElevenExtraPeriodicRows
import Erdos1052Z11NearPrimeElevenPeriodicIndexCheck

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

open OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows (elevenExtraIndexPass)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck (nearPrimeElevenIndexRange)

set_option Elab.async false

/-- Prime half-indices that avoid both sets of successor congruences. -/
def extraElevenIndexRange (start length : ℕ) : List ℕ :=
  (nearPrimeElevenIndexRange start length).filter elevenExtraIndexPass

theorem extra_eleven_index_range_append (start left right : ℕ) :
    extraElevenIndexRange start left ++ extraElevenIndexRange (start + left) right =
      extraElevenIndexRange start (left + right) := by
  unfold extraElevenIndexRange nearPrimeElevenIndexRange
  rw [← List.filter_append,← List.filter_append,List.range'_append_1]

theorem extra_eleven_index_range_length_join {start left right middle length a b : ℕ}
    (hMiddle : start + left = middle) (hLength : left + right = length)
    (hLeft : (extraElevenIndexRange start left).length = a)
    (hRight : (extraElevenIndexRange middle right).length = b) :
    (extraElevenIndexRange start length).length = a + b := by
  rw [← hLength,← extra_eleven_index_range_append,hMiddle,List.length_append,hLeft,hRight]

#print axioms extra_eleven_index_range_length_join

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
