import Erdos1052Z11NearPrimeElevenPeriodicIndexCheck

namespace OMA.Erdos1052Z11NearPrimeElevenPeriodicCount

open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
  (nearPrimeElevenIndexRange nearPrimeElevenIndexRange_length_add)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem range_count_add {start left right leftCount rightCount : ℕ}
    (hLeft : (nearPrimeElevenIndexRange start left).length = leftCount)
    (hRight : (nearPrimeElevenIndexRange (start + left) right).length = rightCount) :
    (nearPrimeElevenIndexRange start (left + right)).length = leftCount + rightCount := by
  rw [nearPrimeElevenIndexRange_length_add, hLeft, hRight]

private theorem highBlock00 :
    (nearPrimeElevenIndexRange 84191 1000).length = 32 := by decide +kernel

private theorem highBlock01 :
    (nearPrimeElevenIndexRange 85191 1000).length = 37 := by decide +kernel

private theorem highBlock02 :
    (nearPrimeElevenIndexRange 86191 1000).length = 37 := by decide +kernel

private theorem highBlock03 :
    (nearPrimeElevenIndexRange 87191 1000).length = 33 := by decide +kernel

private theorem highBlock04 :
    (nearPrimeElevenIndexRange 88191 1000).length = 32 := by decide +kernel

private theorem highBlock05 :
    (nearPrimeElevenIndexRange 89191 1000).length = 37 := by decide +kernel

private theorem highBlock06 :
    (nearPrimeElevenIndexRange 90191 1000).length = 28 := by decide +kernel

private theorem highBlock07 :
    (nearPrimeElevenIndexRange 91191 1000).length = 29 := by decide +kernel

private theorem highBlock08 :
    (nearPrimeElevenIndexRange 92191 1000).length = 42 := by decide +kernel

private theorem highBlock09 :
    (nearPrimeElevenIndexRange 93191 1000).length = 35 := by decide +kernel

private theorem highBlock10 :
    (nearPrimeElevenIndexRange 94191 1000).length = 26 := by decide +kernel

private theorem highBlock11 :
    (nearPrimeElevenIndexRange 95191 1000).length = 34 := by decide +kernel

private theorem highBlock12 :
    (nearPrimeElevenIndexRange 96191 1000).length = 31 := by decide +kernel

private theorem highBlock13 :
    (nearPrimeElevenIndexRange 97191 1000).length = 30 := by decide +kernel

private theorem highBlock14 :
    (nearPrimeElevenIndexRange 98191 1000).length = 31 := by decide +kernel

private theorem highBlock15 :
    (nearPrimeElevenIndexRange 99191 1000).length = 40 := by decide +kernel

private theorem highBlock16 :
    (nearPrimeElevenIndexRange 100191 1000).length = 31 := by decide +kernel

private theorem highBlock17 :
    (nearPrimeElevenIndexRange 101191 1000).length = 26 := by decide +kernel

private theorem highBlock18 :
    (nearPrimeElevenIndexRange 102191 1000).length = 36 := by decide +kernel

private theorem highBlock19 :
    (nearPrimeElevenIndexRange 103191 1000).length = 27 := by decide +kernel

private theorem highBlock20 :
    (nearPrimeElevenIndexRange 104191 1000).length = 32 := by decide +kernel

private theorem highBlock21 :
    (nearPrimeElevenIndexRange 105191 1000).length = 29 := by decide +kernel

private theorem highBlock22 :
    (nearPrimeElevenIndexRange 106191 1000).length = 31 := by decide +kernel

private theorem highBlock23 :
    (nearPrimeElevenIndexRange 107191 1000).length = 33 := by decide +kernel

private theorem highBlock24 :
    (nearPrimeElevenIndexRange 108191 1000).length = 35 := by decide +kernel

private theorem highBlock25 :
    (nearPrimeElevenIndexRange 109191 1000).length = 27 := by decide +kernel

private theorem highBlock26 :
    (nearPrimeElevenIndexRange 110191 1000).length = 34 := by decide +kernel

private theorem highBlock27 :
    (nearPrimeElevenIndexRange 111191 1000).length = 32 := by decide +kernel

private theorem highBlock28 :
    (nearPrimeElevenIndexRange 112191 1000).length = 35 := by decide +kernel

private theorem highBlock29 :
    (nearPrimeElevenIndexRange 113191 1000).length = 33 := by decide +kernel

private theorem highBlock30 :
    (nearPrimeElevenIndexRange 114191 1000).length = 24 := by decide +kernel

private theorem highBlock31 :
    (nearPrimeElevenIndexRange 115191 1000).length = 37 := by decide +kernel

private theorem highBlock32 :
    (nearPrimeElevenIndexRange 116191 1000).length = 32 := by decide +kernel

private theorem highBlock33 :
    (nearPrimeElevenIndexRange 117191 1000).length = 35 := by decide +kernel

private theorem highBlock34 :
    (nearPrimeElevenIndexRange 118191 1000).length = 31 := by decide +kernel

private theorem highBlock35 :
    (nearPrimeElevenIndexRange 119191 1000).length = 34 := by decide +kernel

private theorem highBlock36 :
    (nearPrimeElevenIndexRange 120191 1000).length = 36 := by decide +kernel

private theorem highBlock37 :
    (nearPrimeElevenIndexRange 121191 1000).length = 40 := by decide +kernel

private theorem highBlock38 :
    (nearPrimeElevenIndexRange 122191 1000).length = 31 := by decide +kernel

private theorem highBlock39 :
    (nearPrimeElevenIndexRange 123191 1000).length = 34 := by decide +kernel

private theorem highBlock40 :
    (nearPrimeElevenIndexRange 124191 743).length = 18 := by decide +kernel

/-- Count the admissible half-indices between 84191 and 124933, inclusive. -/
theorem near_prime_eleven_periodic_count_high :
    (nearPrimeElevenIndexRange 84191 40743).length = 1327 := by
  have highTail39 := range_count_add (start := 123191) (left := 1000) (right := 743)
    highBlock39 highBlock40
  have highTail38 := range_count_add (start := 122191) (left := 1000) (right := 1743)
    highBlock38 highTail39
  have highTail37 := range_count_add (start := 121191) (left := 1000) (right := 2743)
    highBlock37 highTail38
  have highTail36 := range_count_add (start := 120191) (left := 1000) (right := 3743)
    highBlock36 highTail37
  have highTail35 := range_count_add (start := 119191) (left := 1000) (right := 4743)
    highBlock35 highTail36
  have highTail34 := range_count_add (start := 118191) (left := 1000) (right := 5743)
    highBlock34 highTail35
  have highTail33 := range_count_add (start := 117191) (left := 1000) (right := 6743)
    highBlock33 highTail34
  have highTail32 := range_count_add (start := 116191) (left := 1000) (right := 7743)
    highBlock32 highTail33
  have highTail31 := range_count_add (start := 115191) (left := 1000) (right := 8743)
    highBlock31 highTail32
  have highTail30 := range_count_add (start := 114191) (left := 1000) (right := 9743)
    highBlock30 highTail31
  have highTail29 := range_count_add (start := 113191) (left := 1000) (right := 10743)
    highBlock29 highTail30
  have highTail28 := range_count_add (start := 112191) (left := 1000) (right := 11743)
    highBlock28 highTail29
  have highTail27 := range_count_add (start := 111191) (left := 1000) (right := 12743)
    highBlock27 highTail28
  have highTail26 := range_count_add (start := 110191) (left := 1000) (right := 13743)
    highBlock26 highTail27
  have highTail25 := range_count_add (start := 109191) (left := 1000) (right := 14743)
    highBlock25 highTail26
  have highTail24 := range_count_add (start := 108191) (left := 1000) (right := 15743)
    highBlock24 highTail25
  have highTail23 := range_count_add (start := 107191) (left := 1000) (right := 16743)
    highBlock23 highTail24
  have highTail22 := range_count_add (start := 106191) (left := 1000) (right := 17743)
    highBlock22 highTail23
  have highTail21 := range_count_add (start := 105191) (left := 1000) (right := 18743)
    highBlock21 highTail22
  have highTail20 := range_count_add (start := 104191) (left := 1000) (right := 19743)
    highBlock20 highTail21
  have highTail19 := range_count_add (start := 103191) (left := 1000) (right := 20743)
    highBlock19 highTail20
  have highTail18 := range_count_add (start := 102191) (left := 1000) (right := 21743)
    highBlock18 highTail19
  have highTail17 := range_count_add (start := 101191) (left := 1000) (right := 22743)
    highBlock17 highTail18
  have highTail16 := range_count_add (start := 100191) (left := 1000) (right := 23743)
    highBlock16 highTail17
  have highTail15 := range_count_add (start := 99191) (left := 1000) (right := 24743)
    highBlock15 highTail16
  have highTail14 := range_count_add (start := 98191) (left := 1000) (right := 25743)
    highBlock14 highTail15
  have highTail13 := range_count_add (start := 97191) (left := 1000) (right := 26743)
    highBlock13 highTail14
  have highTail12 := range_count_add (start := 96191) (left := 1000) (right := 27743)
    highBlock12 highTail13
  have highTail11 := range_count_add (start := 95191) (left := 1000) (right := 28743)
    highBlock11 highTail12
  have highTail10 := range_count_add (start := 94191) (left := 1000) (right := 29743)
    highBlock10 highTail11
  have highTail09 := range_count_add (start := 93191) (left := 1000) (right := 30743)
    highBlock09 highTail10
  have highTail08 := range_count_add (start := 92191) (left := 1000) (right := 31743)
    highBlock08 highTail09
  have highTail07 := range_count_add (start := 91191) (left := 1000) (right := 32743)
    highBlock07 highTail08
  have highTail06 := range_count_add (start := 90191) (left := 1000) (right := 33743)
    highBlock06 highTail07
  have highTail05 := range_count_add (start := 89191) (left := 1000) (right := 34743)
    highBlock05 highTail06
  have highTail04 := range_count_add (start := 88191) (left := 1000) (right := 35743)
    highBlock04 highTail05
  have highTail03 := range_count_add (start := 87191) (left := 1000) (right := 36743)
    highBlock03 highTail04
  have highTail02 := range_count_add (start := 86191) (left := 1000) (right := 37743)
    highBlock02 highTail03
  have highTail01 := range_count_add (start := 85191) (left := 1000) (right := 38743)
    highBlock01 highTail02
  exact range_count_add (start := 84191) (left := 1000) (right := 39743)
    highBlock00 highTail01

#print axioms near_prime_eleven_periodic_count_high

end OMA.Erdos1052Z11NearPrimeElevenPeriodicCount
