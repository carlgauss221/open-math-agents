import Erdos1052Z11NearElevenWidePrimeIndexCheck

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck
  (nearElevenWidePrimeRange nearElevenWidePrimeRange_length_add)

set_option Elab.async false

/-- Join adjacent counts without reducing either prime list in the proof. -/
theorem wide_prime_count_join {start left right middle length countL countR count : ℕ}
    (hMiddle : start + left = middle) (hLength : left + right = length)
    (hCount : countL + countR = count)
    (hLeft : (nearElevenWidePrimeRange start left).length = countL)
    (hRight : (nearElevenWidePrimeRange middle right).length = countR) :
    (nearElevenWidePrimeRange start length).length = count := by
  rw [← hLength,nearElevenWidePrimeRange_length_add,hMiddle,hLeft,hRight,hCount]

#print axioms wide_prime_count_join

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
