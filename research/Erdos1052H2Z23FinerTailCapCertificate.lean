import Erdos1052H2Z23FinerLeafTail
import Erdos1052H2Z23SmallPrimesWithThreeSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open private extraExceptions ratio from Erdos1052H2Z23FinerLeafTail

/-- The refined product built from the three-supplier core and the eight source cutoffs
is strictly below two. -/
theorem cap_with_three_suppliers_and_finer_tail :
    (1 + 1 / (2 : ℚ) ^ 64) * (((1 + 23 ^ 32 : ℕ) : ℚ) / ((23 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ coreWithThreeSuppliers, (1 + 1 / (p : ℚ))) *
      ratio 335995125776383 * ratio 307579375617800191 * ratio 2394017711519743 *
      ratio 18611433323362303 * ratio 157517246252264194047 * ratio 26755463323451263 *
      ratio 16206469677802166747167 * ratio 1313840315232151807 *
      (576460752303423488 / 576460752303423487) *
      finerLeafTailAbove300475393654784 < 2 := by
  norm_num [coreWithThreeSuppliers, coreWith209027057214463And300475393654783,
    coreWith209027057214463, coreWith150220152141823, coreWith9087613927423, coreWith1168953960703,
    coreWith283904049151, coreWith797372287, core198, extendedCore, core, doubleCore, largeCasePrimes,
    ratio, finerLeafTailAbove300475393654784, finerLeafRemainderAbove300475393654784,
    extraExceptions, Finset.prod_insert, Finset.prod_singleton]

end OMA.Erdos1052Z23With16927And524287
