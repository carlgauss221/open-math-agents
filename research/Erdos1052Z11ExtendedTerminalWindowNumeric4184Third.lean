import Erdos1052Z11ExtendedTerminalWindowNumericBase
import Erdos1052Z11ExtendedTerminalWindowNumericCatalogue

namespace OMA.Erdos1052Z11ExtendedTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11TerminalWindow (TerminalResidueRow TerminalRowCheck)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

private def rows : List TerminalResidueRow :=
  [(220847241390987091926165461, .interval 6367), (220847263561401347545759733, .interval 8707),
   (233623548470765375399133173, .interval 7843), (233623551535908984337256303, .interval 4183),
   (254515659086692702737506501, .interval 12727), (256519817704146925165084661, .interval 11383),
   (261435510572562520285360313, .interval 13843), (269239709012702740438283663, .interval 5155),
   (287058279599124659204554217, .interval 7495), (303664987396772322412816373, .interval 3379),
   (321231459944508135412301813, .interval 14311), (321232383362038323702427637, .interval 9223),
   (359474855990038181154212561, .interval 6187), (362007612635363253559929731, .interval 8155),
   (373119697408627865899629173, .interval 14515), (382950201810043708145434613, .interval 8191),
   (394705168869416789261529773, .interval 4207), (402270065744317192178065397, .interval 6331),
   (417539357670774408191031701, .interval 7111), (430972560566063896484827019, .interval 4603),
   (438243626221257687147627563, .interval 5095), (438243626425330778383112573, .interval 3499),
   (467245759919284560599709797, .interval 8239), (467247096723951866157202037, .interval 9715),
   (467247102837447619977414773, .interval 1639), (484982773966000849637822933, .interval 2827),
   (494277877397418555658928117, .interval 2935), (522872517338878152401747957, .interval 13147),
   (542719552746332200923152117, .interval 10111), (553119758655137144759123957, .interval 12259),
   (573226966548201150281372177, .interval 4663), (574116559162898074697818763, .interval 7423),
   (574116559197957169265144603, .interval 2911), (585120096421012743078805493, .interval 1735),
   (585120096421012743101784053, .interval 8071), (607329966787972212528308213, .interval 10867),
   (637443450758087469713402933, .interval 14131), (642464766684516849677179697, .interval 9871),
   (642464766724076647402957301, .interval 13027), (674322273855098229360573233, .interval 7639),
   (679630205163333810458265611, .interval 11647), (679632149606511767011196939, .interval 14131),
   (713332653334318788083974133, .interval 2755), (746239394817255731799261173, .interval 10507)]

theorem no_extended_terminal_candidate_4184_third {j A r y d : ℕ}
    (hj : j ≤ 27) (hA : A ∈ extendedComputedBasesThird)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4184)
    (hr : r = 2 ^ 4184 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hCapEq : oddPartLimit2446 4184 = 767390630073940580611806202 := by decide +kernel
  have hCoverage : extendedAdmissibleParts extendedComputedBasesThird 4184 767390630073940580611806202 =
      rows.map Prod.fst := by
    decide +kernel
  have hRows : (rows.all fun row => decide (TerminalRowCheck 4184 row)) = true := by
    decide +kernel
  exact extended_window_of_checked_rows hCapEq hCoverage hRows hj hA hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_extended_terminal_candidate_4184_third

end OMA.Erdos1052Z11ExtendedTerminalWindow
