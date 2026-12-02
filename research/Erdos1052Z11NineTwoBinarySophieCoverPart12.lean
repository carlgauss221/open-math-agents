import Erdos1052Z11NearBinarySmallDivisorDataPart12
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 106 105733
    (.branch 53 105173
      (.branch 26 104947
        (.branch 13 104789
          (.leaf [104701, 104711, 104717, 104729, 104743, 104759])
          (.leaf [104789, 104803, 104827, 104831, 104851, 104869, 104917]))
        (.branch 13 105023
          (.leaf [104947, 104953, 104959, 104971, 104987, 105019])
          (.leaf [105023, 105031, 105037, 105071, 105137, 105143, 105167])))
      (.branch 27 105401
        (.branch 13 105331
          (.leaf [105173, 105227, 105229, 105251, 105319, 105323])
          (.leaf [105331, 105337, 105341, 105361, 105367, 105373, 105379]))
        (.branch 14 105527
          (.leaf [105401, 105407, 105437, 105499, 105503, 105509, 105517])
          (.leaf [105527, 105557, 105613, 105619, 105649, 105673, 105701]))))
    (.branch 53 106279
      (.branch 26 105971
        (.branch 13 105829
          (.leaf [105733, 105751, 105761, 105767, 105769, 105817])
          (.leaf [105829, 105871, 105899, 105907, 105913, 105943, 105967]))
        (.branch 13 106123
          (.leaf [105971, 105977, 105983, 105997, 106103, 106109])
          (.leaf [106123, 106163, 106181, 106189, 106207, 106217, 106261])))
      (.branch 27 106537
        (.branch 13 106373
          (.leaf [106279, 106297, 106307, 106319, 106321, 106331])
          (.leaf [106373, 106391, 106411, 106427, 106453, 106501, 106531]))
        (.branch 14 106699
          (.leaf [106537, 106541, 106591, 106657, 106663, 106681, 106693])
          (.leaf [106699, 106703, 106727, 106739, 106747, 106753, 106781]))))

private def sophie : CoreTree :=
  .branch 42 105953
    (.branch 21 105449
      (.branch 10 104849
        (.leaf [104707, 104723, 104761, 104779, 104801])
        (.leaf [104849, 104891, 105097, 105107, 105211]))
      (.branch 11 105601
        (.leaf [105449, 105467, 105491, 105529, 105563])
        (.leaf [105601, 105667, 105683, 105691, 105883, 105929])))
    (.branch 21 106363
      (.branch 10 106187
        (.leaf [105953, 106019, 106033, 106121, 106129])
        (.leaf [106187, 106219, 106243, 106273, 106291]))
      (.branch 11 106619
        (.leaf [106363, 106417, 106433, 106441, 106451])
        (.leaf [106619, 106627, 106649, 106721, 106787, 106801])))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(104707, false, 5), (104723, true, 7), (104761, true, 67), (104779, true, 262657),
   (104801, false, 193), (104849, true, 5), (104891, true, 7), (105097, false, 433),
   (105107, false, 5), (105211, true, 271), (105449, true, 5), (105467, false, 5),
   (105491, true, 7), (105529, true, 5), (105563, true, 7), (105601, false, 329473),
   (105667, false, 5), (105683, true, 7), (105691, false, 37), (105883, false, 67),
   (105929, true, 5), (105953, false, 193), (106019, true, 7), (106033, false, 577)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(106121, false, 241), (106129, true, 5), (106187, false, 5), (106219, true, 2593),
   (106243, true, 73), (106273, true, 23), (106291, true, 271), (106363, true, 50383),
   (106417, false, 9577441), (106433, false, 1915777), (106441, true, 23), (106451, true, 7),
   (106619, true, 7), (106627, false, 5), (106649, true, 5), (106721, false, 193),
   (106787, false, 5), (106801, true, 23)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private theorem witnessThrough1_checked :
    (witnessRows0 ++ witnessRows1).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0) (right := witnessRows1)
    witnessRows0_checked witnessRows1_checked

private def witnesses : List (ℕ × Bool × ℕ) :=
  witnessRows0 ++ witnessRows1

private theorem witnesses_checked : witnesses.all sophieWitnessCheck = true :=
  witnessThrough1_checked

private theorem direct_matches : direct.toList = divisorRowsPart12.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart12.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 104701 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 105701 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 106701 135 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 104701 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 105701) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 104701 2135 direct sophie = true :=
  sophie_window_cover_join (middle := 106701) (left := 2000) (right := 135)
    rfl rfl coverThrough1 cover2

theorem sophie_index_case_part12 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 104701 ≤ s) (hHi : s < 106836) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart12) direct_matches sophie_matches
    witnesses_checked coverThrough2 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part12

end OMA.Erdos1052Z11NineTwoBinarySophieCover
