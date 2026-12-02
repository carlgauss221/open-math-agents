import Erdos1052Z11NearOneParentCompositeElevenRowsData

namespace OMA.Erdos1052Z11NearOneParentCompositeElevenLowRowsFour

open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)
open private parentsUpTo from Erdos1052Z11NearLastSmallParentProducts

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
set_option Elab.async false

private def candidateParents (m : ℕ) : List ℕ := parentsUpTo ((10 ^ 45 - 35) / m)

private def parentBlock (m start count : ℕ) : List ℕ :=
  ((candidateParents m).drop start).take count

private theorem checked_parent_block_then_tail {m start count : ℕ}
    (hBlock : (parentBlock m start count).all (fun p => coreOnlyCompositeElevenCheck (m * p - 1)) = true)
    (hTail : ((candidateParents m).drop (start + count)).all
      (fun p => coreOnlyCompositeElevenCheck (m * p - 1)) = true) :
    ((candidateParents m).drop start).all (fun p => coreOnlyCompositeElevenCheck (m * p - 1)) = true := by
  have hSplit : parentBlock m start count ++ (candidateParents m).drop (start + count) =
      (candidateParents m).drop start := by
    simpa only [parentBlock, List.drop_drop] using List.take_append_drop count ((candidateParents m).drop start)
  conv_lhs => rw [← hSplit]
  simp only [List.all_append, hBlock, hTail, Bool.and_self]

private theorem multiplier_0_parents_0_checked :
    (parentBlock 29282 0 1300).all (fun p => coreOnlyCompositeElevenCheck (29282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_1_checked :
    (parentBlock 29282 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (29282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_2_checked :
    (parentBlock 29282 2600 1300).all (fun p => coreOnlyCompositeElevenCheck (29282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_3_checked :
    (parentBlock 29282 3900 1300).all (fun p => coreOnlyCompositeElevenCheck (29282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_4_checked :
    (parentBlock 29282 5200 1300).all (fun p => coreOnlyCompositeElevenCheck (29282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_5_checked :
    (parentBlock 29282 6500 652).all (fun p => coreOnlyCompositeElevenCheck (29282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_tail_checked : ((candidateParents 29282).drop 7152).all
    (fun p => coreOnlyCompositeElevenCheck (29282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_checked : oneParentCompositeElevenMultiplierCheck 29282 = true := by
  change (candidateParents 29282).all (fun p => coreOnlyCompositeElevenCheck (29282 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 29282) (start := 0) (count := 1300)
      multiplier_0_parents_0_checked
      (checked_parent_block_then_tail (m := 29282) (start := 1300) (count := 1300)
        multiplier_0_parents_1_checked
        (checked_parent_block_then_tail (m := 29282) (start := 2600) (count := 1300)
          multiplier_0_parents_2_checked
          (checked_parent_block_then_tail (m := 29282) (start := 3900) (count := 1300)
            multiplier_0_parents_3_checked
            (checked_parent_block_then_tail (m := 29282) (start := 5200) (count := 1300)
              multiplier_0_parents_4_checked
              (checked_parent_block_then_tail (m := 29282) (start := 6500) (count := 652)
                multiplier_0_parents_5_checked
                multiplier_0_tail_checked))))))

private def multiplierBlock_1 : List ℕ :=
  [742716644607894860303774, 63827211675708988034462, 25484576509730312825246,
    1684930904753133111866, 842465452428441390494, 17560800453377198006,
    6951735282857327006]

private theorem block_1_checked :
    multiplierBlock_1.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_2 : List ℕ :=
  [60870372380465054, 57541523968855454]

private theorem block_2_checked :
    multiplierBlock_2.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_3 : List ℕ :=
  [4832425656235166]

private theorem block_3_checked :
    multiplierBlock_3.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_4 : List ℕ :=
  [803437664411294]

private theorem block_4_checked :
    multiplierBlock_4.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_5 : List ℕ :=
  [100429706737382]

private theorem block_5_checked :
    multiplierBlock_5.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_6_parents_0_checked :
    (parentBlock 76661566955534 0 1300).all (fun p => coreOnlyCompositeElevenCheck (76661566955534 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_6_parents_1_checked :
    (parentBlock 76661566955534 1300 22).all (fun p => coreOnlyCompositeElevenCheck (76661566955534 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_6_tail_checked : ((candidateParents 76661566955534).drop 1322).all
    (fun p => coreOnlyCompositeElevenCheck (76661566955534 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_6_checked : oneParentCompositeElevenMultiplierCheck 76661566955534 = true := by
  change (candidateParents 76661566955534).all (fun p => coreOnlyCompositeElevenCheck (76661566955534 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 76661566955534) (start := 0) (count := 1300)
      multiplier_6_parents_0_checked
      (checked_parent_block_then_tail (m := 76661566955534) (start := 1300) (count := 22)
        multiplier_6_parents_1_checked
        multiplier_6_tail_checked))

private theorem multiplier_7_parents_0_checked :
    (parentBlock 62882436242846 0 1300).all (fun p => coreOnlyCompositeElevenCheck (62882436242846 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_7_parents_1_checked :
    (parentBlock 62882436242846 1300 56).all (fun p => coreOnlyCompositeElevenCheck (62882436242846 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_7_tail_checked : ((candidateParents 62882436242846).drop 1356).all
    (fun p => coreOnlyCompositeElevenCheck (62882436242846 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_7_checked : oneParentCompositeElevenMultiplierCheck 62882436242846 = true := by
  change (candidateParents 62882436242846).all (fun p => coreOnlyCompositeElevenCheck (62882436242846 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 62882436242846) (start := 0) (count := 1300)
      multiplier_7_parents_0_checked
      (checked_parent_block_then_tail (m := 62882436242846) (start := 1300) (count := 56)
        multiplier_7_parents_1_checked
        multiplier_7_tail_checked))

private theorem multiplier_8_parents_0_checked :
    (parentBlock 26559920126762 0 1300).all (fun p => coreOnlyCompositeElevenCheck (26559920126762 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_parents_1_checked :
    (parentBlock 26559920126762 1300 217).all (fun p => coreOnlyCompositeElevenCheck (26559920126762 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_tail_checked : ((candidateParents 26559920126762).drop 1517).all
    (fun p => coreOnlyCompositeElevenCheck (26559920126762 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_checked : oneParentCompositeElevenMultiplierCheck 26559920126762 = true := by
  change (candidateParents 26559920126762).all (fun p => coreOnlyCompositeElevenCheck (26559920126762 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 26559920126762) (start := 0) (count := 1300)
      multiplier_8_parents_0_checked
      (checked_parent_block_then_tail (m := 26559920126762) (start := 1300) (count := 217)
        multiplier_8_parents_1_checked
        multiplier_8_tail_checked))

private def multiplierBlock_9 : List ℕ :=
  [16573973481521019175165466, 2755583942988641191123994, 12651503415173571027763442,
    2103435226585078592718578, 262929399882947006960234, 10377525381685030662470498,
    1725364309386117604118882, 215670535851415374117146, 164628990381737466351602,
    4383199216177906262632406, 728749408974666380458454, 91093674929956881868862,
    69535041839061544556294, 57036830953698303235286, 1186191341455798014283166]

private theorem block_9_checked :
    multiplierBlock_9.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_10_parents_0_checked :
    (parentBlock 62882616151454 0 1300).all (fun p => coreOnlyCompositeElevenCheck (62882616151454 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_parents_1_checked :
    (parentBlock 62882616151454 1300 56).all (fun p => coreOnlyCompositeElevenCheck (62882616151454 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_tail_checked : ((candidateParents 62882616151454).drop 1356).all
    (fun p => coreOnlyCompositeElevenCheck (62882616151454 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_checked : oneParentCompositeElevenMultiplierCheck 62882616151454 = true := by
  change (candidateParents 62882616151454).all (fun p => coreOnlyCompositeElevenCheck (62882616151454 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 62882616151454) (start := 0) (count := 1300)
      multiplier_10_parents_0_checked
      (checked_parent_block_then_tail (m := 62882616151454) (start := 1300) (count := 56)
        multiplier_10_parents_1_checked
        multiplier_10_tail_checked))

private def multiplierBlock_11 : List ℕ :=
  [10377555072108262571330402, 1725369245707127747109218, 164629461390404841152498,
    135039003515031905739362, 57036994137847562061014, 1684930904856025374746]

private theorem block_11_checked :
    multiplierBlock_11.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_12 : List ℕ :=
  [475549784837534, 13048104925932713260212578, 1631013094401292562942234,
    1245010302268028144361458, 1021232464495094774997602, 431342268341771663918294,
    1021235386272972816806498]

private theorem block_12_checked :
    multiplierBlock_12.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_blocks_cover : oneParentCompositeElevenMultipliers 4 =
    [29282] ++
      multiplierBlock_1 ++
      multiplierBlock_2 ++
      multiplierBlock_3 ++
      multiplierBlock_4 ++
      multiplierBlock_5 ++
      [76661566955534] ++
      [62882436242846] ++
      [26559920126762] ++
      multiplierBlock_9 ++
      [62882616151454] ++
      multiplierBlock_11 ++
      multiplierBlock_12 := by
  decide +kernel

theorem one_parent_composite_eleven_row_four : oneParentCompositeElevenRow 4 = true := by
  unfold oneParentCompositeElevenRow
  rw [multiplier_blocks_cover]
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_self,
    multiplier_0_checked, block_1_checked, block_2_checked, block_3_checked,
    block_4_checked, block_5_checked, multiplier_6_checked, multiplier_7_checked,
    multiplier_8_checked, block_9_checked, multiplier_10_checked, block_11_checked,
    block_12_checked]

end OMA.Erdos1052Z11NearOneParentCompositeElevenLowRowsFour
