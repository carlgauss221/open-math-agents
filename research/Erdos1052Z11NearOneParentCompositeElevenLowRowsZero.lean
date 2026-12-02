import Erdos1052Z11NearOneParentCompositeElevenRowsData

namespace OMA.Erdos1052Z11NearOneParentCompositeElevenLowRowsZero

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
    (parentBlock 2 0 1300).all (fun p => coreOnlyCompositeElevenCheck (2 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_1_checked :
    (parentBlock 2 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (2 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_2_checked :
    (parentBlock 2 2600 1300).all (fun p => coreOnlyCompositeElevenCheck (2 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_3_checked :
    (parentBlock 2 3900 1300).all (fun p => coreOnlyCompositeElevenCheck (2 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_4_checked :
    (parentBlock 2 5200 1300).all (fun p => coreOnlyCompositeElevenCheck (2 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_5_checked :
    (parentBlock 2 6500 652).all (fun p => coreOnlyCompositeElevenCheck (2 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_tail_checked : ((candidateParents 2).drop 7152).all
    (fun p => coreOnlyCompositeElevenCheck (2 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_checked : oneParentCompositeElevenMultiplierCheck 2 = true := by
  change (candidateParents 2).all (fun p => coreOnlyCompositeElevenCheck (2 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 2) (start := 0) (count := 1300)
      multiplier_0_parents_0_checked
      (checked_parent_block_then_tail (m := 2) (start := 1300) (count := 1300)
        multiplier_0_parents_1_checked
        (checked_parent_block_then_tail (m := 2) (start := 2600) (count := 1300)
          multiplier_0_parents_2_checked
          (checked_parent_block_then_tail (m := 2) (start := 3900) (count := 1300)
            multiplier_0_parents_3_checked
            (checked_parent_block_then_tail (m := 2) (start := 5200) (count := 1300)
              multiplier_0_parents_4_checked
              (checked_parent_block_then_tail (m := 2) (start := 6500) (count := 652)
                multiplier_0_parents_5_checked
                multiplier_0_tail_checked))))))

private def multiplierBlock_1 : List ℕ :=
  [50728546179078946814, 4359484439294377982, 1740630866042641406]

private theorem block_1_checked :
    multiplierBlock_1.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_2 : List ℕ :=
  [115083047930683226, 57541523968884734]

private theorem block_2_checked :
    multiplierBlock_2.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_3 : List ℕ :=
  [1199426299663766]

private theorem block_3_checked :
    multiplierBlock_3.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_4 : List ℕ :=
  [474812873632766]

private theorem block_4_checked :
    multiplierBlock_4.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_5_parents_0_checked :
    (parentBlock 4157528336894 0 1300).all (fun p => coreOnlyCompositeElevenCheck (4157528336894 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_5_parents_1_checked :
    (parentBlock 4157528336894 1300 596).all (fun p => coreOnlyCompositeElevenCheck (4157528336894 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_5_tail_checked : ((candidateParents 4157528336894).drop 1896).all
    (fun p => coreOnlyCompositeElevenCheck (4157528336894 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_5_checked : oneParentCompositeElevenMultiplierCheck 4157528336894 = true := by
  change (candidateParents 4157528336894).all (fun p => coreOnlyCompositeElevenCheck (4157528336894 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 4157528336894) (start := 0) (count := 1300)
      multiplier_5_parents_0_checked
      (checked_parent_block_then_tail (m := 4157528336894) (start := 1300) (count := 596)
        multiplier_5_parents_1_checked
        multiplier_5_tail_checked))

private theorem multiplier_6_parents_0_checked :
    (parentBlock 3930163511294 0 1300).all (fun p => coreOnlyCompositeElevenCheck (3930163511294 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_6_parents_1_checked :
    (parentBlock 3930163511294 1300 609).all (fun p => coreOnlyCompositeElevenCheck (3930163511294 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_6_tail_checked : ((candidateParents 3930163511294).drop 1909).all
    (fun p => coreOnlyCompositeElevenCheck (3930163511294 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_6_checked : oneParentCompositeElevenMultiplierCheck 3930163511294 = true := by
  change (candidateParents 3930163511294).all (fun p => coreOnlyCompositeElevenCheck (3930163511294 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 3930163511294) (start := 0) (count := 1300)
      multiplier_6_parents_0_checked
      (checked_parent_block_then_tail (m := 3930163511294) (start := 1300) (count := 609)
        multiplier_6_parents_1_checked
        multiplier_6_tail_checked))

private theorem multiplier_7_parents_0_checked :
    (parentBlock 330061174526 0 1300).all (fun p => coreOnlyCompositeElevenCheck (330061174526 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_7_parents_1_checked :
    (parentBlock 330061174526 1300 1298).all (fun p => coreOnlyCompositeElevenCheck (330061174526 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_7_tail_checked : ((candidateParents 330061174526).drop 2598).all
    (fun p => coreOnlyCompositeElevenCheck (330061174526 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_7_checked : oneParentCompositeElevenMultiplierCheck 330061174526 = true := by
  change (candidateParents 330061174526).all (fun p => coreOnlyCompositeElevenCheck (330061174526 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 330061174526) (start := 0) (count := 1300)
      multiplier_7_parents_0_checked
      (checked_parent_block_then_tail (m := 330061174526) (start := 1300) (count := 1298)
        multiplier_7_parents_1_checked
        multiplier_7_tail_checked))

private theorem multiplier_8_parents_0_checked :
    (parentBlock 54875873534 0 1300).all (fun p => coreOnlyCompositeElevenCheck (54875873534 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_parents_1_checked :
    (parentBlock 54875873534 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (54875873534 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_parents_2_checked :
    (parentBlock 54875873534 2600 576).all (fun p => coreOnlyCompositeElevenCheck (54875873534 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_tail_checked : ((candidateParents 54875873534).drop 3176).all
    (fun p => coreOnlyCompositeElevenCheck (54875873534 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_checked : oneParentCompositeElevenMultiplierCheck 54875873534 = true := by
  change (candidateParents 54875873534).all (fun p => coreOnlyCompositeElevenCheck (54875873534 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 54875873534) (start := 0) (count := 1300)
      multiplier_8_parents_0_checked
      (checked_parent_block_then_tail (m := 54875873534) (start := 1300) (count := 1300)
        multiplier_8_parents_1_checked
        (checked_parent_block_then_tail (m := 54875873534) (start := 2600) (count := 576)
          multiplier_8_parents_2_checked
          multiplier_8_tail_checked)))

private theorem multiplier_9_parents_0_checked :
    (parentBlock 6859484102 0 1300).all (fun p => coreOnlyCompositeElevenCheck (6859484102 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_9_parents_1_checked :
    (parentBlock 6859484102 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (6859484102 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_9_parents_2_checked :
    (parentBlock 6859484102 2600 1300).all (fun p => coreOnlyCompositeElevenCheck (6859484102 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_9_parents_3_checked :
    (parentBlock 6859484102 3900 85).all (fun p => coreOnlyCompositeElevenCheck (6859484102 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_9_tail_checked : ((candidateParents 6859484102).drop 3985).all
    (fun p => coreOnlyCompositeElevenCheck (6859484102 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_9_checked : oneParentCompositeElevenMultiplierCheck 6859484102 = true := by
  change (candidateParents 6859484102).all (fun p => coreOnlyCompositeElevenCheck (6859484102 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 6859484102) (start := 0) (count := 1300)
      multiplier_9_parents_0_checked
      (checked_parent_block_then_tail (m := 6859484102) (start := 1300) (count := 1300)
        multiplier_9_parents_1_checked
        (checked_parent_block_then_tail (m := 6859484102) (start := 2600) (count := 1300)
          multiplier_9_parents_2_checked
          (checked_parent_block_then_tail (m := 6859484102) (start := 3900) (count := 85)
            multiplier_9_parents_3_checked
            multiplier_9_tail_checked))))

private theorem multiplier_10_parents_0_checked :
    (parentBlock 5236088174 0 1300).all (fun p => coreOnlyCompositeElevenCheck (5236088174 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_parents_1_checked :
    (parentBlock 5236088174 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (5236088174 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_parents_2_checked :
    (parentBlock 5236088174 2600 1300).all (fun p => coreOnlyCompositeElevenCheck (5236088174 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_parents_3_checked :
    (parentBlock 5236088174 3900 197).all (fun p => coreOnlyCompositeElevenCheck (5236088174 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_tail_checked : ((candidateParents 5236088174).drop 4097).all
    (fun p => coreOnlyCompositeElevenCheck (5236088174 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_checked : oneParentCompositeElevenMultiplierCheck 5236088174 = true := by
  change (candidateParents 5236088174).all (fun p => coreOnlyCompositeElevenCheck (5236088174 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 5236088174) (start := 0) (count := 1300)
      multiplier_10_parents_0_checked
      (checked_parent_block_then_tail (m := 5236088174) (start := 1300) (count := 1300)
        multiplier_10_parents_1_checked
        (checked_parent_block_then_tail (m := 5236088174) (start := 2600) (count := 1300)
          multiplier_10_parents_2_checked
          (checked_parent_block_then_tail (m := 5236088174) (start := 3900) (count := 197)
            multiplier_10_parents_3_checked
            multiplier_10_tail_checked))))

private theorem multiplier_11_parents_0_checked :
    (parentBlock 4294955006 0 1300).all (fun p => coreOnlyCompositeElevenCheck (4294955006 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_11_parents_1_checked :
    (parentBlock 4294955006 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (4294955006 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_11_parents_2_checked :
    (parentBlock 4294955006 2600 1300).all (fun p => coreOnlyCompositeElevenCheck (4294955006 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_11_parents_3_checked :
    (parentBlock 4294955006 3900 285).all (fun p => coreOnlyCompositeElevenCheck (4294955006 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_11_tail_checked : ((candidateParents 4294955006).drop 4185).all
    (fun p => coreOnlyCompositeElevenCheck (4294955006 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_11_checked : oneParentCompositeElevenMultiplierCheck 4294955006 = true := by
  change (candidateParents 4294955006).all (fun p => coreOnlyCompositeElevenCheck (4294955006 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 4294955006) (start := 0) (count := 1300)
      multiplier_11_parents_0_checked
      (checked_parent_block_then_tail (m := 4294955006) (start := 1300) (count := 1300)
        multiplier_11_parents_1_checked
        (checked_parent_block_then_tail (m := 4294955006) (start := 2600) (count := 1300)
          multiplier_11_parents_2_checked
          (checked_parent_block_then_tail (m := 4294955006) (start := 3900) (count := 285)
            multiplier_11_parents_3_checked
            multiplier_11_tail_checked))))

private theorem multiplier_12_parents_0_checked :
    (parentBlock 1814078282 0 1300).all (fun p => coreOnlyCompositeElevenCheck (1814078282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_12_parents_1_checked :
    (parentBlock 1814078282 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (1814078282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_12_parents_2_checked :
    (parentBlock 1814078282 2600 1300).all (fun p => coreOnlyCompositeElevenCheck (1814078282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_12_parents_3_checked :
    (parentBlock 1814078282 3900 661).all (fun p => coreOnlyCompositeElevenCheck (1814078282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_12_tail_checked : ((candidateParents 1814078282).drop 4561).all
    (fun p => coreOnlyCompositeElevenCheck (1814078282 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_12_checked : oneParentCompositeElevenMultiplierCheck 1814078282 = true := by
  change (candidateParents 1814078282).all (fun p => coreOnlyCompositeElevenCheck (1814078282 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 1814078282) (start := 0) (count := 1300)
      multiplier_12_parents_0_checked
      (checked_parent_block_then_tail (m := 1814078282) (start := 1300) (count := 1300)
        multiplier_12_parents_1_checked
        (checked_parent_block_then_tail (m := 1814078282) (start := 2600) (count := 1300)
          multiplier_12_parents_2_checked
          (checked_parent_block_then_tail (m := 1814078282) (start := 3900) (count := 661)
            multiplier_12_parents_3_checked
            multiplier_12_tail_checked))))

private def multiplierBlock_13 : List ℕ :=
  [8169883083415813602940418, 686119343000180529381122, 648597192308462953048322,
    32909782966851204869084522, 13027885602893395087307522, 114073999614708245181698,
    107835577906855462346498, 9056197635886139197442, 4113722817032145411224066,
    1628485679054446681643066, 14259249765269446529594, 13479447061990845223994,
    1132024689674272192826, 188210091044917778234, 3140150931627012664451642,
    1243081036245741235754642, 10884592478940280645778, 10289341341686414418578,
    864114706316069327762, 143667456224648493458]

private theorem block_13_checked :
    multiplierBlock_13.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_14 : List ℕ :=
  [17958431793111604874, 2575740995034473949256298, 1019649964261146868663298,
    8928198571564869895682, 8439937723615351418882, 708798946908341688578,
    117844703871738105602, 14730587791231157306, 11244381557389349522]

private theorem block_14_checked :
    multiplierBlock_14.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_15 : List ℕ :=
  [1087926600539830901465006, 430673861035605622094006, 3771040931379492368054,
    3564812135273653558454, 299378404219514122166, 49774565191903994294,
    6221820567581236382, 4749336919545218534]

private theorem block_15_checked :
    multiplierBlock_15.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_16 : List ℕ :=
  [3895692299275889846, 81018464685185302526]

private theorem block_16_checked :
    multiplierBlock_16.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_17_parents_0_checked :
    (parentBlock 4294967294 0 1300).all (fun p => coreOnlyCompositeElevenCheck (4294967294 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_17_parents_1_checked :
    (parentBlock 4294967294 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (4294967294 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_17_parents_2_checked :
    (parentBlock 4294967294 2600 1300).all (fun p => coreOnlyCompositeElevenCheck (4294967294 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_17_parents_3_checked :
    (parentBlock 4294967294 3900 285).all (fun p => coreOnlyCompositeElevenCheck (4294967294 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_17_tail_checked : ((candidateParents 4294967294).drop 4185).all
    (fun p => coreOnlyCompositeElevenCheck (4294967294 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_17_checked : oneParentCompositeElevenMultiplierCheck 4294967294 = true := by
  change (candidateParents 4294967294).all (fun p => coreOnlyCompositeElevenCheck (4294967294 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 4294967294) (start := 0) (count := 1300)
      multiplier_17_parents_0_checked
      (checked_parent_block_then_tail (m := 4294967294) (start := 1300) (count := 1300)
        multiplier_17_parents_1_checked
        (checked_parent_block_then_tail (m := 4294967294) (start := 2600) (count := 1300)
          multiplier_17_parents_2_checked
          (checked_parent_block_then_tail (m := 4294967294) (start := 3900) (count := 285)
            multiplier_17_parents_3_checked
            multiplier_17_tail_checked))))

private def multiplierBlock_18 : List ℕ :=
  [2575748364309659083434602, 1019652881511442468377602, 8928224115418971772418,
    8439961870539964809218, 708800974804197976322, 117845041029105098498,
    11244413727915090578, 9223345639985786882]

private theorem block_18_checked :
    multiplierBlock_18.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_19 : List ℕ :=
  [3895703444972854454, 115083047937710906]

private theorem block_19_checked :
    multiplierBlock_19.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_20_parents_0_checked :
    (parentBlock 32480690174 0 1300).all (fun p => coreOnlyCompositeElevenCheck (32480690174 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_20_parents_1_checked :
    (parentBlock 32480690174 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (32480690174 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_20_parents_2_checked :
    (parentBlock 32480690174 2600 763).all (fun p => coreOnlyCompositeElevenCheck (32480690174 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_20_tail_checked : ((candidateParents 32480690174).drop 3363).all
    (fun p => coreOnlyCompositeElevenCheck (32480690174 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_20_checked : oneParentCompositeElevenMultiplierCheck 32480690174 = true := by
  change (candidateParents 32480690174).all (fun p => coreOnlyCompositeElevenCheck (32480690174 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 32480690174) (start := 0) (count := 1300)
      multiplier_20_parents_0_checked
      (checked_parent_block_then_tail (m := 32480690174) (start := 1300) (count := 1300)
        multiplier_20_parents_1_checked
        (checked_parent_block_then_tail (m := 32480690174) (start := 2600) (count := 763)
          multiplier_20_parents_2_checked
          multiplier_20_tail_checked)))

private def multiplierBlock_21 : List ℕ :=
  [19479097012963031910017642, 7711124919546243150320642, 67519694900139753739778,
    5360307374122773653762, 891203123142730227458, 111400388935270306874,
    85035878851719701138, 69751551430578155522, 29461257314512100534]

private theorem block_21_checked :
    multiplierBlock_21.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_22 : List ℕ :=
  [69751750991938584578]

private theorem block_22_checked :
    multiplierBlock_22.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_blocks_cover : oneParentCompositeElevenMultipliers 0 =
    [2] ++
      multiplierBlock_1 ++
      multiplierBlock_2 ++
      multiplierBlock_3 ++
      multiplierBlock_4 ++
      [4157528336894] ++
      [3930163511294] ++
      [330061174526] ++
      [54875873534] ++
      [6859484102] ++
      [5236088174] ++
      [4294955006] ++
      [1814078282] ++
      multiplierBlock_13 ++
      multiplierBlock_14 ++
      multiplierBlock_15 ++
      multiplierBlock_16 ++
      [4294967294] ++
      multiplierBlock_18 ++
      multiplierBlock_19 ++
      [32480690174] ++
      multiplierBlock_21 ++
      multiplierBlock_22 := by
  decide +kernel

theorem one_parent_composite_eleven_row_zero : oneParentCompositeElevenRow 0 = true := by
  unfold oneParentCompositeElevenRow
  rw [multiplier_blocks_cover]
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_self,
    multiplier_0_checked, block_1_checked, block_2_checked, block_3_checked,
    block_4_checked, multiplier_5_checked, multiplier_6_checked, multiplier_7_checked,
    multiplier_8_checked, multiplier_9_checked, multiplier_10_checked, multiplier_11_checked,
    multiplier_12_checked, block_13_checked, block_14_checked, block_15_checked,
    block_16_checked, multiplier_17_checked, block_18_checked, block_19_checked,
    multiplier_20_checked, block_21_checked, block_22_checked]

end OMA.Erdos1052Z11NearOneParentCompositeElevenLowRowsZero
