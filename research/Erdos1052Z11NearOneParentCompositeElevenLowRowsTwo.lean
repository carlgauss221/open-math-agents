import Erdos1052Z11NearOneParentCompositeElevenRowsData

namespace OMA.Erdos1052Z11NearOneParentCompositeElevenLowRowsTwo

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
    (parentBlock 242 0 1300).all (fun p => coreOnlyCompositeElevenCheck (242 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_1_checked :
    (parentBlock 242 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (242 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_2_checked :
    (parentBlock 242 2600 1300).all (fun p => coreOnlyCompositeElevenCheck (242 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_3_checked :
    (parentBlock 242 3900 1300).all (fun p => coreOnlyCompositeElevenCheck (242 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_4_checked :
    (parentBlock 242 5200 1300).all (fun p => coreOnlyCompositeElevenCheck (242 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_parents_5_checked :
    (parentBlock 242 6500 652).all (fun p => coreOnlyCompositeElevenCheck (242 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_tail_checked : ((candidateParents 242).drop 7152).all
    (fun p => coreOnlyCompositeElevenCheck (242 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_0_checked : oneParentCompositeElevenMultiplierCheck 242 = true := by
  change (candidateParents 242).all (fun p => coreOnlyCompositeElevenCheck (242 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 242) (start := 0) (count := 1300)
      multiplier_0_parents_0_checked
      (checked_parent_block_then_tail (m := 242) (start := 1300) (count := 1300)
        multiplier_0_parents_1_checked
        (checked_parent_block_then_tail (m := 242) (start := 2600) (count := 1300)
          multiplier_0_parents_2_checked
          (checked_parent_block_then_tail (m := 242) (start := 3900) (count := 1300)
            multiplier_0_parents_3_checked
            (checked_parent_block_then_tail (m := 242) (start := 5200) (count := 1300)
              multiplier_0_parents_4_checked
              (checked_parent_block_then_tail (m := 242) (start := 6500) (count := 652)
                multiplier_0_parents_5_checked
                multiplier_0_tail_checked))))))

private def multiplierBlock_1 : List ℕ :=
  [6138154087668552564494, 527497617154619735822, 210616334791159610126,
    13925048799612670346, 6962524400235052814]

private theorem block_1_checked :
    multiplierBlock_1.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_2 : List ℕ :=
  [145130582259315686, 57452357709564686]

private theorem block_2_checked :
    multiplierBlock_2.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_3 : List ℕ :=
  [503060928764174]

private theorem block_3_checked :
    multiplierBlock_3.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_4 : List ℕ :=
  [475549784866574]

private theorem block_4_checked :
    multiplierBlock_4.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_5_parents_0_checked :
    (parentBlock 39937402117646 0 1300).all (fun p => coreOnlyCompositeElevenCheck (39937402117646 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_5_parents_1_checked :
    (parentBlock 39937402117646 1300 153).all (fun p => coreOnlyCompositeElevenCheck (39937402117646 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_5_tail_checked : ((candidateParents 39937402117646).drop 1453).all
    (fun p => coreOnlyCompositeElevenCheck (39937402117646 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_5_checked : oneParentCompositeElevenMultiplierCheck 39937402117646 = true := by
  change (candidateParents 39937402117646).all (fun p => coreOnlyCompositeElevenCheck (39937402117646 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 39937402117646) (start := 0) (count := 1300)
      multiplier_5_parents_0_checked
      (checked_parent_block_then_tail (m := 39937402117646) (start := 1300) (count := 153)
        multiplier_5_parents_1_checked
        multiplier_5_tail_checked))

private theorem multiplier_6_parents_0_checked :
    (parentBlock 6639980697614 0 1300).all (fun p => coreOnlyCompositeElevenCheck (6639980697614 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_6_parents_1_checked :
    (parentBlock 6639980697614 1300 487).all (fun p => coreOnlyCompositeElevenCheck (6639980697614 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_6_tail_checked : ((candidateParents 6639980697614).drop 1787).all
    (fun p => coreOnlyCompositeElevenCheck (6639980697614 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_6_checked : oneParentCompositeElevenMultiplierCheck 6639980697614 = true := by
  change (candidateParents 6639980697614).all (fun p => coreOnlyCompositeElevenCheck (6639980697614 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 6639980697614) (start := 0) (count := 1300)
      multiplier_6_parents_0_checked
      (checked_parent_block_then_tail (m := 6639980697614) (start := 1300) (count := 487)
        multiplier_6_parents_1_checked
        multiplier_6_tail_checked))

private theorem multiplier_7_parents_0_checked :
    (parentBlock 829997576342 0 1300).all (fun p => coreOnlyCompositeElevenCheck (829997576342 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_7_parents_1_checked :
    (parentBlock 829997576342 1300 1021).all (fun p => coreOnlyCompositeElevenCheck (829997576342 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_7_tail_checked : ((candidateParents 829997576342).drop 2321).all
    (fun p => coreOnlyCompositeElevenCheck (829997576342 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_7_checked : oneParentCompositeElevenMultiplierCheck 829997576342 = true := by
  change (candidateParents 829997576342).all (fun p => coreOnlyCompositeElevenCheck (829997576342 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 829997576342) (start := 0) (count := 1300)
      multiplier_7_parents_0_checked
      (checked_parent_block_then_tail (m := 829997576342) (start := 1300) (count := 1021)
        multiplier_7_parents_1_checked
        multiplier_7_tail_checked))

private theorem multiplier_8_parents_0_checked :
    (parentBlock 633566669054 0 1300).all (fun p => coreOnlyCompositeElevenCheck (633566669054 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_parents_1_checked :
    (parentBlock 633566669054 1300 1090).all (fun p => coreOnlyCompositeElevenCheck (633566669054 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_tail_checked : ((candidateParents 633566669054).drop 2390).all
    (fun p => coreOnlyCompositeElevenCheck (633566669054 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_8_checked : oneParentCompositeElevenMultiplierCheck 633566669054 = true := by
  change (candidateParents 633566669054).all (fun p => coreOnlyCompositeElevenCheck (633566669054 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 633566669054) (start := 0) (count := 1300)
      multiplier_8_parents_0_checked
      (checked_parent_block_then_tail (m := 633566669054) (start := 1300) (count := 1090)
        multiplier_8_parents_1_checked
        multiplier_8_tail_checked))

private theorem multiplier_9_parents_0_checked :
    (parentBlock 519689555726 0 1300).all (fun p => coreOnlyCompositeElevenCheck (519689555726 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_9_parents_1_checked :
    (parentBlock 519689555726 1300 1157).all (fun p => coreOnlyCompositeElevenCheck (519689555726 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_9_tail_checked : ((candidateParents 519689555726).drop 2457).all
    (fun p => coreOnlyCompositeElevenCheck (519689555726 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_9_checked : oneParentCompositeElevenMultiplierCheck 519689555726 = true := by
  change (candidateParents 519689555726).all (fun p => coreOnlyCompositeElevenCheck (519689555726 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 519689555726) (start := 0) (count := 1300)
      multiplier_9_parents_0_checked
      (checked_parent_block_then_tail (m := 519689555726) (start := 1300) (count := 1157)
        multiplier_9_parents_1_checked
        multiplier_9_tail_checked))

private theorem multiplier_10_parents_0_checked :
    (parentBlock 219503472122 0 1300).all (fun p => coreOnlyCompositeElevenCheck (219503472122 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_parents_1_checked :
    (parentBlock 219503472122 1300 1300).all (fun p => coreOnlyCompositeElevenCheck (219503472122 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_parents_2_checked :
    (parentBlock 219503472122 2600 138).all (fun p => coreOnlyCompositeElevenCheck (219503472122 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_tail_checked : ((candidateParents 219503472122).drop 2738).all
    (fun p => coreOnlyCompositeElevenCheck (219503472122 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_10_checked : oneParentCompositeElevenMultiplierCheck 219503472122 = true := by
  change (candidateParents 219503472122).all (fun p => coreOnlyCompositeElevenCheck (219503472122 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 219503472122) (start := 0) (count := 1300)
      multiplier_10_parents_0_checked
      (checked_parent_block_then_tail (m := 219503472122) (start := 1300) (count := 1300)
        multiplier_10_parents_1_checked
        (checked_parent_block_then_tail (m := 219503472122) (start := 2600) (count := 138)
          multiplier_10_parents_2_checked
          multiplier_10_tail_checked)))

private def multiplierBlock_11 : List ℕ :=
  [13802953953379697666985458, 13048104926729510943926258, 1095799913942222842890482,
    1725369221597603030080874, 1631013094500892272103274, 136974987450586935331946,
    22773421016435051166314, 1317035689951773958139138, 1245010302344056144647938,
    104557879464244388659202, 17383762203182467708418, 2172970246966504189754,
    1080312027159349257377522, 1021232464557457521684722, 85764672575909344317938,
    14259209168480310777842, 1782401122738970034026, 1360570168444111292162,
    456295952696918576534534, 431342268368112080572934, 36224786910561208782086,
    6022722388220383309574, 752840288677329602222]

private theorem block_11_checked :
    multiplierBlock_11.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private def multiplierBlock_12 : List ℕ :=
  [574669767264971442614, 471378768212382671366, 9803234226907421605646]

private theorem block_12_checked :
    multiplierBlock_12.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_13_parents_0_checked :
    (parentBlock 519691042574 0 1300).all (fun p => coreOnlyCompositeElevenCheck (519691042574 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_13_parents_1_checked :
    (parentBlock 519691042574 1300 1157).all (fun p => coreOnlyCompositeElevenCheck (519691042574 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_13_tail_checked : ((candidateParents 519691042574).drop 2457).all
    (fun p => coreOnlyCompositeElevenCheck (519691042574 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_13_checked : oneParentCompositeElevenMultiplierCheck 519691042574 = true := by
  change (candidateParents 519691042574).all (fun p => coreOnlyCompositeElevenCheck (519691042574 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 519691042574) (start := 0) (count := 1300)
      multiplier_13_parents_0_checked
      (checked_parent_block_then_tail (m := 519691042574) (start := 1300) (count := 1157)
        multiplier_13_parents_1_checked
        multiplier_13_tail_checked))

private def multiplierBlock_14 : List ℕ :=
  [1080315117965695584462578, 1021235386335335741915378, 85764917951307955134962,
    14259249964521716918258, 1360574061077725959938, 1116024822438280212722,
    471380116841715388934, 13925048800463019626]

private theorem block_14_checked :
    multiplierBlock_14.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_15_parents_0_checked :
    (parentBlock 3930163511054 0 1300).all (fun p => coreOnlyCompositeElevenCheck (3930163511054 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_15_parents_1_checked :
    (parentBlock 3930163511054 1300 609).all (fun p => coreOnlyCompositeElevenCheck (3930163511054 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_15_tail_checked : ((candidateParents 3930163511054).drop 1909).all
    (fun p => coreOnlyCompositeElevenCheck (3930163511054 * p - 1)) = true := by
  decide +kernel

private theorem multiplier_15_checked : oneParentCompositeElevenMultiplierCheck 3930163511054 = true := by
  change (candidateParents 3930163511054).all (fun p => coreOnlyCompositeElevenCheck (3930163511054 * p - 1)) = true
  simpa only [List.drop_zero] using
    (checked_parent_block_then_tail (m := 3930163511054) (start := 0) (count := 1300)
      multiplier_15_parents_0_checked
      (checked_parent_block_then_tail (m := 3930163511054) (start := 1300) (count := 609)
        multiplier_15_parents_1_checked
        multiplier_15_tail_checked))

private def multiplierBlock_16 : List ℕ :=
  [8169883082916910202513138, 648597192268855612105202, 107835577900270357522418,
    13479447061167707131754, 10289341341058083837698, 8439937723099956818162,
    3564812135055964164614, 8439961870024568733938]

private theorem block_16_checked :
    multiplierBlock_16.all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem multiplier_blocks_cover : oneParentCompositeElevenMultipliers 2 =
    [242] ++
      multiplierBlock_1 ++
      multiplierBlock_2 ++
      multiplierBlock_3 ++
      multiplierBlock_4 ++
      [39937402117646] ++
      [6639980697614] ++
      [829997576342] ++
      [633566669054] ++
      [519689555726] ++
      [219503472122] ++
      multiplierBlock_11 ++
      multiplierBlock_12 ++
      [519691042574] ++
      multiplierBlock_14 ++
      [3930163511054] ++
      multiplierBlock_16 := by
  decide +kernel

theorem one_parent_composite_eleven_row_two : oneParentCompositeElevenRow 2 = true := by
  unfold oneParentCompositeElevenRow
  rw [multiplier_blocks_cover]
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_self,
    multiplier_0_checked, block_1_checked, block_2_checked, block_3_checked,
    block_4_checked, multiplier_5_checked, multiplier_6_checked, multiplier_7_checked,
    multiplier_8_checked, multiplier_9_checked, multiplier_10_checked, block_11_checked,
    block_12_checked, multiplier_13_checked, block_14_checked, multiplier_15_checked,
    block_16_checked]

end OMA.Erdos1052Z11NearOneParentCompositeElevenLowRowsTwo
