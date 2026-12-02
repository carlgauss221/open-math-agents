import Erdos1052Z11NearPrimeElevenPeriodicIndexCheck

namespace OMA.Erdos1052Z11NearPrimeElevenPeriodicCount

open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
  (nearPrimeElevenIndexRange nearPrimeElevenIndexRange_length_add)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem middle_block_42191 :
    (nearPrimeElevenIndexRange 42191 1000).length = 35 := by
  decide +kernel

private theorem middle_block_43191 :
    (nearPrimeElevenIndexRange 43191 1000).length = 40 := by
  decide +kernel

private theorem middle_block_44191 :
    (nearPrimeElevenIndexRange 44191 1000).length = 34 := by
  decide +kernel

private theorem middle_block_45191 :
    (nearPrimeElevenIndexRange 45191 1000).length = 36 := by
  decide +kernel

private theorem middle_block_46191 :
    (nearPrimeElevenIndexRange 46191 1000).length = 31 := by
  decide +kernel

private theorem middle_block_47191 :
    (nearPrimeElevenIndexRange 47191 1000).length = 39 := by
  decide +kernel

private theorem middle_block_48191 :
    (nearPrimeElevenIndexRange 48191 1000).length = 36 := by
  decide +kernel

private theorem middle_block_49191 :
    (nearPrimeElevenIndexRange 49191 1000).length = 35 := by
  decide +kernel

private theorem middle_block_50191 :
    (nearPrimeElevenIndexRange 50191 1000).length = 30 := by
  decide +kernel

private theorem middle_block_51191 :
    (nearPrimeElevenIndexRange 51191 1000).length = 34 := by
  decide +kernel

private theorem middle_block_52191 :
    (nearPrimeElevenIndexRange 52191 1000).length = 30 := by
  decide +kernel

private theorem middle_block_53191 :
    (nearPrimeElevenIndexRange 53191 1000).length = 38 := by
  decide +kernel

private theorem middle_block_54191 :
    (nearPrimeElevenIndexRange 54191 1000).length = 38 := by
  decide +kernel

private theorem middle_block_55191 :
    (nearPrimeElevenIndexRange 55191 1000).length = 36 := by
  decide +kernel

private theorem middle_block_56191 :
    (nearPrimeElevenIndexRange 56191 1000).length = 30 := by
  decide +kernel

private theorem middle_block_57191 :
    (nearPrimeElevenIndexRange 57191 1000).length = 32 := by
  decide +kernel

private theorem middle_block_58191 :
    (nearPrimeElevenIndexRange 58191 1000).length = 34 := by
  decide +kernel

private theorem middle_block_59191 :
    (nearPrimeElevenIndexRange 59191 1000).length = 41 := by
  decide +kernel

private theorem middle_block_60191 :
    (nearPrimeElevenIndexRange 60191 1000).length = 32 := by
  decide +kernel

private theorem middle_block_61191 :
    (nearPrimeElevenIndexRange 61191 1000).length = 37 := by
  decide +kernel

private theorem middle_block_62191 :
    (nearPrimeElevenIndexRange 62191 1000).length = 37 := by
  decide +kernel

private theorem middle_block_63191 :
    (nearPrimeElevenIndexRange 63191 1000).length = 43 := by
  decide +kernel

private theorem middle_block_64191 :
    (nearPrimeElevenIndexRange 64191 1000).length = 31 := by
  decide +kernel

private theorem middle_block_65191 :
    (nearPrimeElevenIndexRange 65191 1000).length = 35 := by
  decide +kernel

private theorem middle_block_66191 :
    (nearPrimeElevenIndexRange 66191 1000).length = 34 := by
  decide +kernel

private theorem middle_block_67191 :
    (nearPrimeElevenIndexRange 67191 1000).length = 38 := by
  decide +kernel

private theorem middle_block_68191 :
    (nearPrimeElevenIndexRange 68191 1000).length = 31 := by
  decide +kernel

private theorem middle_block_69191 :
    (nearPrimeElevenIndexRange 69191 1000).length = 31 := by
  decide +kernel

private theorem middle_block_70191 :
    (nearPrimeElevenIndexRange 70191 1000).length = 36 := by
  decide +kernel

private theorem middle_block_71191 :
    (nearPrimeElevenIndexRange 71191 1000).length = 29 := by
  decide +kernel

private theorem middle_block_72191 :
    (nearPrimeElevenIndexRange 72191 1000).length = 33 := by
  decide +kernel

private theorem middle_block_73191 :
    (nearPrimeElevenIndexRange 73191 1000).length = 32 := by
  decide +kernel

private theorem middle_block_74191 :
    (nearPrimeElevenIndexRange 74191 1000).length = 32 := by
  decide +kernel

private theorem middle_block_75191 :
    (nearPrimeElevenIndexRange 75191 1000).length = 28 := by
  decide +kernel

private theorem middle_block_76191 :
    (nearPrimeElevenIndexRange 76191 1000).length = 30 := by
  decide +kernel

private theorem middle_block_77191 :
    (nearPrimeElevenIndexRange 77191 1000).length = 39 := by
  decide +kernel

private theorem middle_block_78191 :
    (nearPrimeElevenIndexRange 78191 1000).length = 33 := by
  decide +kernel

private theorem middle_block_79191 :
    (nearPrimeElevenIndexRange 79191 1000).length = 29 := by
  decide +kernel

private theorem middle_block_80191 :
    (nearPrimeElevenIndexRange 80191 1000).length = 28 := by
  decide +kernel

private theorem middle_block_81191 :
    (nearPrimeElevenIndexRange 81191 1000).length = 37 := by
  decide +kernel

private theorem middle_block_82191 :
    (nearPrimeElevenIndexRange 82191 1000).length = 34 := by
  decide +kernel

private theorem middle_block_83191 :
    (nearPrimeElevenIndexRange 83191 1000).length = 35 := by
  decide +kernel


private theorem middle_count_add (start left right countLeft countRight : ℕ)
    (hLeft : (nearPrimeElevenIndexRange start left).length = countLeft)
    (hRight : (nearPrimeElevenIndexRange (start + left) right).length = countRight) :
    (nearPrimeElevenIndexRange start (left + right)).length = countLeft + countRight :=
  (nearPrimeElevenIndexRange_length_add start left right).trans (congrArg₂ Nat.add hLeft hRight)

private theorem middle_count_42191_2000 :
    (nearPrimeElevenIndexRange 42191 2000).length = 75 :=
  middle_count_add 42191 1000 1000 35 40 middle_block_42191 middle_block_43191

private theorem middle_count_45191_2000 :
    (nearPrimeElevenIndexRange 45191 2000).length = 67 :=
  middle_count_add 45191 1000 1000 36 31 middle_block_45191 middle_block_46191

private theorem middle_count_44191_3000 :
    (nearPrimeElevenIndexRange 44191 3000).length = 101 :=
  middle_count_add 44191 1000 2000 34 67 middle_block_44191 middle_count_45191_2000

private theorem middle_count_42191_5000 :
    (nearPrimeElevenIndexRange 42191 5000).length = 176 :=
  middle_count_add 42191 2000 3000 75 101 middle_count_42191_2000 middle_count_44191_3000

private theorem middle_count_47191_2000 :
    (nearPrimeElevenIndexRange 47191 2000).length = 75 :=
  middle_count_add 47191 1000 1000 39 36 middle_block_47191 middle_block_48191

private theorem middle_count_50191_2000 :
    (nearPrimeElevenIndexRange 50191 2000).length = 64 :=
  middle_count_add 50191 1000 1000 30 34 middle_block_50191 middle_block_51191

private theorem middle_count_49191_3000 :
    (nearPrimeElevenIndexRange 49191 3000).length = 99 :=
  middle_count_add 49191 1000 2000 35 64 middle_block_49191 middle_count_50191_2000

private theorem middle_count_47191_5000 :
    (nearPrimeElevenIndexRange 47191 5000).length = 174 :=
  middle_count_add 47191 2000 3000 75 99 middle_count_47191_2000 middle_count_49191_3000

private theorem middle_count_42191_10000 :
    (nearPrimeElevenIndexRange 42191 10000).length = 350 :=
  middle_count_add 42191 5000 5000 176 174 middle_count_42191_5000 middle_count_47191_5000

private theorem middle_count_52191_2000 :
    (nearPrimeElevenIndexRange 52191 2000).length = 68 :=
  middle_count_add 52191 1000 1000 30 38 middle_block_52191 middle_block_53191

private theorem middle_count_55191_2000 :
    (nearPrimeElevenIndexRange 55191 2000).length = 66 :=
  middle_count_add 55191 1000 1000 36 30 middle_block_55191 middle_block_56191

private theorem middle_count_54191_3000 :
    (nearPrimeElevenIndexRange 54191 3000).length = 104 :=
  middle_count_add 54191 1000 2000 38 66 middle_block_54191 middle_count_55191_2000

private theorem middle_count_52191_5000 :
    (nearPrimeElevenIndexRange 52191 5000).length = 172 :=
  middle_count_add 52191 2000 3000 68 104 middle_count_52191_2000 middle_count_54191_3000

private theorem middle_count_58191_2000 :
    (nearPrimeElevenIndexRange 58191 2000).length = 75 :=
  middle_count_add 58191 1000 1000 34 41 middle_block_58191 middle_block_59191

private theorem middle_count_57191_3000 :
    (nearPrimeElevenIndexRange 57191 3000).length = 107 :=
  middle_count_add 57191 1000 2000 32 75 middle_block_57191 middle_count_58191_2000

private theorem middle_count_61191_2000 :
    (nearPrimeElevenIndexRange 61191 2000).length = 74 :=
  middle_count_add 61191 1000 1000 37 37 middle_block_61191 middle_block_62191

private theorem middle_count_60191_3000 :
    (nearPrimeElevenIndexRange 60191 3000).length = 106 :=
  middle_count_add 60191 1000 2000 32 74 middle_block_60191 middle_count_61191_2000

private theorem middle_count_57191_6000 :
    (nearPrimeElevenIndexRange 57191 6000).length = 213 :=
  middle_count_add 57191 3000 3000 107 106 middle_count_57191_3000 middle_count_60191_3000

private theorem middle_count_52191_11000 :
    (nearPrimeElevenIndexRange 52191 11000).length = 385 :=
  middle_count_add 52191 5000 6000 172 213 middle_count_52191_5000 middle_count_57191_6000

private theorem middle_count_42191_21000 :
    (nearPrimeElevenIndexRange 42191 21000).length = 735 :=
  middle_count_add 42191 10000 11000 350 385 middle_count_42191_10000 middle_count_52191_11000

private theorem middle_count_63191_2000 :
    (nearPrimeElevenIndexRange 63191 2000).length = 74 :=
  middle_count_add 63191 1000 1000 43 31 middle_block_63191 middle_block_64191

private theorem middle_count_66191_2000 :
    (nearPrimeElevenIndexRange 66191 2000).length = 72 :=
  middle_count_add 66191 1000 1000 34 38 middle_block_66191 middle_block_67191

private theorem middle_count_65191_3000 :
    (nearPrimeElevenIndexRange 65191 3000).length = 107 :=
  middle_count_add 65191 1000 2000 35 72 middle_block_65191 middle_count_66191_2000

private theorem middle_count_63191_5000 :
    (nearPrimeElevenIndexRange 63191 5000).length = 181 :=
  middle_count_add 63191 2000 3000 74 107 middle_count_63191_2000 middle_count_65191_3000

private theorem middle_count_68191_2000 :
    (nearPrimeElevenIndexRange 68191 2000).length = 62 :=
  middle_count_add 68191 1000 1000 31 31 middle_block_68191 middle_block_69191

private theorem middle_count_71191_2000 :
    (nearPrimeElevenIndexRange 71191 2000).length = 62 :=
  middle_count_add 71191 1000 1000 29 33 middle_block_71191 middle_block_72191

private theorem middle_count_70191_3000 :
    (nearPrimeElevenIndexRange 70191 3000).length = 98 :=
  middle_count_add 70191 1000 2000 36 62 middle_block_70191 middle_count_71191_2000

private theorem middle_count_68191_5000 :
    (nearPrimeElevenIndexRange 68191 5000).length = 160 :=
  middle_count_add 68191 2000 3000 62 98 middle_count_68191_2000 middle_count_70191_3000

private theorem middle_count_63191_10000 :
    (nearPrimeElevenIndexRange 63191 10000).length = 341 :=
  middle_count_add 63191 5000 5000 181 160 middle_count_63191_5000 middle_count_68191_5000

private theorem middle_count_73191_2000 :
    (nearPrimeElevenIndexRange 73191 2000).length = 64 :=
  middle_count_add 73191 1000 1000 32 32 middle_block_73191 middle_block_74191

private theorem middle_count_76191_2000 :
    (nearPrimeElevenIndexRange 76191 2000).length = 69 :=
  middle_count_add 76191 1000 1000 30 39 middle_block_76191 middle_block_77191

private theorem middle_count_75191_3000 :
    (nearPrimeElevenIndexRange 75191 3000).length = 97 :=
  middle_count_add 75191 1000 2000 28 69 middle_block_75191 middle_count_76191_2000

private theorem middle_count_73191_5000 :
    (nearPrimeElevenIndexRange 73191 5000).length = 161 :=
  middle_count_add 73191 2000 3000 64 97 middle_count_73191_2000 middle_count_75191_3000

private theorem middle_count_79191_2000 :
    (nearPrimeElevenIndexRange 79191 2000).length = 57 :=
  middle_count_add 79191 1000 1000 29 28 middle_block_79191 middle_block_80191

private theorem middle_count_78191_3000 :
    (nearPrimeElevenIndexRange 78191 3000).length = 90 :=
  middle_count_add 78191 1000 2000 33 57 middle_block_78191 middle_count_79191_2000

private theorem middle_count_82191_2000 :
    (nearPrimeElevenIndexRange 82191 2000).length = 69 :=
  middle_count_add 82191 1000 1000 34 35 middle_block_82191 middle_block_83191

private theorem middle_count_81191_3000 :
    (nearPrimeElevenIndexRange 81191 3000).length = 106 :=
  middle_count_add 81191 1000 2000 37 69 middle_block_81191 middle_count_82191_2000

private theorem middle_count_78191_6000 :
    (nearPrimeElevenIndexRange 78191 6000).length = 196 :=
  middle_count_add 78191 3000 3000 90 106 middle_count_78191_3000 middle_count_81191_3000

private theorem middle_count_73191_11000 :
    (nearPrimeElevenIndexRange 73191 11000).length = 357 :=
  middle_count_add 73191 5000 6000 161 196 middle_count_73191_5000 middle_count_78191_6000

private theorem middle_count_63191_21000 :
    (nearPrimeElevenIndexRange 63191 21000).length = 698 :=
  middle_count_add 63191 10000 11000 341 357 middle_count_63191_10000 middle_count_73191_11000

/-- Exactly 1433 admissible prime half-indices lie in [42191, 84191). -/
theorem near_prime_eleven_periodic_count_middle :
    (nearPrimeElevenIndexRange 42191 42000).length = 1433 :=
  middle_count_add 42191 21000 21000 735 698 middle_count_42191_21000 middle_count_63191_21000

#print axioms near_prime_eleven_periodic_count_middle

end OMA.Erdos1052Z11NearPrimeElevenPeriodicCount
