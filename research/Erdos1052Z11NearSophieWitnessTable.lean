import Erdos1052Z11NearSophieWitnessRows000
import Erdos1052Z11NearSophieWitnessRows001
import Erdos1052Z11NearSophieWitnessRows002
import Erdos1052Z11NearSophieWitnessRows003
import Erdos1052Z11NearSophieWitnessRows004
import Erdos1052Z11NearSophieWitnessRows005
import Erdos1052Z11NearSophieWitnessRows006
import Erdos1052Z11NearSophieWitnessRows007
import Erdos1052Z11NearSophieWitnessRows008
import Erdos1052Z11NearSophieWitnessRows009
import Erdos1052Z11NearSophieWitnessRows010
import Erdos1052Z11NearSophieWitnessRows011
import Erdos1052Z11NearSophieWitnessRows012
import Erdos1052Z11NearSophieWitnessRows013
import Erdos1052Z11NearSophieWitnessRows014
import Erdos1052Z11NearSophieWitnessRows015
import Erdos1052Z11NearSophieWitnessRows016
import Erdos1052Z11NearSophieWitnessRows017
import Erdos1052Z11NearSophieWitnessRows018
import Erdos1052Z11NearSophieWitnessRows019
import Erdos1052Z11NearSophieWitnessRows020
import Erdos1052Z11NearSophieWitnessRows021
import Erdos1052Z11NearSophieWitnessRows022
import Erdos1052Z11NearSophieWitnessRows023
import Erdos1052Z11NearSophieWitnessRows024
import Erdos1052Z11NearSophieWitnessRows025
import Erdos1052Z11NearSophieWitnessRows026
import Erdos1052Z11NearSophieWitnessRows027
import Erdos1052Z11NearSophieWitnessRows028
import Erdos1052Z11NearSophieWitnessRows029
import Erdos1052Z11NearSophieWitnessRows030
import Erdos1052Z11NearSophieWitnessRows031
import Erdos1052Z11NearSophieWitnessRows032
import Erdos1052Z11NearSophieWitnessRows033
import Erdos1052Z11NearSophieWitnessRows034
import Erdos1052Z11NearSophieWitnessRows035
import Erdos1052Z11NearSophieWitnessRows036
import Erdos1052Z11NearSophieWitnessRows037
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11NearExactTenSeedCoreTree
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate (farMiddleBinarySurvivors)
open OMA.Erdos1052Z11FarHighBinaryDivisorCertificate (farHighBinarySurvivors)
open OMA.Erdos1052Z11NearUpperBinaryDivisorCertificate (nearUpperBinarySurvivors)
open private earlyBinaryHalfIndices from Erdos1052Z11NearEighteenBinaryHalfCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def witnessBatches : List (List (ℕ × Bool × ℕ)) := [
  witnessRows000, witnessRows001, witnessRows002, witnessRows003, witnessRows004, witnessRows005,
  witnessRows006, witnessRows007, witnessRows008, witnessRows009, witnessRows010, witnessRows011,
  witnessRows012, witnessRows013, witnessRows014, witnessRows015, witnessRows016, witnessRows017,
  witnessRows018, witnessRows019, witnessRows020, witnessRows021, witnessRows022, witnessRows023,
  witnessRows024, witnessRows025, witnessRows026, witnessRows027, witnessRows028, witnessRows029,
  witnessRows030, witnessRows031, witnessRows032, witnessRows033, witnessRows034, witnessRows035,
  witnessRows036, witnessRows037
]

private theorem batches_checked : witnessBatches.all (fun rows =>
    rows.all (fun row => sophieSuccessorRowCheck row.1 row.2.1 row.2.2)) = true := by
  simp only [witnessBatches, List.all_cons, witnessRows000_checked, witnessRows001_checked, witnessRows002_checked, witnessRows003_checked,
    witnessRows004_checked, witnessRows005_checked, witnessRows006_checked, witnessRows007_checked,
    witnessRows008_checked, witnessRows009_checked, witnessRows010_checked, witnessRows011_checked,
    witnessRows012_checked, witnessRows013_checked, witnessRows014_checked, witnessRows015_checked,
    witnessRows016_checked, witnessRows017_checked, witnessRows018_checked, witnessRows019_checked,
    witnessRows020_checked, witnessRows021_checked, witnessRows022_checked, witnessRows023_checked,
    witnessRows024_checked, witnessRows025_checked, witnessRows026_checked, witnessRows027_checked,
    witnessRows028_checked, witnessRows029_checked, witnessRows030_checked, witnessRows031_checked,
    witnessRows032_checked, witnessRows033_checked, witnessRows034_checked, witnessRows035_checked,
    witnessRows036_checked, witnessRows037_checked, Bool.true_and, List.all_nil]

private def witnessTree : CoreTree := .branch 796 33529 (.branch 398 23819 (.branch 199 19571 (.branch 99 16481 (.branch 49 15233 (.branch 24 14699 (.branch 12 14411 (.leaf [
  14243, 14249, 14251, 14321, 14387, 14401
]) (.leaf [
  14411, 14419, 14449, 14563, 14627, 14657
])) (.branch 12 14891 (.leaf [
  14699, 14731, 14737, 14753, 14771, 14779
]) (.leaf [
  14891, 14929, 14939, 14947, 15017, 15107
]))) (.branch 25 15889 (.branch 12 15467 (.leaf [
  15233, 15289, 15299, 15331, 15401, 15427
]) (.leaf [
  15467, 15497, 15641, 15667, 15739, 15859
])) (.branch 13 16187 (.leaf [
  15889, 15937, 16033, 16057, 16067, 16073
]) (.leaf [
  16187, 16217, 16267, 16363, 16369, 16417,
  16451
])))) (.branch 50 17921 (.branch 25 17401 (.branch 12 16979 (.leaf [
  16481, 16619, 16649, 16747, 16787, 16811
]) (.leaf [
  16979, 16987, 16993, 17011, 17107, 17377
])) (.branch 13 17579 (.leaf [
  17401, 17417, 17467, 17483, 17489, 17497
]) (.leaf [
  17579, 17657, 17683, 17707, 17761, 17827,
  17881
]))) (.branch 25 18691 (.branch 12 18371 (.leaf [
  17921, 18097, 18121, 18169, 18211, 18257
]) (.leaf [
  18371, 18433, 18457, 18521, 18587, 18593
])) (.branch 13 19073 (.leaf [
  18691, 18713, 18947, 18979, 19009, 19051
]) (.leaf [
  19073, 19211, 19249, 19259, 19403, 19457,
  19507
]))))) (.branch 100 21611 (.branch 50 20681 (.branch 25 19961 (.branch 12 19777 (.leaf [
  19571, 19577, 19603, 19739, 19753, 19763
]) (.leaf [
  19777, 19793, 19819, 19867, 19891, 19937
])) (.branch 13 20147 (.leaf [
  19961, 20051, 20089, 20113, 20123, 20129
]) (.leaf [
  20147, 20353, 20393, 20483, 20521, 20563,
  20611
]))) (.branch 25 21067 (.branch 12 20873 (.leaf [
  20681, 20747, 20753, 20809, 20849, 20857
]) (.leaf [
  20873, 20921, 20939, 20947, 21017, 21019
])) (.branch 13 21227 (.leaf [
  21067, 21107, 21121, 21179, 21193, 21211
]) (.leaf [
  21227, 21323, 21419, 21481, 21563, 21577,
  21601
])))) (.branch 50 22739 (.branch 25 22091 (.branch 12 21817 (.leaf [
  21611, 21617, 21649, 21683, 21713, 21739
]) (.leaf [
  21817, 21841, 21881, 21937, 21977, 22003
])) (.branch 13 22441 (.leaf [
  22091, 22153, 22273, 22283, 22291, 22409
]) (.leaf [
  22441, 22481, 22483, 22531, 22571, 22643,
  22691
]))) (.branch 25 23291 (.branch 12 23027 (.leaf [
  22739, 22769, 22811, 22817, 22859, 22961
]) (.leaf [
  23027, 23081, 23099, 23203, 23227, 23251
])) (.branch 13 23603 (.leaf [
  23291, 23297, 23321, 23497, 23531, 23539
]) (.leaf [
  23603, 23609, 23627, 23633, 23747, 23753,
  23801
])))))) (.branch 199 28817 (.branch 99 26267 (.branch 49 25339 (.branch 24 24889 (.branch 12 24371 (.leaf [
  23819, 23971, 24043, 24049, 24179, 24329
]) (.leaf [
  24371, 24379, 24419, 24659, 24697, 24809
])) (.branch 12 25097 (.leaf [
  24889, 24907, 24971, 24977, 25033, 25057
]) (.leaf [
  25097, 25121, 25163, 25219, 25243, 25307
]))) (.branch 25 25939 (.branch 12 25763 (.leaf [
  25339, 25577, 25603, 25657, 25667, 25747
]) (.leaf [
  25763, 25793, 25801, 25841, 25873, 25913
])) (.branch 13 26099 (.leaf [
  25939, 25969, 26003, 26017, 26041, 26083
]) (.leaf [
  26099, 26107, 26113, 26161, 26177, 26203,
  26209
])))) (.branch 50 27529 (.branch 25 26921 (.branch 12 26539 (.leaf [
  26267, 26297, 26387, 26449, 26459, 26489
]) (.leaf [
  26539, 26627, 26681, 26801, 26849, 26891
])) (.branch 13 27211 (.leaf [
  26921, 26947, 27011, 27017, 27059, 27067
]) (.leaf [
  27211, 27281, 27299, 27329, 27361, 27409,
  27449
]))) (.branch 25 28307 (.branch 12 27961 (.leaf [
  27529, 27673, 27689, 27803, 27809, 27947
]) (.leaf [
  27961, 28019, 28201, 28211, 28283, 28289
])) (.branch 13 28579 (.leaf [
  28307, 28387, 28499, 28513, 28547, 28571
]) (.leaf [
  28579, 28627, 28643, 28649, 28657, 28771,
  28793
]))))) (.branch 100 31249 (.branch 50 30137 (.branch 25 29297 (.branch 12 29129 (.leaf [
  28817, 28843, 28921, 28961, 28979, 29027
]) (.leaf [
  29129, 29147, 29153, 29179, 29201, 29209
])) (.branch 13 29633 (.leaf [
  29297, 29339, 29387, 29401, 29411, 29587
]) (.leaf [
  29633, 29683, 29753, 29833, 29867, 29921,
  30097
]))) (.branch 25 30763 (.branch 12 30467 (.leaf [
  30137, 30161, 30203, 30241, 30259, 30403
]) (.leaf [
  30467, 30497, 30593, 30643, 30707, 30713
])) (.branch 13 30931 (.leaf [
  30763, 30803, 30809, 30841, 30859, 30881
]) (.leaf [
  30931, 30971, 30977, 31091, 31121, 31153,
  31193
])))) (.branch 50 32369 (.branch 25 31667 (.branch 12 31379 (.leaf [
  31249, 31259, 31267, 31307, 31321, 31337
]) (.leaf [
  31379, 31393, 31513, 31601, 31627, 31643
])) (.branch 13 32003 (.leaf [
  31667, 31699, 31721, 31729, 31817, 31883
]) (.leaf [
  32003, 32057, 32089, 32099, 32233, 32251,
  32363
]))) (.branch 25 32779 (.branch 12 32603 (.leaf [
  32369, 32467, 32491, 32497, 32561, 32579
]) (.leaf [
  32603, 32609, 32611, 32633, 32713, 32771
])) (.branch 13 33113 (.leaf [
  32779, 32801, 32843, 32987, 33049, 33073
]) (.leaf [
  33113, 33161, 33203, 33211, 33329, 33353,
  33457
]))))))) (.branch 398 42649 (.branch 199 38153 (.branch 99 35801 (.branch 49 34649 (.branch 24 33923 (.branch 12 33739 (.leaf [
  33529, 33547, 33587, 33601, 33641, 33721
]) (.leaf [
  33739, 33809, 33827, 33851, 33857, 33889
])) (.branch 12 34171 (.leaf [
  33923, 33931, 33937, 34019, 34123, 34129
]) (.leaf [
  34171, 34217, 34267, 34273, 34337, 34361
]))) (.branch 25 35027 (.branch 12 34819 (.leaf [
  34649, 34651, 34667, 34721, 34739, 34763
]) (.leaf [
  34819, 34841, 34883, 34913, 34939, 34961
])) (.branch 13 35507 (.leaf [
  35027, 35171, 35323, 35339, 35393, 35491
]) (.leaf [
  35507, 35521, 35531, 35603, 35729, 35753,
  35771
])))) (.branch 50 36931 (.branch 25 36307 (.branch 12 36073 (.leaf [
  35801, 35923, 35963, 35969, 35993, 36011
]) (.leaf [
  36073, 36097, 36137, 36217, 36241, 36299
])) (.branch 13 36691 (.leaf [
  36307, 36353, 36451, 36497, 36563, 36587
]) (.leaf [
  36691, 36697, 36793, 36809, 36857, 36899,
  36913
]))) (.branch 25 37483 (.branch 12 37243 (.leaf [
  36931, 36979, 37049, 37097, 37123, 37217
]) (.leaf [
  37243, 37273, 37307, 37337, 37369, 37379
])) (.branch 13 37571 (.leaf [
  37483, 37489, 37507, 37537, 37547, 37561
]) (.leaf [
  37571, 37619, 37811, 37889, 37907, 37987,
  37993
]))))) (.branch 100 40763 (.branch 50 39241 (.branch 25 38867 (.branch 12 38611 (.leaf [
  38153, 38201, 38281, 38371, 38393, 38449
]) (.leaf [
  38611, 38651, 38699, 38723, 38737, 38803
])) (.branch 13 38993 (.leaf [
  38867, 38891, 38921, 38953, 38971, 38977
]) (.leaf [
  38993, 39019, 39043, 39097, 39163, 39209,
  39227
]))) (.branch 25 39929 (.branch 12 39499 (.leaf [
  39241, 39251, 39323, 39371, 39419, 39443
]) (.leaf [
  39499, 39667, 39761, 39827, 39857, 39883
])) (.branch 13 40387 (.leaf [
  39929, 39979, 40129, 40241, 40283, 40289
]) (.leaf [
  40387, 40427, 40433, 40507, 40531, 40577,
  40609
])))) (.branch 50 41851 (.branch 25 41281 (.branch 12 41017 (.leaf [
  40763, 40771, 40819, 40883, 40961, 41011
]) (.leaf [
  41017, 41057, 41131, 41179, 41233, 41243
])) (.branch 13 41627 (.leaf [
  41281, 41299, 41387, 41411, 41491, 41513
]) (.leaf [
  41627, 41659, 41761, 41771, 41777, 41809,
  41849
]))) (.branch 25 42283 (.branch 12 42131 (.leaf [
  41851, 41947, 41953, 42019, 42043, 42089
]) (.leaf [
  42131, 42139, 42187, 42209, 42257, 42281
])) (.branch 13 42403 (.leaf [
  42283, 42307, 42323, 42331, 42337, 42379
]) (.leaf [
  42403, 42443, 42451, 42499, 42571, 42641,
  42643
])))))) (.branch 199 48163 (.branch 99 45433 (.branch 49 44249 (.branch 24 43457 (.branch 12 43067 (.leaf [
  42649, 42683, 42787, 42937, 42953, 43003
]) (.leaf [
  43067, 43201, 43291, 43321, 43331, 43411
])) (.branch 12 43793 (.leaf [
  43457, 43499, 43579, 43649, 43651, 43777
]) (.leaf [
  43793, 43867, 43889, 44027, 44041, 44131
]))) (.branch 25 44867 (.branch 12 44507 (.leaf [
  44249, 44257, 44267, 44281, 44483, 44497
]) (.leaf [
  44507, 44579, 44651, 44683, 44699, 44819
])) (.branch 13 45131 (.leaf [
  44867, 44939, 44963, 44987, 45083, 45121
]) (.leaf [
  45131, 45161, 45259, 45281, 45307, 45329,
  45361
])))) (.branch 50 46649 (.branch 25 46051 (.branch 12 45779 (.leaf [
  45433, 45491, 45497, 45641, 45691, 45737
]) (.leaf [
  45779, 45817, 45827, 45833, 45953, 46049
])) (.branch 13 46451 (.leaf [
  46051, 46099, 46219, 46273, 46337, 46441
]) (.leaf [
  46451, 46499, 46523, 46601, 46619, 46633,
  46643
]))) (.branch 25 47419 (.branch 12 47137 (.leaf [
  46649, 46811, 47017, 47041, 47057, 47123
]) (.leaf [
  47137, 47147, 47161, 47353, 47363, 47417
])) (.branch 13 47713 (.leaf [
  47419, 47441, 47459, 47491, 47609, 47659
]) (.leaf [
  47713, 47843, 47857, 47881, 47939, 48073,
  48121
]))))) (.branch 100 50993 (.branch 50 49499 (.branch 25 48883 (.branch 12 48491 (.leaf [
  48163, 48193, 48259, 48353, 48409, 48449
]) (.leaf [
  48491, 48497, 48563, 48673, 48731, 48859
])) (.branch 13 49123 (.leaf [
  48883, 48889, 49019, 49043, 49057, 49081
]) (.leaf [
  49123, 49171, 49193, 49201, 49417, 49451,
  49481
]))) (.branch 25 50129 (.branch 12 49787 (.leaf [
  49499, 49529, 49531, 49547, 49627, 49667
]) (.leaf [
  49787, 49891, 49921, 49937, 49993, 50051
])) (.branch 13 50539 (.leaf [
  50129, 50153, 50377, 50387, 50441, 50459
]) (.leaf [
  50539, 50587, 50707, 50723, 50777, 50867,
  50873
])))) (.branch 50 52321 (.branch 25 51691 (.branch 12 51427 (.leaf [
  50993, 51001, 51137, 51203, 51217, 51257
]) (.leaf [
  51427, 51449, 51473, 51521, 51563, 51577
])) (.branch 13 51977 (.leaf [
  51691, 51713, 51803, 51827, 51859, 51929
]) (.leaf [
  51977, 52027, 52057, 52067, 52153, 52201,
  52291
]))) (.branch 25 53633 (.branch 12 52747 (.leaf [
  52321, 52361, 52363, 52379, 52673, 52721
]) (.leaf [
  52747, 52769, 53147, 53161, 53419, 53609
])) (.branch 13 54371 (.leaf [
  53633, 53731, 53897, 54091, 54193, 54251
]) (.leaf [
  54371, 54401, 54403, 54409, 54419, 54563,
  54721
])))))))

private theorem tree_values : witnessTree.toList = witnessBatches.flatten.map Prod.fst := by
  decide +kernel

private def coveredByWitness (s : ℕ) : Bool :=
  decide (s = 16193 ∨ s = 49537) || witnessTree.contains s

private theorem middle_covered : farMiddleBinarySurvivors.all coveredByWitness = true := by
  decide +kernel

private theorem high_covered : farHighBinarySurvivors.all coveredByWitness = true := by
  decide +kernel

private theorem upper_covered : nearUpperBinarySurvivors.all coveredByWitness = true := by
  decide +kernel

private theorem indices_covered :
    (farMiddleBinarySurvivors ++ (farHighBinarySurvivors ++ nearUpperBinarySurvivors)).all coveredByWitness = true := by
  simp only [List.all_append,middle_covered,high_covered,upper_covered,Bool.true_and]

/-- Every retained index uses an earlier certificate, a separate exact check,
or a checked small divisor of the successor of a selected block. -/
theorem near_half_index_sophie_witness_cases {s : ℕ}
    (hs : s ∈ nearEighteenBinaryHalfIndices) :
    s ∈ earlyBinaryHalfIndices ∨ s = 16193 ∨ s = 49537 ∨
      ∃ sign r, sophieSuccessorRowCheck s sign r = true := by
  rw [nearEighteenBinaryHalfIndices] at hs
  rcases List.mem_append.mp hs with hEarly | hRemaining
  · exact Or.inl hEarly
  have hCovered := List.all_eq_true.mp indices_covered s hRemaining
  rcases Bool.or_eq_true_iff.mp hCovered with hSpecial | hTree
  · exact Or.inr ((of_decide_eq_true hSpecial : s = 16193 ∨ s = 49537).imp_right Or.inl)
  have hsTree := CoreTree.mem_of_contains hTree
  rw [tree_values] at hsTree
  obtain ⟨⟨j, sign, r⟩, hRow, hEq⟩ := List.mem_map.mp hsTree
  subst s
  obtain ⟨rows, hRows, hMem⟩ := List.mem_flatten.mp hRow
  exact Or.inr (Or.inr (Or.inr ⟨sign,r,List.all_eq_true.mp (List.all_eq_true.mp batches_checked rows hRows) _ hMem⟩))

#print axioms near_half_index_sophie_witness_cases

end OMA.Erdos1052Z11NearSophieWitnessTable
