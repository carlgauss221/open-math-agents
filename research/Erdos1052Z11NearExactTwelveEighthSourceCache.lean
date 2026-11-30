import Erdos1052Z11NearExactTwelveEighthSourceCheck00
import Erdos1052Z11NearExactTwelveEighthSourceCheck01
import Erdos1052Z11NearExactTwelveEighthSourceCheck02
import Erdos1052Z11NearExactTwelveEighthSourceCheck03
import Erdos1052Z11NearExactTwelveEighthSourceCheck04
import Erdos1052Z11NearExactTwelveEighthSourceCheck05
import Erdos1052Z11NearExactTwelveEighthSourceCheck06
import Erdos1052Z11NearExactTwelveEighthSourceCheck07
import Erdos1052Z11NearExactTwelveEighthSourceCheck08
import Erdos1052Z11NearExactTwelveEighthSourceCheck09
import Erdos1052Z11NearExactTwelveEighthSourceCheck10
import Erdos1052Z11NearExactTwelveEighthSourceCheck11
import Erdos1052Z11NearExactTwelveEighthSourceCheck12
import Erdos1052Z11NearExactTwelveEighthSourceCheck13
import Erdos1052Z11NearExactTwelveEighthSourceCheck14
import Erdos1052Z11NearExactTwelveEighthSourceCheck15
import Erdos1052Z11NearExactTwelveEighthSourceCheck16
import Erdos1052Z11NearExactTwelveEighthSourceCheck17
import Erdos1052Z11NearExactTwelveEighthSourceCheck18
import Erdos1052Z11NearExactTwelveEighthSourceCheck19
import Erdos1052Z11NearExactTwelveEighthSourceCheck20
import Erdos1052Z11NearExactTwelveEighthSourceCheck21

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)

set_option maxRecDepth 28000

private theorem source_keys_checked :
    eighthSourceKeys.all (fun d=>decide (eighthSourceCheck d)) = true := by
  change (eighthSourceKeys.drop 0).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_00 ?_
  change (eighthSourceKeys.drop 18).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_01 ?_
  change (eighthSourceKeys.drop 36).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_02 ?_
  change (eighthSourceKeys.drop 54).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_03 ?_
  change (eighthSourceKeys.drop 72).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_04 ?_
  change (eighthSourceKeys.drop 90).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_05 ?_
  change (eighthSourceKeys.drop 108).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_06 ?_
  change (eighthSourceKeys.drop 126).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_07 ?_
  change (eighthSourceKeys.drop 144).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_08 ?_
  change (eighthSourceKeys.drop 162).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_09 ?_
  change (eighthSourceKeys.drop 180).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_10 ?_
  change (eighthSourceKeys.drop 198).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_11 ?_
  change (eighthSourceKeys.drop 216).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_12 ?_
  change (eighthSourceKeys.drop 234).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_13 ?_
  change (eighthSourceKeys.drop 252).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_14 ?_
  change (eighthSourceKeys.drop 270).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_15 ?_
  change (eighthSourceKeys.drop 288).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_16 ?_
  change (eighthSourceKeys.drop 306).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_17 ?_
  change (eighthSourceKeys.drop 324).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_18 ?_
  change (eighthSourceKeys.drop 342).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_19 ?_
  change (eighthSourceKeys.drop 360).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_20 ?_
  change (eighthSourceKeys.drop 378).all (fun d=>decide (eighthSourceCheck d)) = true
  refine source_checks_of_slice eighth_source_cache_group_21 ?_
  change (eighthSourceKeys.drop 396).all (fun d=>decide (eighthSourceCheck d)) = true
  decide +kernel

private theorem base_covered {b c d : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ beforeSixthTable b c) : d ∈ eighthSourceKeys := by
  have hChecked : (beforeSixthList b c).all (fun x=>decide (x ∈ eighthSourceKeys)) = true := by
    simp only [partners,closePrimes,Finset.mem_insert,Finset.mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hChecked d (List.mem_toFinset.mp hd))

theorem eighth_source_cache_covers {b c d : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ beforeSixthTable b c) : eighthSourceCheck d :=
  of_decide_eq_true (List.all_eq_true.mp source_keys_checked d (base_covered hb hc hd))

#print axioms eighth_source_cache_covers

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
