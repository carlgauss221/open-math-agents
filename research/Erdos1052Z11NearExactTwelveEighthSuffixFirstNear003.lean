import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head20 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨20, by decide +kernel⟩

private theorem head_checked20 : eighthHeadCheck 57541523965341613 25364273089539473407 head20 = true := by
  decide +kernel

private def head21 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨21, by decide +kernel⟩

private theorem head_checked21 : eighthHeadCheck 57541523965341613 25364273089539473407 head21 = true := by
  decide +kernel

private def head22 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨22, by decide +kernel⟩

private theorem head_checked22 : eighthHeadCheck 57541523965341613 25364273089539473407 head22 = true := by
  decide +kernel

private def head23 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨23, by decide +kernel⟩

private theorem head_checked23 : eighthHeadCheck 57541523965341613 25364273089539473407 head23 = true := by
  decide +kernel

private def head24 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨24, by decide +kernel⟩

private theorem head_checked24 : eighthHeadCheck 57541523965341613 25364273089539473407 head24 = true := by
  decide +kernel

private def head25 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨25, by decide +kernel⟩

private theorem head_checked25 : eighthHeadCheck 57541523965341613 25364273089539473407 head25 = true := by
  decide +kernel

private def head26 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨26, by decide +kernel⟩

private theorem head_checked26 : eighthHeadCheck 57541523965341613 25364273089539473407 head26 = true := by
  decide +kernel

private def head27 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨27, by decide +kernel⟩

private theorem head_checked27 : eighthHeadCheck 57541523965341613 25364273089539473407 head27 = true := by
  decide +kernel

private def head28 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨28, by decide +kernel⟩

private theorem head_checked28 : eighthHeadCheck 57541523965341613 25364273089539473407 head28 = true := by
  decide +kernel

private def head29 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨29, by decide +kernel⟩

private theorem head_checked29 : eighthHeadCheck 57541523965341613 25364273089539473407 head29 = true := by
  decide +kernel

private def head30 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨30, by decide +kernel⟩

private theorem head_checked30 : eighthHeadCheck 57541523965341613 25364273089539473407 head30 = true := by
  decide +kernel

private def head31 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨31, by decide +kernel⟩

private theorem head_checked31 : eighthHeadCheck 57541523965341613 25364273089539473407 head31 = true := by
  decide +kernel

private def head32 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨32, by decide +kernel⟩

private theorem head_checked32 : eighthHeadCheck 57541523965341613 25364273089539473407 head32 = true := by
  decide +kernel

private def head33 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨33, by decide +kernel⟩

private theorem head_checked33 : eighthHeadCheck 57541523965341613 25364273089539473407 head33 = true := by
  decide +kernel

private def head34 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨34, by decide +kernel⟩

private theorem head_checked34 : eighthHeadCheck 57541523965341613 25364273089539473407 head34 = true := by
  decide +kernel

private def head35 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨35, by decide +kernel⟩

private theorem head_checked35 : eighthHeadCheck 57541523965341613 25364273089539473407 head35 = true := by
  decide +kernel

private def head36 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨36, by decide +kernel⟩

private theorem head_checked36 : eighthHeadCheck 57541523965341613 25364273089539473407 head36 = true := by
  decide +kernel

private def head37 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨37, by decide +kernel⟩

private theorem head_checked37 : eighthHeadCheck 57541523965341613 25364273089539473407 head37 = true := by
  decide +kernel

private def head38 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨38, by decide +kernel⟩

private theorem head_checked38 : eighthHeadCheck 57541523965341613 25364273089539473407 head38 = true := by
  decide +kernel

theorem firstNear_suffix_slice_003 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 20).take 19).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked20
  · exact head_checked21
  · exact head_checked22
  · exact head_checked23
  · exact head_checked24
  · exact head_checked25
  · exact head_checked26
  · exact head_checked27
  · exact head_checked28
  · exact head_checked29
  · exact head_checked30
  · exact head_checked31
  · exact head_checked32
  · exact head_checked33
  · exact head_checked34
  · exact head_checked35
  · exact head_checked36
  · exact head_checked37
  · exact head_checked38

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
