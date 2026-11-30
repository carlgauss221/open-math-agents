import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head8 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨8, by decide +kernel⟩

private theorem head_checked8 : eighthHeadCheck 57541523965341613 40509232342592651263 head8 = true := by
  decide +kernel

private def head9 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨9, by decide +kernel⟩

private theorem head_checked9 : eighthHeadCheck 57541523965341613 40509232342592651263 head9 = true := by
  decide +kernel

private def head10 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨10, by decide +kernel⟩

private theorem head_checked10 : eighthHeadCheck 57541523965341613 40509232342592651263 head10 = true := by
  decide +kernel

private def head11 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨11, by decide +kernel⟩

private theorem head_checked11 : eighthHeadCheck 57541523965341613 40509232342592651263 head11 = true := by
  decide +kernel

private def head12 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨12, by decide +kernel⟩

private theorem head_checked12 : eighthHeadCheck 57541523965341613 40509232342592651263 head12 = true := by
  decide +kernel

private def head13 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨13, by decide +kernel⟩

private theorem head_checked13 : eighthHeadCheck 57541523965341613 40509232342592651263 head13 = true := by
  decide +kernel

private def head14 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨14, by decide +kernel⟩

private theorem head_checked14 : eighthHeadCheck 57541523965341613 40509232342592651263 head14 = true := by
  decide +kernel

private def head15 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨15, by decide +kernel⟩

private theorem head_checked15 : eighthHeadCheck 57541523965341613 40509232342592651263 head15 = true := by
  decide +kernel

private def head16 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨16, by decide +kernel⟩

private theorem head_checked16 : eighthHeadCheck 57541523965341613 40509232342592651263 head16 = true := by
  decide +kernel

private def head17 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨17, by decide +kernel⟩

private theorem head_checked17 : eighthHeadCheck 57541523965341613 40509232342592651263 head17 = true := by
  decide +kernel

private def head18 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨18, by decide +kernel⟩

private theorem head_checked18 : eighthHeadCheck 57541523965341613 40509232342592651263 head18 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_001 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 8).take 11).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked8
  · exact head_checked9
  · exact head_checked10
  · exact head_checked11
  · exact head_checked12
  · exact head_checked13
  · exact head_checked14
  · exact head_checked15
  · exact head_checked16
  · exact head_checked17
  · exact head_checked18

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
