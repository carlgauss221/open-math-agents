import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head196 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨196, by decide +kernel⟩

private theorem head_checked196 : eighthHeadCheck 57541523965341613 40509232342592651263 head196 = true := by
  decide +kernel

private def head197 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨197, by decide +kernel⟩

private theorem head_checked197 : eighthHeadCheck 57541523965341613 40509232342592651263 head197 = true := by
  decide +kernel

private def head198 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨198, by decide +kernel⟩

private theorem head_checked198 : eighthHeadCheck 57541523965341613 40509232342592651263 head198 = true := by
  decide +kernel

private def head199 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨199, by decide +kernel⟩

private theorem head_checked199 : eighthHeadCheck 57541523965341613 40509232342592651263 head199 = true := by
  decide +kernel

private def head200 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨200, by decide +kernel⟩

private theorem head_checked200 : eighthHeadCheck 57541523965341613 40509232342592651263 head200 = true := by
  decide +kernel

private def head201 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨201, by decide +kernel⟩

private theorem head_checked201 : eighthHeadCheck 57541523965341613 40509232342592651263 head201 = true := by
  decide +kernel

private def head202 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨202, by decide +kernel⟩

private theorem head_checked202 : eighthHeadCheck 57541523965341613 40509232342592651263 head202 = true := by
  decide +kernel

private def head203 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨203, by decide +kernel⟩

private theorem head_checked203 : eighthHeadCheck 57541523965341613 40509232342592651263 head203 = true := by
  decide +kernel

private def head204 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨204, by decide +kernel⟩

private theorem head_checked204 : eighthHeadCheck 57541523965341613 40509232342592651263 head204 = true := by
  decide +kernel

private def head205 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨205, by decide +kernel⟩

private theorem head_checked205 : eighthHeadCheck 57541523965341613 40509232342592651263 head205 = true := by
  decide +kernel

private def head206 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨206, by decide +kernel⟩

private theorem head_checked206 : eighthHeadCheck 57541523965341613 40509232342592651263 head206 = true := by
  decide +kernel

private def head207 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨207, by decide +kernel⟩

private theorem head_checked207 : eighthHeadCheck 57541523965341613 40509232342592651263 head207 = true := by
  decide +kernel

private def head208 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨208, by decide +kernel⟩

private theorem head_checked208 : eighthHeadCheck 57541523965341613 40509232342592651263 head208 = true := by
  decide +kernel

private def head209 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨209, by decide +kernel⟩

private theorem head_checked209 : eighthHeadCheck 57541523965341613 40509232342592651263 head209 = true := by
  decide +kernel

private def head210 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨210, by decide +kernel⟩

private theorem head_checked210 : eighthHeadCheck 57541523965341613 40509232342592651263 head210 = true := by
  decide +kernel

private def head211 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨211, by decide +kernel⟩

private theorem head_checked211 : eighthHeadCheck 57541523965341613 40509232342592651263 head211 = true := by
  decide +kernel

private def head212 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨212, by decide +kernel⟩

private theorem head_checked212 : eighthHeadCheck 57541523965341613 40509232342592651263 head212 = true := by
  decide +kernel

private def head213 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨213, by decide +kernel⟩

private theorem head_checked213 : eighthHeadCheck 57541523965341613 40509232342592651263 head213 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_022 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 196).take 18).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked196
  · exact head_checked197
  · exact head_checked198
  · exact head_checked199
  · exact head_checked200
  · exact head_checked201
  · exact head_checked202
  · exact head_checked203
  · exact head_checked204
  · exact head_checked205
  · exact head_checked206
  · exact head_checked207
  · exact head_checked208
  · exact head_checked209
  · exact head_checked210
  · exact head_checked211
  · exact head_checked212
  · exact head_checked213

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
