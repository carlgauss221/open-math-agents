import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head0 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨0, by decide +kernel⟩

private theorem head_checked0 : eighthHeadCheck 57541523968855453 40509232342592651263 head0 = true := by
  decide +kernel

private def head1 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨1, by decide +kernel⟩

private theorem head_checked1 : eighthHeadCheck 57541523968855453 40509232342592651263 head1 = true := by
  decide +kernel

private def head2 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨2, by decide +kernel⟩

private theorem head_checked2 : eighthHeadCheck 57541523968855453 40509232342592651263 head2 = true := by
  decide +kernel

private def head3 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨3, by decide +kernel⟩

private theorem head_checked3 : eighthHeadCheck 57541523968855453 40509232342592651263 head3 = true := by
  decide +kernel

private def head4 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨4, by decide +kernel⟩

private theorem head_checked4 : eighthHeadCheck 57541523968855453 40509232342592651263 head4 = true := by
  decide +kernel

private def head5 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨5, by decide +kernel⟩

private theorem head_checked5 : eighthHeadCheck 57541523968855453 40509232342592651263 head5 = true := by
  decide +kernel

private def head6 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨6, by decide +kernel⟩

private theorem head_checked6 : eighthHeadCheck 57541523968855453 40509232342592651263 head6 = true := by
  decide +kernel

private def head7 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨7, by decide +kernel⟩

private theorem head_checked7 : eighthHeadCheck 57541523968855453 40509232342592651263 head7 = true := by
  decide +kernel

private def head8 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨8, by decide +kernel⟩

private theorem head_checked8 : eighthHeadCheck 57541523968855453 40509232342592651263 head8 = true := by
  decide +kernel

private def head9 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨9, by decide +kernel⟩

private theorem head_checked9 : eighthHeadCheck 57541523968855453 40509232342592651263 head9 = true := by
  decide +kernel

private def head10 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨10, by decide +kernel⟩

private theorem head_checked10 : eighthHeadCheck 57541523968855453 40509232342592651263 head10 = true := by
  decide +kernel

private def head11 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨11, by decide +kernel⟩

private theorem head_checked11 : eighthHeadCheck 57541523968855453 40509232342592651263 head11 = true := by
  decide +kernel

private def head12 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨12, by decide +kernel⟩

private theorem head_checked12 : eighthHeadCheck 57541523968855453 40509232342592651263 head12 = true := by
  decide +kernel

private def head13 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨13, by decide +kernel⟩

private theorem head_checked13 : eighthHeadCheck 57541523968855453 40509232342592651263 head13 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_000 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 0).take 14).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked0
  · exact head_checked1
  · exact head_checked2
  · exact head_checked3
  · exact head_checked4
  · exact head_checked5
  · exact head_checked6
  · exact head_checked7
  · exact head_checked8
  · exact head_checked9
  · exact head_checked10
  · exact head_checked11
  · exact head_checked12
  · exact head_checked13

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
