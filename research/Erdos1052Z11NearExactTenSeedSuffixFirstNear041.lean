import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow183 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨183, by decide +kernel⟩

private theorem seedRow183_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow183 = true := by
  decide +kernel

private def seedRow184 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨184, by decide +kernel⟩

private theorem seedRow184_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow184 = true := by
  decide +kernel

private def seedRow185 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨185, by decide +kernel⟩

private theorem seedRow185_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow185 = true := by
  decide +kernel

private def seedRow186 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨186, by decide +kernel⟩

private theorem seedRow186_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow186 = true := by
  decide +kernel

private def seedRow187 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨187, by decide +kernel⟩

private theorem seedRow187_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow187 = true := by
  decide +kernel

private def seedRow188 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨188, by decide +kernel⟩

private theorem seedRow188_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow188 = true := by
  decide +kernel

private def seedRow189 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨189, by decide +kernel⟩

private theorem seedRow189_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow189 = true := by
  decide +kernel

private def seedRow190 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨190, by decide +kernel⟩

private theorem seedRow190_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow190 = true := by
  decide +kernel

private def seedRow191 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨191, by decide +kernel⟩

private theorem seedRow191_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow191 = true := by
  decide +kernel

theorem firstNear_suffix_slice_041 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 183).take 9).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow183_checked
  · exact seedRow184_checked
  · exact seedRow185_checked
  · exact seedRow186_checked
  · exact seedRow187_checked
  · exact seedRow188_checked
  · exact seedRow189_checked
  · exact seedRow190_checked
  · exact seedRow191_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
