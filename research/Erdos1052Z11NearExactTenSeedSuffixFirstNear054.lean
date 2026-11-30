import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow263 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨263, by decide +kernel⟩

private theorem seedRow263_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow263 = true := by
  decide +kernel

private def seedRow264 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨264, by decide +kernel⟩

private theorem seedRow264_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow264 = true := by
  decide +kernel

private def seedRow265 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨265, by decide +kernel⟩

private theorem seedRow265_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow265 = true := by
  decide +kernel

private def seedRow266 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨266, by decide +kernel⟩

private theorem seedRow266_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow266 = true := by
  decide +kernel

private def seedRow267 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨267, by decide +kernel⟩

private theorem seedRow267_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow267 = true := by
  decide +kernel

private def seedRow268 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨268, by decide +kernel⟩

private theorem seedRow268_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow268 = true := by
  decide +kernel

private def seedRow269 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨269, by decide +kernel⟩

private theorem seedRow269_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow269 = true := by
  decide +kernel

private def seedRow270 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨270, by decide +kernel⟩

private theorem seedRow270_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow270 = true := by
  decide +kernel

private def seedRow271 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨271, by decide +kernel⟩

private theorem seedRow271_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow271 = true := by
  decide +kernel

private def seedRow272 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨272, by decide +kernel⟩

private theorem seedRow272_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow272 = true := by
  decide +kernel

private def seedRow273 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨273, by decide +kernel⟩

private theorem seedRow273_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow273 = true := by
  decide +kernel

private def seedRow274 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨274, by decide +kernel⟩

private theorem seedRow274_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow274 = true := by
  decide +kernel

private def seedRow275 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨275, by decide +kernel⟩

private theorem seedRow275_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow275 = true := by
  decide +kernel

private def seedRow276 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨276, by decide +kernel⟩

private theorem seedRow276_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow276 = true := by
  decide +kernel

private def seedRow277 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨277, by decide +kernel⟩

private theorem seedRow277_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow277 = true := by
  decide +kernel

private def seedRow278 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨278, by decide +kernel⟩

private theorem seedRow278_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow278 = true := by
  decide +kernel

private def seedRow279 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨279, by decide +kernel⟩

private theorem seedRow279_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow279 = true := by
  decide +kernel

theorem firstNear_suffix_slice_054 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 263).take 17).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow263_checked
  · exact seedRow264_checked
  · exact seedRow265_checked
  · exact seedRow266_checked
  · exact seedRow267_checked
  · exact seedRow268_checked
  · exact seedRow269_checked
  · exact seedRow270_checked
  · exact seedRow271_checked
  · exact seedRow272_checked
  · exact seedRow273_checked
  · exact seedRow274_checked
  · exact seedRow275_checked
  · exact seedRow276_checked
  · exact seedRow277_checked
  · exact seedRow278_checked
  · exact seedRow279_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
