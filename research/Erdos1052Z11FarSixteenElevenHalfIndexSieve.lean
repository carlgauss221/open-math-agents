import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Image
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

-- The second column contains a small divisor. Zero marks an index retained by the sieve.
private def halfIndexData : List (ℕ × ℕ) :=
  [
    (419, 0), (421, 0), (431, 39591661), (433, 1733),
    (439, 146033358781), (443, 50686289), (449, 0), (457, 0),
    (461, 486817), (463, 174515813), (467, 9341), (479, 5749),
    (487, 1949), (491, 32764027381), (499, 1997), (503, 0),
    (509, 4073), (521, 0), (523, 6277), (541, 25969),
    (547, 144409), (557, 3728045495389), (563, 13513), (569, 0),
    (571, 97945799801), (577, 2309), (587, 0), (593, 323377133),
    (599, 431754409), (601, 7213), (607, 0), (613, 0),
    (617, 2317453), (619, 2477), (631, 55529), (641, 0),
    (643, 7717), (647, 0), (653, 39181), (659, 12352297),
    (661, 193013), (673, 11284704883957), (677, 460242258869), (683, 57373),
    (691, 8293), (701, 22433), (709, 2837), (719, 6416729881),
    (727, 118675481), (733, 601061), (739, 186229), (743, 205069),
    (751, 13692233), (757, 2464793), (761, 14991701), (769, 141497),
    (773, 5630533), (787, 0), (797, 30945917), (809, 6473),
    (811, 0), (821, 146233237), (823, 0), (827, 0),
    (829, 0), (839, 0), (853, 481093), (857, 6857),
    (859, 474169), (863, 0), (877, 25511448797117), (881, 628311581),
    (883, 3533), (887, 124181), (907, 2013541), (911, 235945357),
    (919, 66169), (929, 11149), (937, 16854757), (941, 7529),
    (947, 79549), (953, 0), (967, 25706729), (971, 19421),
    (977, 0), (983, 49621841), (991, 3567601), (997, 3989),
    (1009, 423781), (1013, 20261), (1019, 1088293), (1021, 53093),
    (1031, 2643327289), (1033, 4133), (1039, 4157), (1049, 3784793),
    (1051, 92489), (1061, 0), (1063, 4253), (1069, 1217537361857),
    (1087, 2073997), (1091, 52369), (1093, 4373), (1097, 0),
    (1103, 114713), (1109, 13309), (1117, 9248761), (1123, 13477),
    (1129, 4517), (1151, 12983281), (1153, 11027293), (1163, 711757),
    (1171, 737847101), (1181, 0), (1187, 9497), (1193, 7138057813),
    (1201, 224654257), (1213, 43669), (1217, 2434001), (1223, 0),
    (1229, 0), (1231, 34469), (1237, 49481), (1249, 674461),
    (1259, 57949253), (1277, 25541), (1279, 0), (1283, 0),
    (1289, 134710813), (1291, 232381), (1297, 5189), (1301, 10855606312697),
    (1303, 1282153), (1307, 1800047453), (1319, 42719773), (1321, 258917),
    (1327, 5309), (1361, 0), (1367, 10937), (1373, 545844389),
    (1381, 168259647953)
  ]

/-- Prime half-indices retained by the finite small-divisor sieve. -/
def elevenSurvivors : Finset ℕ :=
  ((halfIndexData.filter fun row => row.2 == 0).map Prod.fst).toFinset

private def coversIndex (t : ℕ) : Bool :=
  ((List.range' 2 36).any (fun d => t % d == 0)) || (halfIndexData.any fun row => row.1 == t)

private theorem covered_of_interval {t start count : ℕ}
    (hFloor : 419 ≤ t) (hLo : start ≤ t) (hHi : t < start + count) (ht : t.Prime)
    (hCheck : (List.range' start count).all coversIndex = true) :
    t ∈ halfIndexData.map Prod.fst := by
  have hMem : t ∈ List.range' start count := List.mem_range'_1.mpr ⟨hLo, hHi⟩
  have hChecked := List.all_eq_true.mp hCheck t hMem
  rcases Bool.or_eq_true_iff.mp hChecked with hComposite | hIndex
  · obtain ⟨d, hd, hDvd⟩ := List.any_eq_true.mp hComposite
    obtain ⟨hdLo, hdHi⟩ := List.mem_range'_1.mp hd
    have hDvd' : d ∣ t := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hDvd)
    rcases (Nat.dvd_prime ht).mp hDvd' with hOne | hSelf <;> omega
  · obtain ⟨row, hRow, hEq⟩ := List.any_eq_true.mp hIndex
    exact List.mem_map.mpr ⟨row, hRow, beq_iff_eq.mp hEq⟩

private theorem cover_0 : (List.range' 419 128).all coversIndex = true := by
  decide +kernel

private theorem cover_1 : (List.range' 547 128).all coversIndex = true := by
  decide +kernel

private theorem cover_2 : (List.range' 675 128).all coversIndex = true := by
  decide +kernel

private theorem cover_3 : (List.range' 803 128).all coversIndex = true := by
  decide +kernel

private theorem cover_4 : (List.range' 931 128).all coversIndex = true := by
  decide +kernel

private theorem cover_5 : (List.range' 1059 128).all coversIndex = true := by
  decide +kernel

private theorem cover_6 : (List.range' 1187 128).all coversIndex = true := by
  decide +kernel

private theorem cover_7 : (List.range' 1315 67).all coversIndex = true := by
  decide +kernel

private theorem prime_covered {t : ℕ} (ht : t.Prime) (hLo : 419 ≤ t) (hHi : t < 1382) :
    t ∈ halfIndexData.map Prod.fst := by
  by_cases h0 : t < 547
  · exact covered_of_interval hLo hLo h0 ht cover_0
  by_cases h1 : t < 675
  · exact covered_of_interval hLo (by omega) h1 ht cover_1
  by_cases h2 : t < 803
  · exact covered_of_interval hLo (by omega) h2 ht cover_2
  by_cases h3 : t < 931
  · exact covered_of_interval hLo (by omega) h3 ht cover_3
  by_cases h4 : t < 1059
  · exact covered_of_interval hLo (by omega) h4 ht cover_4
  by_cases h5 : t < 1187
  · exact covered_of_interval hLo (by omega) h5 ht cover_5
  by_cases h6 : t < 1315
  · exact covered_of_interval hLo (by omega) h6 ht cover_6
  exact covered_of_interval hLo (by omega) hHi ht cover_7

private def verifiesRow (row : ℕ × ℕ) : Bool :=
  decide (row.2 = 0 ∨
    (1 < row.2 ∧ row.2 < 10 ^ 19 ∧
      squarePower (122 * row.2) 11 12 (2 * row.1) + 1 = 122 * row.2))

private theorem verified_rows : halfIndexData.all verifiesRow = true := by
  decide +kernel

/-- A prime half-index in the specified window survives the sieve or has a
certified divisor of its normalized eleven seed below the cutoff. -/
theorem far_sixteen_eleven_half_index_survivors {t : ℕ}
    (ht : t.Prime) (hLo : 419 ≤ t) (hHi : t < 1382) :
    t ∈ elevenSurvivors ∨
      ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (1 + 11 ^ (2 * t)) / 122 := by
  obtain ⟨⟨i, d⟩, hRow, hEq⟩ := List.mem_map.mp (prime_covered ht hLo hHi)
  change i = t at hEq
  subst i
  have hChecked := List.all_eq_true.mp verified_rows (t, d) hRow
  have hCases : d = 0 ∨ (1 < d ∧ d < 10 ^ 19 ∧
      squarePower (122 * d) 11 12 (2 * t) + 1 = 122 * d) :=
    of_decide_eq_true hChecked
  rcases hCases with hZero | ⟨hd, hdHi, hResidue⟩
  · left
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨(t, d), List.mem_filter.mpr
      ⟨hRow, by simp [hZero]⟩, rfl⟩
  · refine Or.inr ⟨d, hd, hdHi, Nat.dvd_div_of_mul_dvd ?_⟩
    apply Nat.modEq_zero_iff_dvd.mp
    have hPow := squarePower_modEq (122 * d) 11 12 (2 * t)
      (show 2 * t < (2 : ℕ) ^ 12 by rw [show (2 : ℕ) ^ 12 = 4096 by decide]; omega)
    have hSum := (Nat.ModEq.refl (1 : ℕ)).add hPow.symm
    have hResidue' : 1 + squarePower (122 * d) 11 12 (2 * t) = 122 * d :=
      (Nat.add_comm _ _).trans hResidue
    rw [hResidue'] at hSum
    exact hSum.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem eleven_survivors_count : elevenSurvivors.card = 29 := by
  decide +kernel

#print axioms far_sixteen_eleven_half_index_survivors
#print axioms eleven_survivors_count

end OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
