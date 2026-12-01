import Erdos1052Z11FarHighBinaryDivisorKernel

namespace OMA.Erdos1052Z11NearUpperBinaryDivisorCertificate

open private witnessCheck witness_divides hasTrialDivisor not_prime_of_trial_divisor
  from Erdos1052Z11FarHighBinaryDivisorKernel

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

private def upperSliceData : ℕ → List ℕ × List (ℕ × ℕ)
  | 0 =>
      ([52153, 52201, 52291, 52321, 52361, 52363, 52379],
       [(52121, 29187761), (52147, 208589), (52163, 41730401),
       (52177, 1460957), (52249, 208997), (52259, 418073),
       (52267, 16516373), (52289, 1596906061), (52313, 30953811353),
       (52369, 209477), (52387, 209549), (52433, 1048661),
       (52457, 2308109), (52489, 1259737), (52529, 630349),
       (52553, 17151827717), (52561, 630733), (52571, 420569),
       (52579, 210317), (52609, 210437)])
  | 1 =>
      ([52673, 52721, 52747, 52769],
       [(52627, 644364989), (52667, 1264009), (52691, 2529169),
       (52697, 94079110949), (52817, 422537), (52859, 104026513),
       (52883, 634597), (52889, 16501369), (52937, 68558496953),
       (52963, 95625332057), (53003, 6148349), (53017, 848273),
       (53051, 636613), (53089, 1137803449), (53113, 212453),
       (53129, 405268013)])
  | 2 =>
      ([53147, 53161, 53419, 53609, 53633],
       [(53171, 1413710549), (53201, 425609), (53233, 165124294429),
       (53267, 1258592677), (53281, 7033093), (53299, 224068997),
       (53323, 4479133), (53353, 5121889), (53377, 18575197),
       (53401, 13480975649), (53411, 640933), (53441, 1923877),
       (53507, 3638477), (53569, 19284841), (53593, 214373),
       (53611, 66906529), (53617, 214469)])
  | 3 =>
      ([53731, 53897, 54091],
       [(53657, 1073141), (53681, 429449), (53699, 1578106213),
       (53777, 138529553), (53819, 1076381), (53849, 646189),
       (53857, 94572893), (53881, 646573), (53891, 444061841),
       (53899, 528425797), (53923, 215693), (53939, 431513),
       (53987, 3671117), (53993, 647917), (54001, 62425157),
       (54011, 648133), (54049, 134713024777), (54059, 648709),
       (54083, 648997), (54121, 22148261557), (54139, 72979373)])
  | 4 =>
      ([54193, 54251, 54371, 54401, 54403, 54409, 54419,
       54563],
       [(54163, 216653), (54217, 8289562433), (54323, 52150081),
       (54331, 4129157), (54347, 1184764601), (54361, 3913993),
       (54377, 78440997581), (54443, 11170832513), (54449, 435593),
       (54497, 2615857), (54499, 11989781), (54521, 1160643049),
       (54539, 12380353001), (54547, 39273841), (54577, 3387485237),
       (54601, 873617), (54617, 30585521), (54667, 874673)])
  | 5 =>
      ([54721],
       [(54673, 1312153), (54713, 3939337), (54779, 86769937),
       (54787, 876593)])
  | _ => ([], [])

def nearUpperBinarySurvivors : List ℕ :=
  (List.range 6).flatMap (fun i => (upperSliceData i).1)

private def upperIndexCheck (survivors witnesses : List ℕ) (s : ℕ) : Bool :=
  if s < 54816 ∧ (s % 8 = 1 ∨ s % 8 = 3) then
    decide (hasTrialDivisor s = true ∨ (229 ∣ s ∨ 233 ∣ s) ∨ s ∈ survivors ∨ s ∈ witnesses)
  else true

private def upperSliceCheck (i : ℕ) : Bool :=
  let (survivors, rows) := upperSliceData i
  rows.all witnessCheck &&
    (List.range 512).all (fun offset =>
      upperIndexCheck survivors (rows.map Prod.fst) (52109 + 512 * i + offset))

private theorem upper_slice_checked {i : ℕ} (hi : i < 6) : upperSliceCheck i = true := by
  interval_cases i <;> decide +kernel

theorem near_upper_binary_survivor_count : nearUpperBinarySurvivors.length = 28 := by
  decide +kernel

theorem near_upper_binary_survivor_le {s : ℕ} (hs : s ∈ nearUpperBinarySurvivors) :
    s ≤ 54721 :=
  of_decide_eq_true (List.all_eq_true.mp
    (by decide +kernel : nearUpperBinarySurvivors.all (fun x => decide (x ≤ 54721)) = true) s hs)

/-- The new upper window either belongs to the checked survivor list or
supplies a nontrivial small divisor of the normalized binary seed. -/
theorem near_upper_binary_half_index_cases {s : ℕ} (hs : s.Prime) (hLo : 52109 ≤ s)
    (hHi : s < 54816) (hMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ nearUpperBinarySurvivors ∨
      ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  let i := (s - 52109) / 512
  have hi : i < 6 := by dsimp only [i]; omega
  have hStart : 52109 + 512 * i ≤ s := by dsimp only [i]; omega
  have hOffset : s - (52109 + 512 * i) < 512 := by dsimp only [i]; omega
  obtain ⟨hWitnesses, hCovered⟩ := Bool.and_eq_true_iff.mp (upper_slice_checked hi)
  have hCandidate := List.all_eq_true.mp hCovered _ (List.mem_range.mpr hOffset)
  rw [Nat.add_sub_of_le hStart, upperIndexCheck, if_pos ⟨hHi, hMod⟩] at hCandidate
  rcases of_decide_eq_true hCandidate with hComposite | hNew | hKeep | hFound
  · exact (not_prime_of_trial_divisor (by omega) hComposite hs).elim
  · rcases hNew with hd | hd <;> rcases (Nat.dvd_prime hs).mp hd with hOne | hEq <;> omega
  · exact Or.inl (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hKeep⟩)
  · obtain ⟨⟨s', d⟩, hRow, hEq⟩ := List.mem_map.mp hFound
    change s' = s at hEq
    subst s'
    exact Or.inr ⟨d, witness_divides (List.all_eq_true.mp hWitnesses (s, d) hRow)⟩

#print axioms near_upper_binary_survivor_count
#print axioms near_upper_binary_survivor_le
#print axioms near_upper_binary_half_index_cases

end OMA.Erdos1052Z11NearUpperBinaryDivisorCertificate
