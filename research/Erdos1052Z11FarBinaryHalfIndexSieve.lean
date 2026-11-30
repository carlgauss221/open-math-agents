import Mathlib

namespace OMA.Erdos1052Z11FarBinaryHalfIndexSieve

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 9000

private def survivorList : List ℕ := [
    2557, 2591, 2657, 2659, 2693, 2797, 2897, 2971, 3011, 3019,
    3041, 3083, 3217, 3251, 3373, 3389, 3511, 3533, 3613, 3617,
    3677, 3733, 3761, 3823, 3917, 3989, 4019, 4021, 4093, 4153,
    4211, 4229, 4243, 4339]

/-- Half-indices left by the finite divisor sieve. -/
def binarySurvivors : Finset ℕ := survivorList.toFinset

private def witnesses_0 : List (ℕ × ℕ) := [
    (2503, 4835797), (2521, 32581404001), (2531, 20249), (2539, 101561),
    (2543, 137322001), (2549, 20393), (2551, 530609), (2579, 30949),
    (2593, 19115597), (2609, 52181), (2617, 73277), (2621, 435442457),
    (2633, 4202269), (2647, 10589), (2663, 95869), (2671, 42737),
    (2677, 10709), (2683, 10733), (2687, 9468989), (2689, 548557)]

private def witnesses_1 : List (ℕ × ℕ) := [
    (2699, 25669713977), (2707, 584713), (2711, 86753), (2713, 10853),
    (2719, 43014581), (2729, 54581), (2731, 305873), (2741, 21929),
    (2749, 236062129), (2753, 99109), (2767, 11069), (2777, 2288249),
    (2789, 39184289777), (2791, 212117), (2801, 22409), (2803, 11213),
    (2819, 293177), (2833, 45329), (2837, 346636009), (2843, 45021749)]

private def witnesses_2 : List (ℕ × ℕ) := [
    (2851, 250889), (2857, 1279937), (2861, 160217), (2879, 3834829),
    (2887, 11549), (2903, 58061), (2909, 209449), (2917, 70009),
    (2927, 6743809), (2939, 199853), (2953, 11813), (2957, 59141),
    (2963, 106669), (2969, 23753), (2999, 12955681), (3001, 48017),
    (3023, 290209), (3037, 12149), (3049, 12197), (3061, 17264041)]

private def witnesses_3 : List (ℕ × ℕ) := [
    (3067, 12269), (3079, 12279053), (3089, 17273689), (3109, 12437),
    (3119, 74857), (3121, 162293), (3137, 25097), (3163, 12653),
    (3167, 266029), (3169, 126761), (3181, 90556709), (3187, 50993),
    (3191, 1952893), (3203, 9557753), (3209, 77017), (3221, 1185329),
    (3229, 12917), (3253, 1145057), (3257, 860772989), (3259, 13037)]

private def witnesses_4 : List (ℕ × ℕ) := [
    (3271, 251369809), (3299, 26393), (3301, 1914581), (3307, 13229),
    (3313, 6692261), (3319, 39829), (3323, 454651783349), (3329, 199741),
    (3331, 1252457), (3343, 80233), (3347, 321313), (3359, 161233),
    (3361, 148784749), (3371, 2534993), (3391, 1057993), (3407, 68141),
    (3413, 122869), (3433, 94046224813), (3449, 41389), (3457, 13829)]

private def witnesses_5 : List (ℕ × ℕ) := [
    (3461, 27689), (3463, 180077), (3467, 27737), (3469, 13877),
    (3491, 69821), (3499, 13997), (3517, 1997657), (3527, 10736189),
    (3529, 84697), (3539, 2491457), (3541, 269117), (3547, 18955169),
    (3557, 4794508757), (3559, 42709), (3571, 553747829), (3581, 28649),
    (3583, 57329), (3593, 71861), (3607, 302989), (3623, 4289633)]

private def witnesses_6 : List (ℕ × ℕ) := [
    (3631, 16964033), (3637, 14549), (3643, 43717), (3659, 468353),
    (3671, 117765004537), (3673, 187469921), (3691, 103349), (3697, 621097),
    (3701, 39793153), (3709, 5756369), (3719, 29753), (3727, 6745556933),
    (3739, 14957), (3767, 135613), (3769, 15077), (3779, 90697),
    (3793, 15173), (3797, 1367785717), (3803, 365089), (3821, 45853)]

private def witnesses_7 : List (ℕ × ℕ) := [
    (3833, 20360897), (3847, 61553), (3851, 30809), (3853, 15413),
    (3863, 178597198237), (3877, 2899997), (3881, 124193), (3889, 108893),
    (3907, 15629), (3911, 2330957), (3919, 7604772473), (3923, 4315301),
    (3929, 181079753), (3931, 298757), (3943, 15773), (3947, 170368309),
    (3967, 13487801), (4001, 4113029), (4003, 624469), (4007, 32057)]

private def witnesses_8 : List (ℕ × ℕ) := [
    (4013, 48157), (4027, 64433), (4049, 48589), (4051, 11634473),
    (4057, 16229), (4073, 244381), (4079, 32633), (4091, 32842549),
    (4099, 2805551155093), (4111, 411101), (4127, 148573), (4129, 49549),
    (4133, 49597), (4139, 33113), (4157, 249421), (4159, 1164521),
    (4177, 46431533), (4201, 4100177), (4217, 1265101), (4219, 168761)]

private def witnesses_9 : List (ℕ × ℕ) := [
    (4231, 50773), (4241, 11690231681), (4253, 187133), (4259, 51109),
    (4261, 170441), (4271, 4339337), (4273, 17093), (4283, 5276657),
    (4289, 308809), (4297, 17189), (4327, 69233), (4337, 104089),
    (4349, 52189), (4357, 11614472329), (4363, 11780101), (4373, 1535080429),
    (4391, 35129), (4397, 263821), (4409, 2151593), (4421, 4021111709)]

private def witnesses_10 : List (ℕ × ℕ) := [
    (4423, 70769)]

private def witnessTable : List (ℕ × ℕ) :=
  witnesses_0 ++ witnesses_1 ++ witnesses_2 ++ witnesses_3 ++ witnesses_4 ++ witnesses_5 ++ witnesses_6 ++ witnesses_7 ++ witnesses_8 ++ witnesses_9 ++ witnesses_10


theorem binary_survivors_count : binarySurvivors.card = 34 := by
  decide +kernel

private def checkFactor (row : ℕ × ℕ) : Bool :=
  decide (1 < row.2 ∧ row.2 < 10 ^ 19 ∧ row.2 ∣ (2 ^ (2 * row.1) + 1) / 5)

private theorem factors_0_checked : witnesses_0.all checkFactor = true := by
  decide +kernel

private theorem factors_1_checked : witnesses_1.all checkFactor = true := by
  decide +kernel

private theorem factors_2_checked : witnesses_2.all checkFactor = true := by
  decide +kernel

private theorem factors_3_checked : witnesses_3.all checkFactor = true := by
  decide +kernel

private theorem factors_4_checked : witnesses_4.all checkFactor = true := by
  decide +kernel

private theorem factors_5_checked : witnesses_5.all checkFactor = true := by
  decide +kernel

private theorem factors_6_checked : witnesses_6.all checkFactor = true := by
  decide +kernel

private theorem factors_7_checked : witnesses_7.all checkFactor = true := by
  decide +kernel

private theorem factors_8_checked : witnesses_8.all checkFactor = true := by
  decide +kernel

private theorem factors_9_checked : witnesses_9.all checkFactor = true := by
  decide +kernel

private theorem factors_10_checked : witnesses_10.all checkFactor = true := by
  decide +kernel

private theorem checked_append {l r : List (ℕ × ℕ)}
    (hl : l.all checkFactor = true) (hr : r.all checkFactor = true) :
    (l ++ r).all checkFactor = true := by
  simp only [List.all_append, hl, hr, Bool.and_self]

private theorem all_factors_checked : witnessTable.all checkFactor = true := by
  unfold witnessTable
  exact (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append factors_0_checked factors_1_checked) factors_2_checked) factors_3_checked) factors_4_checked) factors_5_checked) factors_6_checked) factors_7_checked) factors_8_checked) factors_9_checked) factors_10_checked)

private def compositeCheck (s : ℕ) : Bool :=
  ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ).any
    fun d => decide (1 < d ∧ d < s ∧ d ∣ s)

private theorem not_prime_of_composite_check {s : ℕ} (h : compositeCheck s = true) : ¬ s.Prime := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  obtain ⟨hdOne, hdLt, hdDvd⟩ : 1 < d ∧ d < s ∧ d ∣ s := of_decide_eq_true hd
  intro hs
  exact ((Nat.dvd_prime hs).mp hdDvd).elim hdOne.ne' hdLt.ne

private def checkIndex (i : ℕ) : Bool :=
  let s := 2503 + 2 * i
  decide (compositeCheck s = true ∨ s ∈ survivorList ∨ s ∈ witnessTable.map Prod.fst)

private def checkChunk (start count : ℕ) : Bool :=
  (List.range count).all fun i => checkIndex (start + i)

private theorem check_chunk_at {start count i : ℕ} (h : checkChunk start count = true)
    (hi : i < count) : checkIndex (start + i) = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem chunk_0 : checkChunk 0 64 = true := by
  decide +kernel

private theorem chunk_64 : checkChunk 64 64 = true := by
  decide +kernel

private theorem chunk_128 : checkChunk 128 64 = true := by
  decide +kernel

private theorem chunk_192 : checkChunk 192 64 = true := by
  decide +kernel

private theorem chunk_256 : checkChunk 256 64 = true := by
  decide +kernel

private theorem chunk_320 : checkChunk 320 64 = true := by
  decide +kernel

private theorem chunk_384 : checkChunk 384 64 = true := by
  decide +kernel

private theorem chunk_448 : checkChunk 448 64 = true := by
  decide +kernel

private theorem chunk_512 : checkChunk 512 64 = true := by
  decide +kernel

private theorem chunk_576 : checkChunk 576 64 = true := by
  decide +kernel

private theorem chunk_640 : checkChunk 640 64 = true := by
  decide +kernel

private theorem chunk_704 : checkChunk 704 64 = true := by
  decide +kernel

private theorem chunk_768 : checkChunk 768 64 = true := by
  decide +kernel

private theorem chunk_832 : checkChunk 832 64 = true := by
  decide +kernel

private theorem chunk_896 : checkChunk 896 64 = true := by
  decide +kernel

private theorem chunk_960 : checkChunk 960 1 = true := by
  decide +kernel

private theorem full_chunks (q : ℕ) (hq : q < 15) : checkChunk (64 * q) 64 = true := by
  interval_cases q
  · exact chunk_0
  · exact chunk_64
  · exact chunk_128
  · exact chunk_192
  · exact chunk_256
  · exact chunk_320
  · exact chunk_384
  · exact chunk_448
  · exact chunk_512
  · exact chunk_576
  · exact chunk_640
  · exact chunk_704
  · exact chunk_768
  · exact chunk_832
  · exact chunk_896

private theorem checked_at_index {i : ℕ} (hi : i < 961) : checkIndex i = true := by
  let q := i / 64
  let r := i % 64
  have hq : q ≤ 15 := by dsimp only [q]; omega
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have hSplit : 64 * q + r = i :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div i 64)
  by_cases hLast : q = 15
  · have hTail : r < 1 := by omega
    have hRow := check_chunk_at chunk_960 hTail
    rwa [show 960 + r = i by omega] at hRow
  · have hRow := check_chunk_at (full_chunks q (lt_of_le_of_ne hq hLast)) hr
    rwa [hSplit] at hRow

/-- Each listed exclusion has an explicit proper divisor of the normalized binary seed. -/
theorem far_sixteen_binary_half_index_survivors {s : ℕ}
    (hsPrime : s.Prime) (hsLo : 2503 ≤ s) (hsHi : s < 4425) :
    s ∈ binarySurvivors ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨z, hz⟩ := hsPrime.odd_of_ne_two (by omega)
  let i := z - 1251
  have hi : i < 961 := by dsimp only [i]; omega
  have hsEq : s = 2503 + 2 * i := by dsimp only [i]; omega
  have hCases : compositeCheck s = true ∨ s ∈ survivorList ∨ s ∈ witnessTable.map Prod.fst := by
    rw [hsEq]
    exact of_decide_eq_true (checked_at_index hi)
  rcases hCases with hsBad | hKeep | hWitness
  · exact (not_prime_of_composite_check hsBad hsPrime).elim
  · exact Or.inl (List.mem_toFinset.mpr hKeep)
  · obtain ⟨row, hRow, hsRow⟩ := List.mem_map.mp hWitness
    have hDvd : 1 < row.2 ∧ row.2 < 10 ^ 19 ∧ row.2 ∣ (2 ^ (2 * row.1) + 1) / 5 :=
      of_decide_eq_true (List.all_eq_true.mp all_factors_checked row hRow)
    rw [hsRow] at hDvd
    exact Or.inr ⟨row.2, hDvd⟩

end OMA.Erdos1052Z11FarBinaryHalfIndexSieve
