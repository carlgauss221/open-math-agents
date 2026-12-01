import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052Z11ElevenHalfIndicesThrough20358

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-- Consecutive parts of the eleven half-index list, of width 512 before filtering. -/
def elevenHalfPageThrough20358 : ℕ → List ℕ
  | 0 => [1889, 1901, 1931, 1949, 1951, 1997, 2039, 2053, 2089, 2137,
    2141, 2161, 2179, 2203, 2207, 2237, 2269, 2297, 2333, 2371,
    2389]
  | 1 => [2417, 2473, 2477, 2503, 2521, 2539, 2549, 2557, 2609, 2617,
    2621, 2633, 2657, 2671, 2707, 2767, 2797, 2803, 2837, 2843,
    2851, 2857, 2879, 2897]
  | 2 => [2917, 2939, 2971, 2999, 3049, 3061, 3079, 3163, 3169, 3181,
    3191, 3221, 3253, 3329, 3331, 3343, 3347, 3359, 3373, 3391]
  | 3 => [3433, 3449, 3461, 3463, 3517, 3527, 3529, 3557, 3571, 3593,
    3659, 3671, 3673, 3727, 3761, 3767, 3779, 3833, 3919, 3923,
    3931]
  | 4 => [3947, 4079, 4093, 4111, 4129, 4153, 4157, 4159, 4177, 4201,
    4217, 4219, 4229, 4231, 4253, 4271, 4289, 4327, 4337, 4339,
    4357, 4363, 4391, 4421, 4441]
  | 5 => [4451, 4481, 4483, 4519, 4547, 4637, 4639, 4657, 4673, 4723,
    4751, 4787, 4793, 4831, 4937]
  | 6 => [5009, 5021, 5059, 5077, 5081, 5099, 5101, 5153, 5171, 5179,
    5189, 5209, 5227, 5233, 5279, 5297, 5303, 5309, 5333, 5393,
    5399, 5431]
  | 7 => [5519, 5521, 5557, 5639, 5641, 5651, 5657, 5701, 5711, 5737,
    5801, 5807, 5821, 5839, 5851, 5857, 5867, 5897, 5903, 5927]
  | 8 => [6011, 6029, 6043, 6053, 6067, 6073, 6091, 6133, 6151, 6163,
    6173, 6199, 6203, 6263, 6271, 6287, 6301, 6311, 6337, 6361,
    6379, 6389, 6397, 6427, 6451, 6481, 6491]
  | 9 => [6529, 6547, 6551, 6553, 6563, 6581, 6599, 6607, 6637, 6689,
    6691, 6709, 6733, 6763, 6791, 6793, 6803, 6823, 6827, 6863,
    6869, 6883, 6907, 6911, 6917, 6947, 6967, 6971, 6983, 6991,
    7001]
  | 10 => [7019, 7039, 7043, 7127, 7159, 7187, 7207, 7213, 7247, 7283,
    7309, 7321, 7349, 7351, 7369, 7393, 7411, 7451, 7487, 7499]
  | 11 => [7541, 7559, 7583, 7603, 7723, 7727, 7741, 7759, 7789, 7793,
    7841, 7877, 7883, 7901, 7907, 7919, 7949, 7963]
  | 12 => [8039, 8053, 8089, 8093, 8111, 8123, 8147, 8179, 8219, 8221,
    8231, 8237, 8269, 8291, 8293, 8317, 8329, 8369, 8377, 8387,
    8389, 8419, 8447, 8461, 8513, 8521, 8543]
  | 13 => [8597, 8629, 8693, 8699, 8707, 8747, 8753, 8779, 8783, 8821,
    8831, 8861, 8863, 8887, 8923, 8951, 8969, 9049]
  | 14 => [9059, 9103, 9127, 9133, 9137, 9161, 9181, 9203, 9241, 9281,
    9311, 9341, 9343, 9377, 9391, 9403, 9431, 9479]
  | 15 => [9601, 9629, 9643, 9661, 9677, 9679, 9697, 9719, 9721, 9781,
    9787, 9791, 9829, 9833, 9857, 9901, 9923, 9929, 9931, 10037,
    10039, 10061, 10067, 10079]
  | 16 => [10093, 10133, 10141, 10151, 10163]
  | _ => []

/-- The eleven half-indices retained by the small-divisor sieve from 1889 to 10179. -/
def elevenHalvesThrough20358 : List ℕ :=
  (List.range 17).flatMap elevenHalfPageThrough20358

private theorem eleven_halves_chain : elevenHalvesThrough20358.IsChain (· < ·) := by
  decide +kernel

private theorem eleven_halves_nodup : elevenHalvesThrough20358.Nodup :=
  (List.isChain_iff_pairwise.mp eleven_halves_chain).imp Nat.ne_of_lt

/-- The full window retains 356 entries, of which 131 have eleven exponent at most 10179. -/
theorem eleven_halves_through_20358_counts :
    elevenHalvesThrough20358.toFinset.card = 356 ∧
      (elevenHalvesThrough20358.toFinset.filter (fun t => 2 * t ≤ 10179)).card = 131 := by
  constructor
  · exact (List.toFinset_card_of_nodup eleven_halves_nodup).trans (by decide +kernel)
  · let low := elevenHalvesThrough20358.filter (fun t => decide (2 * t ≤ 10179))
    have hNodup : low.Nodup := eleven_halves_nodup.filter _
    have hLen : low.length = 131 := by decide +kernel
    have hCard : low.toFinset.card = 131 := (List.toFinset_card_of_nodup hNodup).trans hLen
    simpa only [low, List.toFinset_filter, decide_eq_true_eq] using hCard

#print axioms eleven_halves_through_20358_counts

end OMA.Erdos1052Z11ElevenHalfIndicesThrough20358
