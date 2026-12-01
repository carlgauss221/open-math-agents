import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11FiveLargeHalfIndexCases
import Erdos1052Z11SupportIndexLists
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenHalfPrimesBelow15369

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445)
open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (farElevenHalfIndices15112)
open OMA.Erdos1052Z11SupportIndexLists (farElevenIndexList far_eleven_index_list_eq)
open private core45_eleven_half_index_mem_of_lt_38890 from Erdos1052Z11FiveLargeHalfIndexCases

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The two short exponents and the sieved prime half-indices below 7685. -/
def elevenHalfPrimesBelow15369 : List ℕ := [
  191, 193, 419, 421, 449, 457, 503, 569, 607, 613, 641, 647,
  787, 811, 823, 827, 829, 839, 863, 953, 977, 1061, 1097, 1181,
  1223, 1229, 1279, 1283, 1361, 1447, 1459, 1471, 1487, 1499, 1511, 1559,
  1583, 1597, 1601, 1607, 1613, 1621, 1669, 1699, 1709, 1733, 1747, 1801,
  1861, 1867, 1873, 1889, 1901, 1931, 1949, 1951, 1997, 2039, 2053, 2089,
  2137, 2141, 2161, 2179, 2203, 2207, 2237, 2269, 2297, 2333, 2371, 2389,
  2417, 2473, 2477, 2503, 2521, 2539, 2549, 2557, 2609, 2617, 2621, 2633,
  2657, 2671, 2707, 2767, 2797, 2803, 2837, 2843, 2851, 2857, 2879, 2897,
  2917, 2939, 2971, 2999, 3049, 3061, 3079, 3163, 3169, 3181, 3191, 3221,
  3253, 3329, 3331, 3343, 3347, 3359, 3373, 3391, 3433, 3449, 3461, 3463,
  3517, 3527, 3529, 3557, 3571, 3593, 3659, 3671, 3673, 3727, 3761, 3767,
  3779, 3833, 3919, 3923, 3931, 3947, 4079, 4093, 4111, 4129, 4153, 4157,
  4159, 4177, 4201, 4217, 4219, 4229, 4231, 4253, 4271, 4289, 4327, 4337,
  4339, 4357, 4363, 4391, 4421, 4441, 4451, 4481, 4483, 4519, 4547, 4637,
  4639, 4657, 4673, 4723, 4751, 4787, 4793, 4831, 4937, 5009, 5021, 5059,
  5077, 5081, 5099, 5101, 5153, 5171, 5179, 5189, 5209, 5227, 5233, 5279,
  5297, 5303, 5309, 5333, 5393, 5399, 5431, 5519, 5521, 5557, 5639, 5641,
  5651, 5657, 5701, 5711, 5737, 5801, 5807, 5821, 5839, 5851, 5857, 5867,
  5897, 5903, 5927, 6011, 6029, 6043, 6053, 6067, 6073, 6091, 6133, 6151,
  6163, 6173, 6199, 6203, 6263, 6271, 6287, 6301, 6311, 6337, 6361, 6379,
  6389, 6397, 6427, 6451, 6481, 6491, 6529, 6547, 6551, 6553, 6563, 6581,
  6599, 6607, 6637, 6689, 6691, 6709, 6733, 6763, 6791, 6793, 6803, 6823,
  6827, 6863, 6869, 6883, 6907, 6911, 6917, 6947, 6967, 6971, 6983, 6991,
  7001, 7019, 7039, 7043, 7127, 7159, 7187, 7207, 7213, 7247, 7283, 7309,
  7321, 7349, 7351, 7369, 7393, 7411, 7451, 7487, 7499, 7541, 7559, 7583,
  7603
]

theorem eleven_half_primes_below_15369_eq :
    elevenHalfPrimesBelow15369 =
      191 :: 193 :: farElevenIndexList.filter (fun t => decide (t < 7685)) := by
  decide +kernel

theorem mem_eleven_half_primes_below_15369_iff {t : ℕ} :
    t ∈ elevenHalfPrimesBelow15369 ↔
      t = 191 ∨ t = 193 ∨ (t ∈ elevenSurvivors19445 ∧ t < 7685) := by
  have hOld : t ∈ farElevenIndexList ↔ t ∈ elevenSurvivors19445 ∧ t < 15112 := by
    rw [← List.mem_toFinset, far_eleven_index_list_eq, farElevenHalfIndices15112, Finset.mem_filter]
  rw [eleven_half_primes_below_15369_eq, List.mem_cons, List.mem_cons, List.mem_filter]
  constructor
  · rintro (h191 | h193 | ⟨hMem, hHi⟩)
    · exact Or.inl h191
    · exact Or.inr (Or.inl h193)
    · exact Or.inr (Or.inr ⟨(hOld.mp hMem).1, of_decide_eq_true hHi⟩)
  · rintro (h191 | h193 | ⟨hMem, hHi⟩)
    · exact Or.inl h191
    · exact Or.inr (Or.inl h193)
    · exact Or.inr (Or.inr ⟨hOld.mpr ⟨hMem, hHi.trans (by decide)⟩, decide_eq_true hHi⟩)

theorem eleven_half_primes_below_15369_length :
    elevenHalfPrimesBelow15369.length = 301 := by
  decide +kernel

theorem eleven_half_primes_below_15369_card :
    elevenHalfPrimesBelow15369.toFinset.card = 301 := by
  have hChain : elevenHalfPrimesBelow15369.IsChain (· < ·) := by decide +kernel
  exact (List.toFinset_card_of_nodup
    ((List.isChain_iff_pairwise.mp hChain).imp Nat.ne_of_lt)).trans
    eleven_half_primes_below_15369_length

theorem core45_eleven_half_prime_mem_below_15369 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 15369) (htPrime : (n.factorization 11 / 2).Prime) :
    n.factorization 11 / 2 ∈ elevenHalfPrimesBelow15369 := by
  apply mem_eleven_half_primes_below_15369_iff.mpr
  rcases (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2 with he | he | he
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr ⟨core45_eleven_half_index_mem_of_lt_38890 h hS hm4 he4 hb hCore
      he (heHi.trans (by decide)) htPrime, by omega⟩)

#print axioms eleven_half_primes_below_15369_eq
#print axioms mem_eleven_half_primes_below_15369_iff
#print axioms eleven_half_primes_below_15369_length
#print axioms eleven_half_primes_below_15369_card
#print axioms core45_eleven_half_prime_mem_below_15369

end OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
