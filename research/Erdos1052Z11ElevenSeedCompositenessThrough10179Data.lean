import Erdos1052Z11ElevenHalfIndicesThrough20358Data
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179

open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358 (elevenHalvesThrough20358)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

/-- The normalized eleven seed at a specified half-index. -/
def normalizedElevenSeed (t : ℕ) : ℕ := (1 + 11 ^ (2 * t)) / 122

/-- Rows with a forbidden factor of the successor of the normalized seed. -/
def elevenSuccessorRowsThrough10179 : List (ℕ × ℕ) := [
  (1889, 1861), (1901, 53), (1931, 283), (1949, 73), (1951, 29),
  (2039, 1231), (2053, 479441), (2089, 1993), (2137, 433), (2141, 7433),
  (2161, 29), (2179, 137), (2203, 29), (2237, 73), (2297, 139),
  (2333, 929), (2371, 29), (2389, 521), (2417, 73), (2473, 53),
  (2477, 3389), (2503, 25439), (2521, 47), (2539, 29), (2549, 2801),
  (2557, 103), (2609, 29), (2617, 1567), (2621, 137), (2633, 73),
  (2671, 271879), (2707, 29), (2767, 3929), (2797, 47), (2803, 10212751),
  (2837, 53), (2843, 47), (2917, 29), (2971, 16874069), (3049, 563),
  (3061, 17862001), (3079, 307), (3169, 29), (3181, 503), (3191, 487),
  (3221, 317), (3253, 29), (3329, 60497), (3331, 53), (3359, 28547),
  (3373, 103), (3433, 433), (3449, 29), (3461, 53), (3463, 29),
  (3517, 14437), (3527, 115853), (3529, 38299), (3557, 149), (3593, 4159),
  (3659, 29), (3671, 47), (3673, 29), (3727, 22984303), (3761, 1231),
  (3767, 236723), (3779, 149), (3833, 367), (3947, 47), (4079, 29),
  (4093, 29), (4111, 53), (4129, 859), (4153, 4813), (4157, 293),
  (4177, 29), (4217, 73), (4219, 29), (4229, 139), (4231, 11334749),
  (4253, 73), (4271, 712409), (4289, 29), (4327, 317), (4337, 2383487),
  (4339, 521), (4363, 38749), (4391, 2117903), (4421, 929), (4483, 2062009),
  (4519, 149), (4547, 10067), (4637, 47), (4639, 29), (4657, 53),
  (4673, 854383), (4723, 29), (4751, 29), (4787, 53), (4793, 29),
  (4831, 137), (4937, 73), (5009, 73), (5021, 53), (5059, 29),
  (5077, 1993), (5081, 73)]

/-- The remaining rows use a base-two Fermat test. -/
def elevenFermatHalvesThrough10179 : List ℕ := [
  1997, 2207, 2269, 2657, 2851, 2857, 2879, 2897, 2939, 2999, 3163, 3343,
  3347, 3391, 3571, 3919, 3923, 3931, 4159, 4201, 4357, 4441, 4451, 4481]

theorem two_lt_normalized_eleven_seed {t : ℕ} (ht : 2 ≤ t) : 2 < normalizedElevenSeed t := by
  have hPow : (11 : ℕ) ^ 4 ≤ 11 ^ (2 * t) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (by decide : 2 < (1 + (11 : ℕ) ^ 4) / 122).trans_le
    (Nat.div_le_div_right (Nat.add_le_add_left hPow 1))

def elevenSeedFermatCheck (t : ℕ) : Prop :=
  FermatCheck (normalizedElevenSeed t) 2 (7 * t)

instance (t : ℕ) : Decidable (elevenSeedFermatCheck t) := by
  unfold elevenSeedFermatCheck FermatCheck
  infer_instance

theorem eleven_seed_not_prime_of_fermat {t : ℕ} (ht : 2 ≤ t)
    (hFermat : elevenSeedFermatCheck t) : ¬ (normalizedElevenSeed t).Prime :=
  not_prime_of_fermat_check (by decide) (two_lt_normalized_eleven_seed ht) hFermat

private theorem rows_cover_check :
    elevenHalvesThrough20358.all (fun t => decide (2 ≤ t ∧ (2 * t ≤ 10179 →
      t ∈ elevenFermatHalvesThrough10179 ∨
        t ∈ elevenSuccessorRowsThrough10179.map Prod.fst))) = true := by
  decide +kernel

theorem eleven_compositeness_rows_cover {t : ℕ} (ht : t ∈ elevenHalvesThrough20358)
    (he : 2 * t ≤ 10179) :
    2 ≤ t ∧ (t ∈ elevenFermatHalvesThrough10179 ∨ ∃ d, (t, d) ∈ elevenSuccessorRowsThrough10179) := by
  obtain ⟨hLo, hCovered⟩ := of_decide_eq_true (List.all_eq_true.mp rows_cover_check t ht)
  refine ⟨hLo, (hCovered he).imp id ?_⟩
  intro hMem
  obtain ⟨⟨i, d⟩, hRow, hi⟩ := List.mem_map.mp hMem
  change i = t at hi
  subst i
  exact ⟨d, hRow⟩

theorem eleven_compositeness_row_counts :
    elevenSuccessorRowsThrough10179.length = 107 ∧ elevenFermatHalvesThrough10179.length = 24 := by
  decide +kernel

#print axioms eleven_compositeness_rows_cover
#print axioms eleven_seed_not_prime_of_fermat
#print axioms eleven_compositeness_row_counts

end OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179
