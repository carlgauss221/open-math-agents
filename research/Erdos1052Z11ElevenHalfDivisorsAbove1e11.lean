import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11ElevenHalfDivisorsAbove1e11

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValid eleven_witness_dvd_of_check)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

/-- Newly found pairs of half-index and small divisor of the normalized seed. -/
def furtherElevenWitnessRows : List (ℕ × ℕ) := [
  (2237, 145349379233),
  (4153, 138148731013),
  (4271, 183262442677),
  (4547, 130379132021),
  (4673, 105745317001),
  (5897, 142782928777),
  (5927, 129012653381),
  (6053, 121222075129),
  (6863, 145643181953)
]

def furtherElevenExcluded : Finset ℕ :=
  (furtherElevenWitnessRows.map Prod.fst).toFinset

private theorem further_eleven_witness_rows_checked :
    (furtherElevenWitnessRows.all fun row =>
      decide (row.1 < 20538) && elevenWitnessValid row) = true := by
  decide +kernel

theorem further_eleven_divisor_of_mem {t : ℕ} (ht : t ∈ furtherElevenExcluded) :
    ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (1 + 11 ^ (2 * t)) / 122 := by
  obtain ⟨⟨u, d⟩, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨hBound, hValid⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp further_eleven_witness_rows_checked (u, d) hRow)
  exact ⟨d, eleven_witness_dvd_of_check (of_decide_eq_true hBound) hValid⟩

theorem core45_eleven_half_not_mem_further_excluded {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ∉ furtherElevenExcluded := by
  intro hMem
  obtain ⟨d, hdLo, hdHi, hdDvd⟩ := further_eleven_divisor_of_mem hMem
  have he : 2 * (n.factorization 11 / 2) = n.factorization 11 := by omega
  rw [he] at hdDvd
  exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hdLo
    (hdHi.trans_le (by decide))).2 hdDvd

#print axioms further_eleven_divisor_of_mem
#print axioms core45_eleven_half_not_mem_further_excluded

end OMA.Erdos1052Z11ElevenHalfDivisorsAbove1e11
