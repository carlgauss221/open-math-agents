import Erdos1052Z11FarThreeSeedTail
import Erdos1052Z11BinarySophieSupplierObstruction

namespace OMA.Erdos1052Z11FarSixteenElevenSupplier

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarThreeSeedTail (ThreeSeedTail core45_far_three_seed_tail_at_sixteen)
open OMA.Erdos1052Z11BinarySophieSupplierObstruction (binary_sophie_factor_cannot_supply_successor)

/-- The large binary valuation of the nonseed successor excludes a
supplier from either Sophie block. Its source is the eleven representative. -/
theorem core45_far_sixteen_eleven_representative_supplies {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ tail : ThreeSeedTail T (padicValNat 2 n) (n.factorization 11),
      tail.nonseedPrime ∣ tail.elevenPrime + 1 ∧ tail.nonseedPrime + 1 ≤ tail.elevenPrime := by
  dsimp only
  intro hCount
  let m := padicValNat 2 n
  let s := m / 2
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨tail⟩ := core45_far_three_seed_tail_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  let u := tail.minusPrime
  let v := tail.plusPrime
  let c := tail.elevenPrime
  let r := tail.nonseedPrime
  have hrPos : 0 < r := tail.nonseed_prime.pos
  have hrBinary : (2 : ℕ) ^ (2 * s - 3054) ∣ r + 1 := by
    rw [hmEq]
    exact tail.nonseed_binary_dvd
  let minusFactor := (2 : ℕ) ^ s + 1 - 2 ^ ((s + 1) / 2)
  let plusFactor := (2 : ℕ) ^ s + 1 + 2 ^ ((s + 1) / 2)
  have hU : u ∣ minusFactor := ⟨tail.minusScale * tail.minusCofactor, tail.minus_eq⟩
  have hV : v ∣ plusFactor := ⟨tail.plusScale * tail.plusCofactor, tail.plus_eq⟩
  have hUNo := binary_sophie_factor_cannot_supply_successor hsLo hrPos hrBinary (Or.inl (rfl : minusFactor = _)) hU
  have hVNo := binary_sophie_factor_cannot_supply_successor hsLo hrPos hrBinary (Or.inr (rfl : plusFactor = _)) hV
  obtain ⟨p, hp, hSupply, hBound⟩ := tail.nonseed_source
  change p ∈ ({u, v, c} : Finset ℕ) at hp
  change r ∣ p + 1 at hSupply
  change r + 1 ≤ p at hBound
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  obtain rfl | rfl | rfl := hp
  · exact (hUNo hSupply).elim
  · exact (hVNo hSupply).elim
  · exact ⟨tail, hSupply, hBound⟩

end OMA.Erdos1052Z11FarSixteenElevenSupplier
