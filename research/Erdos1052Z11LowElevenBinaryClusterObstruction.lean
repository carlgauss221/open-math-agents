import Erdos1052Z11LargeCombinedBinaryPair
import Erdos1052Z11LargeCombinedBinaryChain
import Erdos1052Z11SixLargeSophieSmallSuccessorDivisor
import Erdos1052Z11FourSophieBinaryBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LowElevenBinaryClusterObstruction

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11LargeCombinedBinaryPair (binary_successor_pair_of_large_combined_weight)
open OMA.Erdos1052Z11LargeCombinedBinaryChain (no_binary_successor_chain_of_large_combined_weight)
open OMA.Erdos1052Z11SixLargeSophieSmallSuccessorDivisor (sophie_raw_block_obstructions_at_3985)
open private sophie_pair_bounds sophie_product from Erdos1052Z11FourSophieBinaryBlocks
open private cast_sophieMinus cast_sophiePlus from Erdos1052Z11NestedSophieDivisibility

set_option maxRecDepth 12000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1600

private theorem small_proper_divisor_of_prime_pair_impossible {p q d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpLo : 2 ^ 700 ≤ p) (hqLo : 2 ^ 700 ≤ q)
    (hd : 1 < d) (hdHi : d < 2 ^ 700) (hdDvd : d ∣ p * q) : False := by
  obtain ⟨r, hrPrime, hrDvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hrHi := (Nat.le_of_dvd (by omega) hrDvd).trans_lt hdHi
  rcases hrPrime.dvd_mul.mp (hrDvd.trans hdDvd) with hrP | hrQ
  · have hEq := ((Nat.dvd_prime hp).mp hrP).resolve_left hrPrime.ne_one
    omega
  · have hEq := ((Nat.dvd_prime hq).mp hrQ).resolve_left hrPrime.ne_one
    omega

private theorem large_prime_of_binary_weight {p u : ℕ} (hu : 701 ≤ u) (hp : 2 ^ u ∣ p + 1) :
    2 ^ 700 ≤ p := by
  have hLo := Nat.le_of_dvd (Nat.succ_pos p) ((pow_dvd_pow 2 hu).trans hp)
  exact Nat.le_of_lt_succ ((by decide +kernel : (2 : ℕ) ^ 700 < 2 ^ 701).trans_le hLo)

/-- In the short binary-index window a Sophie divisor cannot supply two
large-weight nonseeds as either a pair of direct links or a chain. -/
theorem binary_cluster_impossible_at_3985 {s k a p q u v : ℕ}
    (hs : s ∈ nearEighteenBinaryHalfIndices) (hsHi : s ≤ 3985) (hsEq : s = 2 * k + 1)
    (hk : 1328 ≤ k) (ha : a.Prime) (haTwo : a ≠ 2) (hp : p.Prime) (hpTwo : p ≠ 2)
    (hq : q.Prime) (hqTwo : q ≠ 2) (hpq : p ≠ q)
    (haDvd : a ∣ 2 ^ (2 * s) + 1)
    (hW : 3 * k ≤ u + v + 1913) (hu : 2 ^ u ∣ p + 1) (hv : 2 ^ v ∣ q + 1)
    (hpDvd : p ∣ a + 1)
    (hShape : (q ∣ a + 1 ∧ 701 ≤ u ∧ 701 ≤ v) ∨ q ∣ p + 1) : False := by
  let M := (2 : ℕ) ^ 1184
  have hOdd : Odd s := ⟨k, by omega⟩
  have hProd : (2 : ℕ) ^ (2 * s) + 1 = sophieMinus s * sophiePlus s := sophie_product hOdd
  obtain ⟨hMinusLo, hPlusLo, hMinusHi, hPlusHi⟩ := sophie_pair_bounds (show 3 ≤ s by omega)
  have hM1 : (2 : ZMod M) ^ s = 0 := by
    have h := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ s) M).mpr
      (pow_dvd_pow 2 (by omega : 1184 ≤ s))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hM2 : (2 : ZMod M) ^ ((s + 1) / 2) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ ((s + 1) / 2)) M).mpr
      (pow_dvd_pow 2 (by omega : 1184 ≤ (s + 1) / 2))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hMinusMod : sophieMinus s ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    simp only [cast_sophieMinus, hM1, hM2, zero_add, sub_zero, Nat.cast_one]
  have hPlusMod : sophiePlus s ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    simp only [cast_sophiePlus, hM1, hM2, zero_add, add_zero, Nat.cast_one]
  have hBlock {A : ℕ} (hA : a ∣ A) (hLo : 2 ^ (s - 1) ≤ A) (hHi : A ≤ 2 ^ (s + 1))
      (hMod : A ≡ 1 [MOD M])
      (hObs : ¬ A.Prime ∨ ∃ d, 1 < d ∧ d < 2 ^ 700 ∧ d ∣ (A + 1) / 2 ∧ d < (A + 1) / 2) : False := by
    have hAHi : A ≤ 2 ^ (2 * k + 2) := by simpa only [hsEq, Nat.add_assoc] using hHi
    rcases hShape with ⟨hqDvd, huLo, hvLo⟩ | hqp
    · have hMul : p * q ∣ a + 1 :=
        ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpDvd hqDvd
      have hMod700 : A ≡ 1 [MOD 2 ^ 700] := hMod.of_dvd (pow_dvd_pow 2 (by decide))
      obtain ⟨hWhole, hPair⟩ := binary_successor_pair_of_large_combined_weight
        hk hW (by omega : 700 ≤ u) (by omega : 700 ≤ v) hAHi hMod700
        (ha.odd_of_ne_two haTwo) hA (hp.odd_of_ne_two hpTwo) (hq.odd_of_ne_two hqTwo) hMul hu hv
      rcases hObs with hComposite | ⟨d, hd, hdHi, hdDvd, _⟩
      · exact hComposite (hWhole.symm ▸ ha)
      · rw [hPair] at hdDvd
        exact small_proper_divisor_of_prime_pair_impossible hp hq
          (large_prime_of_binary_weight huLo hu) (large_prime_of_binary_weight hvLo hv) hd hdHi hdDvd
    · exact no_binary_successor_chain_of_large_combined_weight hk hW
        ((Nat.pow_pos (by decide)).trans_le hLo) hAHi hMod ha.pos hA hp.pos (hq.odd_of_ne_two hqTwo)
        hpDvd hqp hu hv
  obtain ⟨hMinus, hPlus⟩ := sophie_raw_block_obstructions_at_3985 hs hsHi
  have haSplit : a ∣ sophieMinus s * sophiePlus s := hProd ▸ haDvd
  rcases ha.dvd_mul.mp haSplit with hm | hp
  · exact hBlock hm hMinusLo hMinusHi hMinusMod hMinus
  · exact hBlock hp hPlusLo hPlusHi hPlusMod hPlus

#print axioms binary_cluster_impossible_at_3985

end OMA.Erdos1052Z11LowElevenBinaryClusterObstruction
