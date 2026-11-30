import Erdos1052Z11BinarySophieSupplierObstruction
import Erdos1052Z11NearThreeSeedTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenElevenSupplier

open OMA.Erdos1052Z11SophieSupplierObstruction (no_sophie_factor_supplier)
open OMA.Erdos1052Z11NearThreeSeedTail (NearThreeSeedTail)
open private sophie_factor_size_and_residue from Erdos1052Z11BinarySophieSupplierObstruction

/-- A Sophie factor cannot supply a prime whose successor has binary
valuation at least the half index minus 700. -/
theorem binary_sophie_factor_cannot_supply_successor_of_binary_weight {s r u F : ℕ}
    (hs : 2503 ≤ s) (hr : 0 < r) (hR : (2 : ℕ) ^ (s - 700) ∣ r + 1)
    (hF : F = 2 ^ s + 1 - 2 ^ ((s + 1) / 2) ∨
      F = 2 ^ s + 1 + 2 ^ ((s + 1) / 2))
    (hu : u ∣ F) : ¬ r ∣ u + 1 := by
  obtain ⟨hFHi, t, ht⟩ := sophie_factor_size_and_residue hs hF
  have hFPos : 0 < F := ht.symm ▸ Nat.succ_pos _
  have huPos : 0 < u := by
    obtain ⟨K, hK⟩ := hu
    exact Nat.pos_of_mul_pos_right (hK ▸ hFPos)
  have hMod : ∃ z : ℕ, F = 2 ^ ((2 * s) / 4) * z + 1 := by
    obtain ⟨d, hd⟩ := pow_dvd_pow 2 (by omega : (2 * s) / 4 ≤ (s + 1) / 2)
    exact ⟨d * t, by rw [ht, hd, Nat.mul_assoc]⟩
  have hHalf : (2 * s) / 2 = s := by omega
  have hFHi' : F ≤ 2 ^ ((2 * s) / 2 + 1) := by simpa only [hHalf] using hFHi
  have hWeight : (2 : ℕ) ^ ((2 * s) / 2 - 700) ∣ r + 1 := by
    simpa only [hHalf] using hR
  exact no_sophie_factor_supplier (m := 2 * s) (by omega) huPos hr hFHi' hMod hu hWeight

/-- The supplier of the nonseed in a saturated close-profile tail is the
representative of the eleven seed. -/
theorem near_three_seed_tail_eleven_supplies_nonseed {T : Finset ℕ} {m e : ℕ}
    (tail : NearThreeSeedTail T m e) (hm : 5700 ≤ m) :
    tail.nonseedPrime ∣ tail.elevenPrime + 1 ∧ tail.nonseedPrime + 1 ≤ tail.elevenPrime := by
  let s := m / 2
  have hs : 2503 ≤ s := by dsimp only [s]; omega
  have hWeight : (2 : ℕ) ^ (s - 700) ∣ tail.nonseedPrime + 1 :=
    (pow_dvd_pow 2 (by dsimp only [s]; omega : s - 700 ≤ m - 3273)).trans tail.nonseed_binary_dvd
  have hMinus : tail.minusPrime ∣ 2 ^ s + 1 - 2 ^ ((s + 1) / 2) :=
    ⟨_, tail.minus_eq⟩
  have hPlus : tail.plusPrime ∣ 2 ^ s + 1 + 2 ^ ((s + 1) / 2) :=
    ⟨_, tail.plus_eq⟩
  obtain ⟨p, hp, hpDvd, hpLe⟩ := tail.nonseed_source
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact (binary_sophie_factor_cannot_supply_successor_of_binary_weight
      hs tail.nonseed_prime.pos hWeight (Or.inl rfl) hMinus hpDvd).elim
  · exact (binary_sophie_factor_cannot_supply_successor_of_binary_weight
      hs tail.nonseed_prime.pos hWeight (Or.inr rfl) hPlus hpDvd).elim
  · exact ⟨hpDvd, hpLe⟩

#print axioms binary_sophie_factor_cannot_supply_successor_of_binary_weight
#print axioms near_three_seed_tail_eleven_supplies_nonseed

end OMA.Erdos1052Z11NearSixteenElevenSupplier
