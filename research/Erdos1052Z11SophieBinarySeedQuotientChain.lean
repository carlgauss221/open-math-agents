import Erdos1052Z11BinarySeedQuotientChain
import Erdos1052Z11Core45SeedSmallOrders
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieBinarySeedQuotientChain

open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open private seedAt seed_quotient_step from Erdos1052Z11BinarySeedQuotientChain

set_option exponentiation.threshold 2600

/-- Splitting the first binary seed by Sophie Germain's identity adds a large
factor to the quotient chain. Every factor exceeds `10 ^ 751`. -/
theorem binary_seed_quotient_chain_with_sophie_large {A : List ℕ}
    (hA : ∀ q ∈ A, Odd q ∧ 2503 ≤ q) (hne : A ≠ []) :
    ∃ D : List ℕ, D.length = A.length + 1 ∧
      (∀ x ∈ D, 10 ^ 751 < x) ∧ 2 ^ (2 * A.prod) + 1 = 5 * D.prod := by
  induction A with
  | nil => exact (hne rfl).elim
  | cons q tail ih =>
    obtain ⟨hqOdd, hqLo⟩ := hA q List.mem_cons_self
    cases tail with
    | nil =>
      have hm4 : (2 * q) % 4 = 2 := by
        obtain ⟨k, hk⟩ := hqOdd
        omega
      obtain ⟨X, Y, hProd, hX, hY, _, _⟩ :=
        binary_quotient_two_factor_bounds hm4 (by omega : 6 ≤ 2 * q)
      have hLarge : 5 * 10 ^ 751 < (2 : ℕ) ^ (2 * ((2 * q) / 4)) :=
        (by decide +kernel : 5 * 10 ^ 751 < (2 : ℕ) ^ 2502).trans_le
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      refine ⟨[X, Y], by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Nat.lt_of_mul_lt_mul_left (hLarge.trans_le hX)
        · exact Nat.lt_of_mul_lt_mul_left (hLarge.trans_le hY)
      · simpa only [List.prod_cons, List.prod_nil, Nat.mul_one] using
          (Nat.mul_div_cancel' (five_dvd_binary_seed hm4)).symm.trans (congrArg (5 * ·) hProd)
    | cons r tail =>
      have hTail (x : ℕ) (hx : x ∈ r :: tail) := hA x (List.mem_cons_of_mem q hx)
      have hPos : 0 < (r :: tail).prod :=
        List.prod_pos fun x hx => (by decide : 0 < 2503).trans_le (hTail x hx).2
      obtain ⟨D, hLen, hLarge, hFactor⟩ := ih hTail (List.cons_ne_nil r tail)
      obtain ⟨d, hd, hStep⟩ := seed_quotient_step hPos hqOdd hqLo
      refine ⟨d :: D, by simp [hLen], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (by decide +kernel : 10 ^ 751 < ((10 : ℕ) ^ 107) ^ 14).trans hd
        · exact hLarge x hx
      · simp only [List.prod_cons]
        change seedAt (q * (r :: tail).prod) = 5 * (d * D.prod)
        change seedAt (r :: tail).prod = 5 * D.prod at hFactor
        rw [Nat.mul_comm q (r :: tail).prod, hStep, hFactor]
        ac_rfl

/-- Splitting the first binary seed by Sophie Germain's identity adds a large
factor to the quotient chain. -/
theorem binary_seed_quotient_chain_with_sophie {A : List ℕ}
    (hA : ∀ q ∈ A, Odd q ∧ 2503 ≤ q) (hne : A ≠ []) :
    ∃ D : List ℕ, D.length = A.length + 1 ∧
      (∀ x ∈ D, 10 ^ 264 < x) ∧ 2 ^ (2 * A.prod) + 1 = 5 * D.prod := by
  obtain ⟨D, hLen, hLarge, hFactor⟩ := binary_seed_quotient_chain_with_sophie_large hA hne
  have hFloor : (10 : ℕ) ^ 264 ≤ 10 ^ 751 :=
    Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 264 ≤ 751)
  exact ⟨D, hLen, fun x hx => hFloor.trans_lt (hLarge x hx), hFactor⟩

end OMA.Erdos1052Z11SophieBinarySeedQuotientChain
