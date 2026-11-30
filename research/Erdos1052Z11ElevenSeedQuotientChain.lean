import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.GeomSum

namespace OMA.Erdos1052Z11ElevenSeedQuotientChain

private def seedAt (a : ℕ) : ℕ := 1 + 11 ^ (2 * a)

set_option exponentiation.threshold 379 in
private theorem seed_quotient_step {a q : ℕ} (ha : 0 < a) (hq : Odd q) (hqLo : 191 ≤ q) :
    ∃ d : ℕ, (11 : ℕ) ^ 379 < d ∧ seedAt (a * q) = seedAt a * d := by
  have hDvd : seedAt a ∣ seedAt (a * q) := by
    have hPower : (11 : ℕ) ^ (2 * (a * q)) = ((11 : ℕ) ^ (2 * a)) ^ q := by
      rw [← Nat.mul_assoc, pow_mul]
    change 1 + 11 ^ (2 * a) ∣ 1 + 11 ^ (2 * (a * q))
    rw [hPower]
    simpa only [one_pow] using hq.nat_add_dvd_pow_add_pow 1 ((11 : ℕ) ^ (2 * a))
  have hDiff : 190 ≤ a * (q - 1) := by
    simpa only [one_mul] using
      Nat.mul_le_mul (show 1 ≤ a from ha) (show 190 ≤ q - 1 by omega)
  have hProduct : a * q = a * (q - 1) + a := by
    calc
      a * q = a * ((q - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = a * (q - 1) + a := by rw [Nat.mul_add, Nat.mul_one]
  have hGap : 2 * a + 380 ≤ 2 * (a * q) := by omega
  have hSeedLe : seedAt a ≤ (11 : ℕ) ^ (2 * a + 1) := by
    have hPos := Nat.pow_pos (n := 2 * a) (by decide : 0 < (11 : ℕ))
    unfold seedAt
    rw [pow_succ]
    omega
  have hLarge : seedAt a * (11 : ℕ) ^ 379 < seedAt (a * q) := calc
    _ ≤ (11 : ℕ) ^ (2 * a + 1) * 11 ^ 379 := Nat.mul_le_mul_right _ hSeedLe
    _ = (11 : ℕ) ^ (2 * a + 380) := by rw [← pow_add]
    _ ≤ (11 : ℕ) ^ (2 * (a * q)) := Nat.pow_le_pow_right (by decide) hGap
    _ < seedAt (a * q) := Nat.lt_add_of_pos_left (by decide)
  let d := seedAt (a * q) / seedAt a
  have hMul : seedAt a * d = seedAt (a * q) := Nat.mul_div_cancel' hDvd
  rw [← hMul] at hLarge
  exact ⟨d, Nat.lt_of_mul_lt_mul_left hLarge, hMul.symm⟩

set_option exponentiation.threshold 394 in
/-- The eleven seed contributes one quotient above 10^394 for every odd factor in the list. -/
theorem eleven_seed_quotient_chain_large {A : List ℕ} (hA : ∀ p ∈ A, Odd p ∧ 191 ≤ p) :
    ∃ D : List ℕ, D.length = A.length ∧ (∀ x ∈ D, 10 ^ 394 < x) ∧
      1 + 11 ^ (2 * A.prod) = 122 * D.prod := by
  induction A with
  | nil => exact ⟨[], rfl, by simp, by decide +kernel⟩
  | cons q tail ih =>
    have hq := hA q List.mem_cons_self
    have hTail (p : ℕ) (hp : p ∈ tail) := hA p (List.mem_cons_of_mem q hp)
    have hPos : 0 < tail.prod :=
      List.prod_pos fun p hp => (by decide : 0 < 191).trans_le (hTail p hp).2
    obtain ⟨D, hLength, hLarge, hFactor⟩ := ih hTail
    obtain ⟨d, hd, hStep⟩ := seed_quotient_step hPos hq.1 hq.2
    refine ⟨d :: D, by simp [hLength], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (by decide +kernel : (10 : ℕ) ^ 394 < 11 ^ 379).trans hd
      · exact hLarge x hx
    · simp only [List.prod_cons]
      change seedAt (q * tail.prod) = 122 * (d * D.prod)
      change seedAt tail.prod = 122 * D.prod at hFactor
      rw [Nat.mul_comm q tail.prod, hStep, hFactor]
      ac_rfl

set_option exponentiation.threshold 394 in
/-- The eleven seed contributes one quotient above 10^265 for every odd factor in the list. -/
theorem eleven_seed_quotient_chain {A : List ℕ} (hA : ∀ p ∈ A, Odd p ∧ 191 ≤ p) :
    ∃ D : List ℕ, D.length = A.length ∧ (∀ x ∈ D, 10 ^ 265 < x) ∧
      1 + 11 ^ (2 * A.prod) = 122 * D.prod := by
  obtain ⟨D, hLen, hLarge, hFactor⟩ := eleven_seed_quotient_chain_large hA
  have hFloor : (10 : ℕ) ^ 265 ≤ 10 ^ 394 :=
    Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 265 ≤ 394)
  exact ⟨D, hLen, fun x hx => hFloor.trans_lt (hLarge x hx), hFactor⟩

end OMA.Erdos1052Z11ElevenSeedQuotientChain
