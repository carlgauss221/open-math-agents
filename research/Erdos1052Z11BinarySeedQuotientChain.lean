import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.GeomSum

namespace OMA.Erdos1052Z11BinarySeedQuotientChain

private def seedAt (a : ℕ) : ℕ := 2 ^ (2 * a) + 1

/-- A multiplication of the odd index contributes one large quotient. -/
private theorem seed_quotient_step {a q : ℕ} (ha : 0 < a) (hq : Odd q) (hqLo : 2503 ≤ q) :
    ∃ d : ℕ, ((10 : ℕ) ^ 107) ^ 14 < d ∧ seedAt (a * q) = seedAt a * d := by
  have hDvd : seedAt a ∣ seedAt (a * q) := by
    have hPower : (2 : ℕ) ^ (2 * (a * q)) = ((2 : ℕ) ^ (2 * a)) ^ q := by
      rw [← Nat.mul_assoc, pow_mul]
    change 2 ^ (2 * a) + 1 ∣ 2 ^ (2 * (a * q)) + 1
    rw [hPower]
    simpa only [one_pow] using hq.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (2 * a)) 1
  have hDiff : 2502 ≤ a * (q - 1) := by
    simpa only [one_mul] using
      Nat.mul_le_mul (show 1 ≤ a from ha) (show 2502 ≤ q - 1 by omega)
  have hProduct : a * q = a * (q - 1) + a := by
    calc
      a * q = a * ((q - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = a * (q - 1) + a := by rw [Nat.mul_add, Nat.mul_one]
  have hGap : 2 * a + 5004 ≤ 2 * (a * q) := by omega
  have hSeedLe : seedAt a ≤ (2 : ℕ) ^ (2 * a + 1) := by
    have hPos := Nat.pow_pos (n := 2 * a) Nat.zero_lt_two
    unfold seedAt
    rw [pow_succ]
    omega
  have hLarge : seedAt a * (2 : ℕ) ^ 5003 < seedAt (a * q) := calc
    _ ≤ (2 : ℕ) ^ (2 * a + 1) * 2 ^ 5003 := Nat.mul_le_mul_right _ hSeedLe
    _ = (2 : ℕ) ^ (2 * a + 5004) := by rw [← pow_add]
    _ ≤ (2 : ℕ) ^ (2 * (a * q)) := Nat.pow_le_pow_right Nat.zero_lt_two hGap
    _ < seedAt (a * q) := Nat.lt_succ_self _
  let d := seedAt (a * q) / seedAt a
  have hMul : seedAt a * d = seedAt (a * q) := Nat.mul_div_cancel' hDvd
  rw [← hMul] at hLarge
  have hCut : ((10 : ℕ) ^ 107) ^ 14 < (2 : ℕ) ^ 5003 := by decide +kernel
  exact ⟨d, hCut.trans (Nat.lt_of_mul_lt_mul_left hLarge), hMul.symm⟩

/-- The binary seed has one large quotient for each entry in the odd factor list. -/
theorem binary_seed_quotient_chain {A : List ℕ} (hA : ∀ q ∈ A, Odd q ∧ 2503 ≤ q) :
    ∃ D : List ℕ, D.length = A.length ∧
      (∀ x ∈ D, ((10 : ℕ) ^ 107) ^ 14 < x) ∧
      2 ^ (2 * A.prod) + 1 = 5 * D.prod := by
  induction A with
  | nil => exact ⟨[], rfl, by simp, by decide +kernel⟩
  | cons q tail ih =>
    have hq := hA q List.mem_cons_self
    have hTail (x : ℕ) (hx : x ∈ tail) := hA x (List.mem_cons_of_mem q hx)
    have hPos : 0 < tail.prod :=
      List.prod_pos fun x hx => (by decide : 0 < 2503).trans_le (hTail x hx).2
    obtain ⟨D, hLen, hLarge, hFactor⟩ := ih hTail
    obtain ⟨d, hd, hStep⟩ := seed_quotient_step hPos hq.1 hq.2
    refine ⟨d :: D, by simp [hLen], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hd
      · exact hLarge x hx
    · simp only [List.prod_cons]
      change seedAt (q * tail.prod) = 5 * (d * D.prod)
      change seedAt tail.prod = 5 * D.prod at hFactor
      rw [Nat.mul_comm q tail.prod, hStep, hFactor]
      ac_rfl

end OMA.Erdos1052Z11BinarySeedQuotientChain
