import Erdos1052PrimeIndexCertificates
import Erdos1052Z11NestedSophieDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EarlyBinarySophieComposites

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open private squarePower squarePower_ne_one from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6800

private def plusBlock (s : ℕ) : ℕ :=
  if 5 ∣ sophiePlus s then sophiePlus s / 5 else sophiePlus s

private def minusBlock (s : ℕ) : ℕ :=
  if 5 ∣ sophiePlus s then sophieMinus s else sophieMinus s / 5

private def BlockCheck (x : ℕ) : Prop :=
  10 ^ 361 < x ∧ x - 1 < 2 ^ 3300 ∧ squarePower x 3 3300 (x - 1) % x ≠ 1 % x

private instance (x : ℕ) : Decidable (BlockCheck x) := by
  unfold BlockCheck
  infer_instance

private def RowCheck (s : ℕ) : Prop :=
  plusBlock s * minusBlock s = (2 ^ (2 * s) + 1) / 5 ∧
    BlockCheck (plusBlock s) ∧ BlockCheck (minusBlock s)

private instance (s : ℕ) : Decidable (RowCheck s) := by
  unfold RowCheck
  infer_instance

private theorem row_checks {s : ℕ}
    (hs : s ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ))
    (hNe : s ≠ 3041) : RowCheck s := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (hNe rfl).elim | decide +kernel

private theorem not_prime_of_block_check {x : ℕ} (hx : BlockCheck x) : ¬ x.Prime := by
  intro hPrime
  have hSize : 3 < x := (by decide : (3 : ℕ) ≤ 10 ^ 361).trans_lt hx.1
  let hPrimeFact : Fact x.Prime := ⟨hPrime⟩
  have hThree : (3 : ZMod x) ≠ 0 := fun hZero =>
    hSize.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 x).mp hZero))
  exact (squarePower_ne_one hx.2.1 hx.2.2) (ZMod.pow_card_sub_one_eq_one hThree)

/-- Both normalized Sophie Germain factors have a base-three Fermat
witness of compositeness at the ten specified half-indices. -/
theorem early_binary_sophie_composite_blocks {s : ℕ}
    (hs : s ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ))
    (hNe : s ≠ 3041) :
    ∃ A B : ℕ, A * B = (2 ^ (2 * s) + 1) / 5 ∧
      10 ^ 361 < A ∧ 10 ^ 361 < B ∧ ¬ A.Prime ∧ ¬ B.Prime := by
  obtain ⟨hProd, hPlus, hMinus⟩ := row_checks hs hNe
  exact ⟨plusBlock s, minusBlock s, hProd, hPlus.1, hMinus.1,
    not_prime_of_block_check hPlus, not_prime_of_block_check hMinus⟩

/-- At half-index 3041, the normalized positive Sophie Germain factor
has a base-three Fermat witness of compositeness. -/
theorem binary_sophie_plus_composite_at_3041 :
    ∃ A B : ℕ, A * B = (2 ^ 6082 + 1) / 5 ∧
      10 ^ 361 < A ∧ 10 ^ 361 < B ∧ ¬ A.Prime := by
  let A := sophiePlus 3041 / 5
  let B := sophieMinus 3041
  have hData : A * B = (2 ^ 6082 + 1) / 5 ∧ BlockCheck A ∧ 10 ^ 361 < B := by
    dsimp only [A, B]
    decide +kernel
  exact ⟨A, B, hData.1, hData.2.1.1, hData.2.2, not_prime_of_block_check hData.2.1⟩

#print axioms early_binary_sophie_composite_blocks
#print axioms binary_sophie_plus_composite_at_3041

end OMA.Erdos1052Z11EarlyBinarySophieComposites
