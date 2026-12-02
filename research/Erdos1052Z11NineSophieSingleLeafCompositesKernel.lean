import Erdos1052Z11EarlyBinarySophieComposites

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private squarePower squarePower_ne_one from Erdos1052PrimeIndexCertificates

set_option exponentiation.threshold 11000

abbrev nineSophiePlusBlock (u : ℕ) : ℕ := plusBlock u

abbrev nineSophieMinusBlock (u : ℕ) : ℕ := minusBlock u

private def BlockCheck (x : ℕ) : Prop :=
  10 ^ 361 < x ∧ x - 1 < 2 ^ 5200 ∧ squarePower x 3 5200 (x - 1) % x ≠ 1 % x

private instance (x : ℕ) : Decidable (BlockCheck x) := by
  unfold BlockCheck
  infer_instance

private def RowCheck (u : ℕ) : Prop :=
  nineSophiePlusBlock u * nineSophieMinusBlock u = (2 ^ (2 * u) + 1) / 5 ∧
    BlockCheck (nineSophiePlusBlock u) ∧ BlockCheck (nineSophieMinusBlock u)

private instance (u : ℕ) : Decidable (RowCheck u) := by
  unfold RowCheck
  infer_instance

def nineSophieSingleLeafRowCheck (u : ℕ) : Bool := decide (RowCheck u)

private theorem not_prime_of_block_check {x : ℕ} (hx : BlockCheck x) : ¬ x.Prime := by
  intro hPrime
  have hSize : 3 < x := (by decide : (3 : ℕ) ≤ 10 ^ 361).trans_lt hx.1
  let hPrimeFact : Fact x.Prime := ⟨hPrime⟩
  have hThree : (3 : ZMod x) ≠ 0 := fun hZero =>
    hSize.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 x).mp hZero))
  exact (squarePower_ne_one hx.2.1 hx.2.2) (ZMod.pow_card_sub_one_eq_one hThree)

theorem nine_sophie_single_leaf_composites_of_check {u : ℕ}
    (h : nineSophieSingleLeafRowCheck u = true) :
    nineSophiePlusBlock u * nineSophieMinusBlock u = (2 ^ (2 * u) + 1) / 5 ∧
      10 ^ 361 < nineSophiePlusBlock u ∧ 10 ^ 361 < nineSophieMinusBlock u ∧
      ¬ (nineSophiePlusBlock u).Prime ∧ ¬ (nineSophieMinusBlock u).Prime := by
  change decide (RowCheck u) = true at h
  obtain ⟨hProd, hPlus, hMinus⟩ := of_decide_eq_true h
  exact ⟨hProd, hPlus.1, hMinus.1, not_prime_of_block_check hPlus, not_prime_of_block_check hMinus⟩

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
