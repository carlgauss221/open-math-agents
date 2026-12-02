import Erdos1052Z11EarlyBinarySophieComposites

namespace OMA.Erdos1052Z11NineSophieSingletonChainComposites

open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private squarePower squarePower_ne_one from Erdos1052PrimeIndexCertificates

set_option Elab.async false
set_option maxRecDepth 85000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 16000

abbrev sophieSingletonChainBlock (sign : Bool) (u : ℕ) : ℕ :=
  if sign then plusBlock u else minusBlock u

def BlockObstruction (x : ℕ) : Prop :=
  ¬ x.Prime ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q < 907039141 ∧ q ∣ x + 1

private def FermatCheck (x : ℕ) : Prop :=
  3 < x ∧ x - 1 < 2 ^ 15500 ∧ squarePower x 3 15500 (x - 1) % x ≠ 1 % x

private instance (x : ℕ) : Decidable (FermatCheck x) := by
  unfold FermatCheck
  infer_instance

private def SuccessorCheck (x d : ℕ) : Prop :=
  1 < d ∧ ¬ 2 ∣ d ∧ ¬ 11 ∣ d ∧ d < 907039141 ∧ d ∣ x + 1

private instance (x d : ℕ) : Decidable (SuccessorCheck x d) := by
  unfold SuccessorCheck
  infer_instance

private def blockCheck (x d : ℕ) : Bool :=
  if d = 0 then decide (FermatCheck x) else decide (SuccessorCheck x d)

private theorem obstruction_of_check {x d : ℕ} (h : blockCheck x d = true) :
    BlockObstruction x := by
  unfold blockCheck at h
  split at h
  · left
    intro hPrime
    obtain ⟨hSize, hFuel, hFermat⟩ := of_decide_eq_true h
    let hPrimeFact : Fact x.Prime := ⟨hPrime⟩
    have hThree : (3 : ZMod x) ≠ 0 := fun hZero =>
      hSize.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 x).mp hZero))
    exact (squarePower_ne_one hFuel hFermat) (ZMod.pow_card_sub_one_eq_one hThree)
  · right
    obtain ⟨hGt, hTwo, hEleven, hLt, hDvd⟩ := of_decide_eq_true h
    obtain ⟨q, hPrime, hqd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hGt)
    exact ⟨q, hPrime, fun he => hTwo (he ▸ hqd), fun he => hEleven (he ▸ hqd),
      (Nat.le_of_dvd (by omega) hqd).trans_lt hLt, hqd.trans hDvd⟩

structure ChainRow where
  index : ℕ
  negativeDivisor : ℕ
  positiveDivisor : ℕ

private def checkRow (row : ChainRow) : Bool :=
  blockCheck (sophieSingletonChainBlock false row.index) row.negativeDivisor &&
    blockCheck (sophieSingletonChainBlock true row.index) row.positiveDivisor

private def page00 : List ChainRow :=
  [⟨12743, 3, 3⟩, ⟨12757, 3, 3⟩, ⟨12763, 0, 262657⟩, ⟨12821, 3, 3⟩, ⟨12823, 3, 3⟩, ⟨12911, 3,
   3⟩, ⟨12953, 241, 3275507⟩, ⟨12979, 14177, 44497⟩, ⟨12983, 3, 3⟩]

private theorem page00_checked : page00.all checkRow = true := by decide +kernel

private def page01 : List ChainRow :=
  [⟨13003, 659371, 73⟩, ⟨13009, 577, 5⟩, ⟨13033, 0, 0⟩, ⟨13049, 241, 5⟩, ⟨13109, 3, 3⟩, ⟨13121,
   26881, 443⟩, ⟨13127, 3, 3⟩, ⟨13159, 3, 3⟩, ⟨13163, 37, 7⟩]

private theorem page01_checked : page01.all checkRow = true := by decide +kernel

private def page02 : List ChainRow :=
  [⟨13229, 3, 3⟩, ⟨13259, 4937, 7⟩, ⟨13309, 3, 3⟩, ⟨13337, 241, 23⟩, ⟨13339, 0, 2593⟩, ⟨13441,
   17047297, 0⟩, ⟨13457, 97, 43103⟩, ⟨13469, 3, 3⟩, ⟨13537, 0, 467⟩]

private theorem page02_checked : page02.all checkRow = true := by decide +kernel

private def page03 : List ChainRow :=
  [⟨13597, 3, 3⟩, ⟨13619, 2083, 7⟩, ⟨13633, 3457, 3499⟩, ⟨13669, 3, 3⟩, ⟨13681, 6281281, 67⟩,
   ⟨13687, 3, 3⟩, ⟨13721, 241, 157⟩, ⟨13723, 449, 73⟩, ⟨13757, 3, 3⟩]

private theorem page03_checked : page03.all checkRow = true := by decide +kernel

private def page04 : List ChainRow :=
  [⟨13763, 41849, 7⟩, ⟨13781, 3, 3⟩, ⟨13829, 3, 3⟩, ⟨13831, 3, 3⟩, ⟨13841, 97, 59⟩, ⟨13873, 577,
   23⟩, ⟨13903, 3, 3⟩, ⟨13907, 5, 7⟩, ⟨13913, 241, 463⟩]

private theorem page04_checked : page04.all checkRow = true := by decide +kernel

private def page05 : List ChainRow :=
  [⟨14029, 3, 3⟩, ⟨14057, 241, 103⟩, ⟨14081, 7681, 991⟩, ⟨14087, 3, 3⟩, ⟨14207, 3, 3⟩, ⟨14221,
   3, 3⟩, ⟨14249, 241, 5⟩, ⟨14387, 5, 7⟩, ⟨14401, 0, 23⟩]

private theorem page05_checked : page05.all checkRow = true := by decide +kernel

private def page06 : List ChainRow :=
  [⟨14407, 3, 3⟩, ⟨14423, 3, 3⟩, ⟨14447, 3, 3⟩, ⟨14449, 577, 5⟩, ⟨14461, 3, 3⟩, ⟨14549, 3, 3⟩,
   ⟨14563, 13007, 262657⟩, ⟨14657, 0, 23⟩, ⟨14669, 3, 3⟩]

private theorem page06_checked : page06.all checkRow = true := by decide +kernel

private def page07 : List ChainRow :=
  [⟨14699, 0, 7⟩, ⟨14731, 56401, 73⟩, ⟨14753, 193, 23⟩, ⟨14771, 881, 7⟩, ⟨14779, 323951,
   262657⟩, ⟨14783, 3, 3⟩, ⟨14797, 3, 3⟩, ⟨14821, 3, 3⟩, ⟨14831, 3, 3⟩]

private theorem page07_checked : page07.all checkRow = true := by decide +kernel

private def page08 : List ChainRow :=
  [⟨14879, 3, 3⟩, ⟨15017, 241, 23⟩, ⟨15031, 3, 3⟩, ⟨15077, 3, 3⟩, ⟨15173, 3, 3⟩, ⟨15289, 433,
   5⟩, ⟨15331, 37, 73⟩, ⟨15349, 3, 3⟩, ⟨15413, 3, 3⟩]

private theorem page08_checked : page08.all checkRow = true := by decide +kernel

def singletonChainRows : List ChainRow :=
  page00 ++ page01 ++ page02 ++ page03 ++ page04 ++ page05 ++ page06 ++ page07 ++ page08

private theorem singleton_chain_rows_checked : singletonChainRows.all checkRow = true := by
  simp only [singletonChainRows, List.all_append,
    page00_checked, page01_checked, page02_checked, page03_checked, page04_checked,
    page05_checked, page06_checked, page07_checked, page08_checked, Bool.and_self]

theorem singleton_chain_row_obstruction {row : ChainRow} (hr : row ∈ singletonChainRows)
    (sign : Bool) : BlockObstruction (sophieSingletonChainBlock sign row.index) := by
  have hCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp singleton_chain_rows_checked row hr)
  cases sign
  · exact obstruction_of_check hCheck.1
  · exact obstruction_of_check hCheck.2

#print axioms singleton_chain_row_obstruction

end OMA.Erdos1052Z11NineSophieSingletonChainComposites
