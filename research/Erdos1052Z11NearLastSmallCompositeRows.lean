import Erdos1052Z11NearLastSmallFastParents
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearLastSmallCompositeRows

open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedCheck nearLastSmallSeedRows)
open OMA.Erdos1052Z11NearLastSmallFastSeedCheck (fast_last_small_seed_check_eq)
open OMA.Erdos1052Z11NearLastSmallLowPowersSupport (checkLowParent checkLowMultiplier)
open OMA.Erdos1052Z11NearLastSmallFastParents (nearLastSmallFastParents)
open private original_parent_mem_fast from Erdos1052Z11NearLastSmallFastParents

private def lastSmallComposite (q : ℕ) : Bool :=
  decide (q = 710240222356416248275737837933167739040194817 ∨
    q = 41046247933115410878427565605775102063678977 ∨
    q = 98504701578953499676210122277917592329013)

private theorem not_prime_of_proper_divisor {q d : ℕ} (hDvd : d ∣ q)
    (hOne : d ≠ 1) (hSelf : d ≠ q) : ¬ q.Prime := fun hPrime =>
  ((Nat.dvd_prime hPrime).mp hDvd).elim hOne hSelf

private theorem not_prime_of_last_small_composite {q : ℕ}
    (hCheck : lastSmallComposite q = true) : ¬ q.Prime := by
  rw [lastSmallComposite, decide_eq_true_eq] at hCheck
  rcases hCheck with rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 41729)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact not_prime_of_proper_divisor (d := 443)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact not_prime_of_proper_divisor (d := 491)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The bounded residue check, with the three composite candidates certified separately. -/
def exactLowParent (m d : ℕ) : Bool :=
  checkLowParent m d || lastSmallComposite (m * d - 1)

def exactLowMultiplier (m : ℕ) : Bool :=
  (nearLastSmallParentProducts m).all (exactLowParent m)

def LastSmallPrimeRows (b c j : ℕ) : Prop :=
  ∀ m ∈ nearLastSmallMultipliersAtPower b c j, ∀ d ∈ nearLastSmallParentProducts m,
    (m * d - 1).Prime → nearLastSmallSeedCheck (m * d - 1) = true

theorem prime_rows_of_checked {b c j : ℕ}
    (hCheck : nearLastSmallSeedRows b c j = true) : LastSmallPrimeRows b c j := by
  intro m hm d hd _
  exact List.all_eq_true.mp (List.all_eq_true.mp hCheck m hm) d hd

theorem prime_rows_of_checked_multipliers {b c j : ℕ} {xs : List ℕ}
    (hCoverage : ∀ m ∈ nearLastSmallMultipliersAtPower b c j, m ∈ xs)
    (hChecks : xs.all exactLowMultiplier = true) : LastSmallPrimeRows b c j := by
  intro m hm d hd hPrime
  have hParent : exactLowParent m d = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hChecks m (hCoverage m hm)) d hd
  rcases Bool.or_eq_true_iff.mp hParent with hCheck | hComposite
  · simpa only [checkLowParent, fast_last_small_seed_check_eq] using hCheck
  · exact (not_prime_of_last_small_composite hComposite hPrime).elim

theorem exact_parents_of_checked {m : ℕ} {ps : List ℕ}
    (hChecked : ps.all (checkLowParent m) = true) : ps.all (exactLowParent m) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  exact Bool.or_eq_true_iff.mpr (Or.inl (List.all_eq_true.mp hChecked d hd))

theorem exact_multipliers_of_checked {xs : List ℕ}
    (hChecked : xs.all checkLowMultiplier = true) : xs.all exactLowMultiplier = true := by
  apply List.all_eq_true.mpr
  intro m hm
  exact exact_parents_of_checked (List.all_eq_true.mp hChecked m hm)

theorem exact_low_multiplier_of_fast_parents {m : ℕ}
    (hChecked : (nearLastSmallFastParents m).all (exactLowParent m) = true) :
    exactLowMultiplier m = true := by
  apply List.all_eq_true.mpr
  intro d hd
  exact List.all_eq_true.mp hChecked d (original_parent_mem_fast hd)

#print axioms prime_rows_of_checked
#print axioms prime_rows_of_checked_multipliers
#print axioms exact_parents_of_checked
#print axioms exact_multipliers_of_checked
#print axioms exact_low_multiplier_of_fast_parents

end OMA.Erdos1052Z11NearLastSmallCompositeRows
