import Erdos1052Z11NearExactTenSixthSourceCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

open private squarePower from Erdos1052PrimeIndexCertificates
open private fermat_check_of_prime from Erdos1052Z11NearExactTenSixthSourceCandidates

/-- A discarded value, with a proper divisor or a Fermat witness in base two or three. -/
private def omissionCheck (x witness : ℕ) : Bool :=
  if witness < 4 then
    decide (0 < witness ∧ witness < x ∧ x - 1 < 2 ^ 104) &&
      !(squarePower x witness 104 (x - 1) % x == 1 % x)
  else decide (1 < witness ∧ witness < x ∧ witness ∣ x)

private theorem not_prime_of_omission {x witness : ℕ} (hCheck : omissionCheck x witness = true) :
    ¬ x.Prime := by
  intro hPrime
  unfold omissionCheck at hCheck
  split at hCheck
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hCheck
    obtain ⟨⟨hPos,hLt,hBits⟩,hFail⟩ := hCheck
    have hFermat := fermat_check_of_prime hPrime hPos hLt hBits
    simp only [hFermat, beq_self_eq_true, Bool.not_true, Bool.false_eq_true] at hFail
  · have ⟨hPos,hLt,hDvd⟩ := of_decide_eq_true hCheck
    rcases (Nat.dvd_prime hPrime).mp hDvd with hOne | hEq <;> omega

/-- A sorted lookup tree of verified exclusions shared by the four profiles. -/
inductive OmissionTree where
  | leaf (witnesses : List (ℕ × ℕ))
  | branch (pivot : ℕ) (left right : OmissionTree)

namespace OmissionTree

def contains : OmissionTree → ℕ → Bool
  | .leaf rows, x => rows.any fun r => r.1 == x
  | .branch pivot left right, x => if x < pivot then left.contains x else right.contains x

def checked : OmissionTree → Bool
  | .leaf rows => rows.all fun r => omissionCheck r.1 r.2
  | .branch _ left right => left.checked && right.checked

theorem omits_prime_eq_false {tree : OmissionTree} (hTree : tree.checked = true) :
    ∀ x, x.Prime → tree.contains x = false := by
  induction tree with
  | leaf rows =>
    intro x hx
    cases h : (OmissionTree.leaf rows).contains x with
    | false => rfl
    | true =>
      change (rows.any fun r => r.1 == x) = true at h
      obtain ⟨⟨y,witness⟩,hRow,hEq⟩ := List.any_eq_true.mp h
      have hy : y = x := by simpa using hEq
      subst y
      exact (not_prime_of_omission (List.all_eq_true.mp hTree (x,witness) hRow) hx).elim
  | branch pivot left right ihLeft ihRight =>
    intro x hx
    simp only [checked, Bool.and_eq_true] at hTree
    simp only [contains]
    split
    · exact ihLeft hTree.1 x hx
    · exact ihRight hTree.2 x hx

end OmissionTree

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
