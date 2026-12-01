import Erdos1052Z11NearSquareEarlyTraversal

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)

abbrev NearEightLargePrefixGuard := (ℕ × ℕ) → ℕ → ℕ → Bool
abbrev NearEightLargeLeaf := ℕ → ℕ → ℕ → List ℕ → (ℕ × ℕ) → Bool

def nearEightLargeHeadActive (guard : NearEightLargePrefixGuard)
    (base : ℕ × ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let (p,q,r) := head
  let R1 := extendProducts base p
  let R2 := extendProducts R1 q
  guard base 9 p && guard R1 8 q && guard R2 7 r

def nearEightLargeSixthCheck (guard : NearEightLargePrefixGuard) (leaf : NearEightLargeLeaf)
    (b c p q r s t : ℕ) (R5 : ℕ × ℕ) (u : ℕ) : Bool :=
  if guard R5 4 u then leaf b c u [p,q,r,s,t,u] (extendProducts R5 u) else true

def nearEightLargeAtFifth (guard : NearEightLargePrefixGuard) (leaf : NearEightLargeLeaf)
    (b c p q r s t : ℕ) (R5 : ℕ × ℕ) : Bool :=
  (squareSixthChoices b c p q r s t R5).all (nearEightLargeSixthCheck guard leaf b c p q r s t R5)

def nearEightLargeFifthCheck (guard : NearEightLargePrefixGuard) (leaf : NearEightLargeLeaf)
    (b c p q r s : ℕ) (R4 : ℕ × ℕ) (t : ℕ) : Bool :=
  if guard R4 5 t then nearEightLargeAtFifth guard leaf b c p q r s t (extendProducts R4 t)
  else true

def nearEightLargeAtFourth (guard : NearEightLargePrefixGuard) (leaf : NearEightLargeLeaf)
    (b c p q r s : ℕ) (R4 : ℕ × ℕ) : Bool :=
  (squareFifthChoices b c p q r s R4).all (nearEightLargeFifthCheck guard leaf b c p q r s R4)

def nearEightLargeFourthCheck (guard : NearEightLargePrefixGuard) (leaf : NearEightLargeLeaf)
    (b c p q r : ℕ) (R3 : ℕ × ℕ) (s : ℕ) : Bool :=
  if guard R3 6 s then nearEightLargeAtFourth guard leaf b c p q r s (extendProducts R3 s)
  else true

def nearEightLargeHeadCheck (guard : NearEightLargePrefixGuard) (leaf : NearEightLargeLeaf)
    (b c : ℕ) (base : ℕ × ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  if nearEightLargeHeadActive guard base head then
    let (p,q,r) := head
    let R3 := [p,q,r].foldl extendProducts base
    (squareFourthChoices b c p q r R3).all (nearEightLargeFourthCheck guard leaf b c p q r R3)
  else true

/-- Check a late traversal against each of the already covered first-six prefixes. -/
def nearEightLargeProfileCheck (guard : NearEightLargePrefixGuard) (leaf : NearEightLargeLeaf)
    (b c : ℕ) : Bool :=
  (squareHeads b c).all (nearEightLargeHeadCheck guard leaf b c (nearPrefixProducts b c []))

/-- These guards correspond to the numbers of small exteriors still to be inserted. -/
def NearEightLargePrefixGuards (guard : NearEightLargePrefixGuard) (b c p q r s t u : ℕ) : Prop :=
  guard (nearPrefixProducts b c []) 9 p = true ∧
  guard (nearPrefixProducts b c [p]) 8 q = true ∧
  guard (nearPrefixProducts b c [p,q]) 7 r = true ∧
  guard (nearPrefixProducts b c [p,q,r]) 6 s = true ∧
  guard (nearPrefixProducts b c [p,q,r,s]) 5 t = true ∧
  guard (nearPrefixProducts b c [p,q,r,s,t]) 4 u = true

theorem near_eight_large_profile_check_of_head_cover
    {guard : NearEightLargePrefixGuard} {leaf : NearEightLargeLeaf} {b c : ℕ}
    {base : ℕ × ℕ} {heads : List (ℕ × ℕ × ℕ)}
    (hBase : base = nearPrefixProducts b c []) (hCover : squareHeads b c = heads)
    (hCheck : heads.all (nearEightLargeHeadCheck guard leaf b c base) = true) :
    nearEightLargeProfileCheck guard leaf b c = true := by
  simpa only [nearEightLargeProfileCheck, hCover, ← hBase] using hCheck

theorem near_eight_large_leaf_of_profile_check
    {guard : NearEightLargePrefixGuard} {leaf : NearEightLargeLeaf} {b c p q r s t u : ℕ}
    (hCheck : nearEightLargeProfileCheck guard leaf b c = true)
    (hHead : (p,q,r) ∈ squareHeads b c)
    (hs : s ∈ squareFourthChoices b c p q r (nearPrefixProducts b c [p,q,r]))
    (ht : t ∈ squareFifthChoices b c p q r s (nearPrefixProducts b c [p,q,r,s]))
    (hu : u ∈ squareSixthChoices b c p q r s t (nearPrefixProducts b c [p,q,r,s,t]))
    (hGuards : NearEightLargePrefixGuards guard b c p q r s t u) :
    leaf b c u [p,q,r,s,t,u] (nearPrefixProducts b c [p,q,r,s,t,u]) = true := by
  obtain ⟨hpGuard, hqGuard, hrGuard, hsGuard, htGuard, huGuard⟩ := hGuards
  have hActive : nearEightLargeHeadActive guard (nearPrefixProducts b c []) (p,q,r) = true := by
    change (guard (nearPrefixProducts b c []) 9 p &&
      guard (nearPrefixProducts b c [p]) 8 q &&
      guard (nearPrefixProducts b c [p,q]) 7 r) = true
    rw [hpGuard, hqGuard, hrGuard]
    rfl
  have hHeadCheck := List.all_eq_true.mp hCheck _ hHead
  rw [nearEightLargeHeadCheck, if_pos hActive] at hHeadCheck
  have hsCheck := List.all_eq_true.mp hHeadCheck _ hs
  change (nearEightLargeFourthCheck guard leaf b c p q r (nearPrefixProducts b c [p,q,r]) s = true) at hsCheck
  rw [nearEightLargeFourthCheck, if_pos hsGuard] at hsCheck
  have htCheck := List.all_eq_true.mp hsCheck _ ht
  change (nearEightLargeFifthCheck guard leaf b c p q r s (nearPrefixProducts b c [p,q,r,s]) t = true) at htCheck
  rw [nearEightLargeFifthCheck, if_pos htGuard] at htCheck
  have huCheck := List.all_eq_true.mp htCheck _ hu
  change (nearEightLargeSixthCheck guard leaf b c p q r s t
    (nearPrefixProducts b c [p,q,r,s,t]) u = true) at huCheck
  rw [nearEightLargeSixthCheck, if_pos huGuard] at huCheck
  exact huCheck

#print axioms near_eight_large_profile_check_of_head_cover
#print axioms near_eight_large_leaf_of_profile_check

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
