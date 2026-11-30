import Erdos1052Z11NearExactTwelveEighthBroadCatalogData
import Erdos1052Z11NearExactTwelveBeforeEighthData
import Erdos1052Z11NearExactTwelveEighthSeedSupportData
import Erdos1052Z11NearExactTenSeedRawSourceWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawGcdSourceWindow)
open OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport
  (eighthSeedFloor eighthSeedCap eighthSeedCoreMultiplierList eighthSeedMixedFactorList)
open private gcdWindowCandidate mem_raw_gcd_source_window from Erdos1052Z11NearExactTenSeedRawSourceWindow
open private prime_coprime_small_prime_product from Erdos1052Z11NearExactTenSixthSourceCandidates

/-- Enumerate the bounded successor form and apply the small-prime gcd test. -/
def wRawRow (aMax jCount d : ℕ) : List ℕ :=
  rawGcdSourceWindow aMax jCount eighthSeedCap d eighthSeedFloor (eighthSeedCap - 1)

/-- Check that every value passing the gcd test is covered or excluded by a certificate. -/
def wRowCheck (omits : ℕ → Bool) (tree : CoreTree) (aMax jCount d : ℕ) : Bool :=
  (wRawRow aMax jCount d).all fun x => tree.contains x || omits x

def wCoreCheck (omits : ℕ → Bool) (b c d : ℕ) : Bool :=
  wRowCheck omits (WTree b c) 103 30 d

def wPriorCheck (omits : ℕ → Bool) (b c d : ℕ) : Bool :=
  wRowCheck omits (WTree b c) 38 11 d &&
    (eighthSeedMixedFactorList b c).all (fun f => wRowCheck omits (WTree b c) 9 3 (d * f))

private theorem w_mem_raw_row {x a j d aMax jCount : ℕ} (hxPrime : x.Prime)
    (hxLo : eighthSeedFloor < x) (hxHi : x < eighthSeedCap)
    (ha : 1 ≤ a) (hA : a ≤ aMax) (hJ : j < jCount) (hEq : x + 1 = 2 ^ a * 11 ^ j * d) :
    x ∈ wRawRow aMax jCount d := by
  have hForm : 2 ^ (a - 1 + 1) * 11 ^ j * d - 1 = x := by
    rw [Nat.sub_add_cancel ha, ← hEq, Nat.add_sub_cancel]
  have hAt : gcdWindowCandidate eighthSeedCap d (a - 1 + 1) j = some x := by
    unfold gcdWindowCandidate
    dsimp only
    rw [hForm]
    exact if_pos ⟨hxLo, hxHi, prime_coprime_small_prime_product hxPrime hxLo⟩
  unfold wRawRow
  exact mem_raw_gcd_source_window (List.mem_range.mpr (by omega))
    (List.mem_range.mpr hJ) hAt hForm hxLo (by omega)

theorem w_mem_of_row_check {omits : ℕ → Bool} {tree : CoreTree} {x a j d aMax jCount : ℕ}
    (hOmits : ∀ p, p.Prime → omits p = false) (hxPrime : x.Prime) (hxLo : eighthSeedFloor < x) (hxHi : x < eighthSeedCap)
    (ha : 1 ≤ a) (hA : a ≤ aMax) (hJ : j < jCount) (hEq : x + 1 = 2 ^ a * 11 ^ j * d)
    (hChecked : wRowCheck omits tree aMax jCount d = true) : x ∈ tree.toList := by
  have hAt := List.all_eq_true.mp hChecked x (w_mem_raw_row hxPrime hxLo hxHi ha hA hJ hEq)
  simp only [hOmits x hxPrime, Bool.or_false] at hAt
  exact CoreTree.mem_of_contains hAt

theorem w_all_of_slice {xs : List ℕ} {test : ℕ → Bool} {i k : ℕ}
    (hChunk : ((xs.drop i).take k).all test = true)
    (hRest : (xs.drop (i + k)).all test = true) :
    (xs.drop i).all test = true := by
  calc
    _ = (((xs.drop i).take k) ++ (xs.drop i).drop k).all test := by rw [List.take_append_drop]
    _ = true := by simp only [List.all_append, hChunk, List.drop_drop, hRest, Bool.and_self]

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
