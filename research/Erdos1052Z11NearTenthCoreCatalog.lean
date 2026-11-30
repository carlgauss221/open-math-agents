import Erdos1052Z11NearTenthCoreCatalogShared
import Erdos1052Z11NearTenthCoreCatalogData
import Erdos1052Z11NearExactTenSeedCoreIndex
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenthCoreCatalog

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow)
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private squarePower from Erdos1052PrimeIndexCertificates
open private fermat_check_of_prime from Erdos1052Z11NearExactTenSixthSourceCandidates

private def tenthCoreOmissions : List ℕ :=
  [147573952589676412927, 2361183241434822606847, 9444732965739290427391,
   604462909807314587353087, 2535301200456458802993406410751,
   10141204801825835211973625643007, 649037107316853453566312041152511,
   10384593717069655257060992658440191]

set_option maxRecDepth 12000 in
private theorem tenth_core_omission_not_prime {z : ℕ} (hz : z ∈ tenthCoreOmissions) :
    ¬ z.Prime := by
  have hChecks : ∀ x ∈ tenthCoreOmissions, 3 < x ∧ x - 1 < 2 ^ 124 ∧
      squarePower x 3 124 (x - 1) % x ≠ 1 % x := by decide +kernel
  obtain ⟨hBaseLt, hBits, hFail⟩ := hChecks z hz
  intro hzPrime
  exact hFail (fermat_check_of_prime hzPrime (by decide) hBaseLt hBits)

private def tenthCoreRowMask (b c : ℕ) : ℕ :=
  if b = 57541523965341613 then
    if c = 25364273089539473407 then 52572199745695712557930959559843939052371219834970146500925891424736696778993970670258201851022637810567442049551998970667542477
    else 77726162441548720283034721572169573271644342947936012892002374256262252557995599649098906396038498900091444801489092796491643897
  else
    if c = 25364273089539473407 then 138795126878628225824990705941849344975506277396786210245794448072767688314676609107392888890846607432963490010698554871431153615
    else 142382812857461187752415939622012967188902517210402130392112455090714276736122833758146133687537110963693683874270128881320991739

/-- The mask selects positions in the checked shared rows. -/
private def selectCoreRows {α : Type} : List α → ℕ → List α
  | [], _ => []
  | row :: rest, mask =>
    let tail := selectCoreRows rest (mask / 2)
    if mask % 2 = 1 then row :: tail else tail

private theorem select_core_rows_subset {α : Type} (rows : List α) (mask : ℕ) :
    selectCoreRows rows mask ⊆ rows := by
  induction rows generalizing mask with
  | nil => simp [selectCoreRows]
  | cons row rest ih =>
    intro x hx
    simp only [selectCoreRows] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem row (ih _ hx)
    · exact List.mem_cons_of_mem row (ih _ hx)

private def nearTenthCoreProfileRows (b c : ℕ) : List (ℕ × List ℕ) :=
  selectCoreRows nearTenthCoreSharedRows (tenthCoreRowMask b c)

private def nearTenthCoreProfileCheck (b c : ℕ) : Bool :=
  let tree := nearTenthCoreTree b c
  (nearTenthCoreProfileRows b c).all fun row =>
    row.2.all fun z => tree.contains z || tenthCoreOmissions.contains z

private def tenthCoreAvailableList (b c : ℕ) : List ℕ :=
  if b = 57541523965341613 then
    if c = 25364273089539473407 then
      [907039141, 2147477503, 2618044087, 3429742051, 27437936767, 165030587263, 1965081755647, 2078764168447, 237406436816383, 599713149831883, 28770761984442367, 57541523965341613, 870315433021320703, 2179742219647188991, 25364273089539473407]
    else
      [907039141, 2147477503, 2147483647, 2618044087, 27437936767, 165030587263, 1965081755647, 2078764168447, 237406436816383, 599713149831883, 28770761984442367, 57541523965341613, 870315433021320703, 2179742219647188991, 40509232342592651263]
  else
    if c = 25364273089539473407 then
      [907039141, 2147477503, 2618044087, 3429742051, 16240345087, 27437936767, 165030587263, 2078764168447, 237406436816383, 599713149831883, 28770761984442367, 57541523968855453, 870315433021320703, 2179742219647188991, 25364273089539473407]
    else
      [907039141, 2147477503, 2147483647, 2618044087, 16240345087, 27437936767, 165030587263, 2078764168447, 237406436816383, 599713149831883, 28770761984442367, 57541523968855453, 870315433021320703, 2179742219647188991, 40509232342592651263]

private theorem tenth_core_available_list_data {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (tenthCoreAvailableList b c).Nodup ∧ (tenthCoreAvailableList b c).toFinset = availableFactors b c := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private def tenthCoreRawKeys (b c : ℕ) : List ℕ :=
  (List.range 4).flatMap fun k =>
    (((tenthCoreAvailableList b c).sublistsLen k).map List.prod).filter fun d =>
      decide (2 * d ≤ nearTenthCoreCap)

private theorem tenth_core_raw_key_mem {b c : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c)
    (hCard : F.card ≤ 3) (hBound : 2 * (∏ d ∈ F, d) ≤ nearTenthCoreCap) :
    (∏ d ∈ F, d) ∈ tenthCoreRawKeys b c := by
  let S := tenthCoreAvailableList b c
  let xs := S.filter fun d => decide (d ∈ F)
  obtain ⟨hSNodup, hSSet⟩ := tenth_core_available_list_data hb hc
  have hSub : List.Sublist xs S := List.filter_sublist
  have hNodup : xs.Nodup := List.Nodup.sublist hSub hSNodup
  have hSet : xs.toFinset = F := by
    ext q
    simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hq
      refine ⟨List.mem_toFinset.mp ?_, hq⟩
      rw [hSSet]
      exact hF hq
  have hLen : F.card = xs.length := by
    rw [← hSet, List.toFinset_card_of_nodup hNodup]
  have hProd : xs.prod = ∏ d ∈ F, d := by
    rw [← hSet, List.prod_toFinset (fun d : ℕ => d) hNodup, List.map_id']
  apply List.mem_flatMap.mpr
  refine ⟨xs.length, List.mem_range.mpr (by omega), List.mem_filter.mpr ⟨?_, decide_eq_true hBound⟩⟩
  exact List.mem_map.mpr ⟨xs, List.mem_sublistsLen_self hSub, hProd⟩

private def sortCoreKeys (xs : List ℕ) : List ℕ :=
  xs.insertionSort (· ≤ ·)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem near_tenth_core_profile_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    sortCoreKeys (tenthCoreRawKeys b c) = sortCoreKeys ((nearTenthCoreProfileRows b c).map Prod.fst) ∧
    nearTenthCoreProfileCheck b c = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private theorem near_tenth_core_row_mem {b c d z : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ tenthCoreRawKeys b c) (hzPrime : z.Prime)
    (hzRow : z ∈ nearTenthCoreSievedRow d) : z ∈ (nearTenthCoreTree b c).toList := by
  obtain ⟨hSet, hCheck⟩ := near_tenth_core_profile_checked hb hc
  have hSort : d ∈ sortCoreKeys (tenthCoreRawKeys b c) := (List.mem_insertionSort (fun a b : ℕ => a ≤ b)).mpr hd
  rw [hSet] at hSort
  obtain ⟨row, hSelected, hRowKey⟩ := List.mem_map.mp ((List.mem_insertionSort (fun a b : ℕ => a ≤ b)).mp hSort)
  have hRow := select_core_rows_subset nearTenthCoreSharedRows (tenthCoreRowMask b c) hSelected
  have hValues := List.all_eq_true.mp hCheck row hSelected
  have hRowEq : nearTenthCoreSievedRow row.1 = row.2 :=
    beq_iff_eq.mp (List.all_eq_true.mp near_tenth_core_shared_rows_checked row hRow)
  have hzIn : z ∈ row.2 := by rwa [← hRowEq, hRowKey]
  have hzCheck := List.all_eq_true.mp hValues z hzIn
  simp only [Bool.or_eq_true] at hzCheck
  rcases hzCheck with hzTree | hzOmitted
  · exact CoreTree.mem_of_contains hzTree
  · exact (tenth_core_omission_not_prime (List.contains_iff_mem.mp hzOmitted) hzPrime).elim

set_option maxRecDepth 16000 in
theorem near_tenth_core_tree_valid {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (nearTenthCoreTree b c).valid 0 nearTenthCoreCap = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

/-- The tree covers every admissible ninth prime whose successor uses core factors only. -/
theorem near_tenth_core_tree_mem {b c z a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hzPrime : z.Prime) (hzLo : nearTenthCoreFloor < z) (hzHi : z < nearTenthCoreCap)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (haPos : 1 ≤ a) (haHi : a ≤ 124) (hj : j ≤ 36)
    (hShape : z + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    z ∈ (nearTenthCoreTree b c).toList := by
  let d := ∏ q ∈ F, q
  have hTwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) haPos
  have hBound : 2 * d ≤ nearTenthCoreCap := calc
    _ ≤ 2 ^ a * 11 ^ j * d := Nat.mul_le_mul_right d
      (hTwo.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    _ = z + 1 := hShape.symm
    _ ≤ _ := Nat.succ_le_of_lt hzHi
  have hd : d ∈ tenthCoreRawKeys b c := tenth_core_raw_key_mem hb hc hF hCard hBound
  exact near_tenth_core_row_mem hb hc hd hzPrime
    (near_tenth_core_sieved_row_mem hzPrime hzLo hzHi haPos haHi hj hShape)

/-- The same coverage restricted to the active interval of a prefix. -/
theorem near_tenth_core_window_mem {b c z a j lo hi : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hzPrime : z.Prime) (hzLo : nearTenthCoreFloor < z) (hzHi : z < nearTenthCoreCap)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (haPos : 1 ≤ a) (haHi : a ≤ 124) (hj : j ≤ 36)
    (hShape : z + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d)
    (hLo : lo < z) (hHi : z ≤ hi) : z ∈ coreTreeWindow (nearTenthCoreTree b c) lo hi :=
  mem_core_tree_window (near_tenth_core_tree_valid hb hc)
    (near_tenth_core_tree_mem hb hc hzPrime hzLo hzHi hF hCard haPos haHi hj hShape) hLo hHi

end OMA.Erdos1052Z11NearTenthCoreCatalog
