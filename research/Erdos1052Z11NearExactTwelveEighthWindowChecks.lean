import Erdos1052Z11NearExactTwelveEighthWindowCheckValues
import Erdos1052Z11NearExactTwelveSeventhSourceCache

namespace OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTwelveEighthTraversal (EighthWindowBlock EighthWindowTail)
open OMA.Erdos1052Z11NearExactTwelveSeventhCoreWindows
  (seventhCoreWindowOK seventh_core_window_excludes)
open OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache
  (seventhSourceCacheAt seventh_source_cache_correct)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases
  (nearExactTwelveSeventhCandidates seventhUsedFactors)

private theorem source_cache_window_excludes {b c lo hi d index v : ℕ}
    (hCheck : sourceCacheWindowOK b c lo hi d index = true)
    (hv : v ∈ OMA.Erdos1052Z11NearExactTwelveSeventhSourceCandidates.nearExactTwelveSeventhSourceCandidates b c d)
    (hLo : lo < v) : hi < v := by
  unfold sourceCacheWindowOK at hCheck
  cases hAt : seventhSourceCacheAt b c index with
  | none => simp [hAt] at hCheck
  | some row =>
    rcases row with ⟨key,values⟩
    rw [hAt] at hCheck
    simp only [Bool.and_eq_true] at hCheck
    obtain ⟨hKey,hValues⟩ := hCheck
    have hEq : key = d := of_decide_eq_true hKey
    subst key
    have hList := seventh_source_cache_correct hAt
    have hvList : v ∈ values := List.mem_toFinset.mp (hList.symm ▸ hv)
    have hOut : v ≤ lo ∨ hi < v := of_decide_eq_true (List.all_eq_true.mp hValues v hvList)
    exact hOut.resolve_left (not_le_of_gt hLo)

theorem eighth_window_check_excludes {b c v : ℕ} {block : EighthWindowBlock} {tail : EighthWindowTail}
    {prefixIndices : List ℕ} {cert : EighthTailCheck}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCheck : eighthWindowCheck b c block tail prefixIndices cert = true)
    (hv : v ∈ nearExactTwelveSeventhCandidates b c block.p block.q block.r tail.s tail.t tail.u)
    (hLo : tail.lo < v) : tail.hi < v := by
  obtain ⟨hCoreCheck,hUsedChecked,hSourceChecked⟩ := by
    simpa only [eighthWindowCheck, Bool.and_eq_true, and_assoc] using hCheck
  obtain ⟨hCatalog,_,_,_,_,hNoClose,hNotUsed⟩ := Finset.mem_filter.mp hv
  rcases Finset.mem_union.mp hCatalog with hCore | hSource
  · exact seventh_core_window_excludes hb hc hCore hNoClose hCoreCheck hLo
      (fun d hd => hNotUsed d (of_decide_eq_true (List.all_eq_true.mp hUsedChecked d hd)))
  · obtain ⟨d,hd,hSource⟩ := Finset.mem_biUnion.mp hSource
    obtain ⟨index,_,hCached⟩ := exists_paired_of_check hSourceChecked (List.mem_toFinset.mp hd)
    exact source_cache_window_excludes hCached hSource hLo

theorem eighth_window_block_excludes {b c v : ℕ} {block : EighthWindowBlock} {tail : EighthWindowTail}
    {cert : EighthBlockCheck}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCheck : eighthWindowBlockCheck b c block cert = true) (hTail : tail ∈ block.tails)
    (hv : v ∈ nearExactTwelveSeventhCandidates b c block.p block.q block.r tail.s tail.t tail.u)
    (hLo : tail.lo < v) : tail.hi < v := by
  obtain ⟨child,_,hChild⟩ := exists_paired_of_check hCheck hTail
  exact eighth_window_check_excludes hb hc hChild hv hLo

/-- Every recorded interval excludes the eligible seventh candidates. -/
def EighthWindowsVerified (b c : ℕ) (blocks : List EighthWindowBlock) : Prop :=
  ∀ block ∈ blocks, ∀ tail ∈ block.tails, ∀ v ∈
    nearExactTwelveSeventhCandidates b c block.p block.q block.r tail.s tail.t tail.u,
    tail.lo < v → tail.hi < v

theorem eighth_windows_verified_empty (b c : ℕ) : EighthWindowsVerified b c [] := by
  simp [EighthWindowsVerified]

theorem eighth_windows_verified_prepend {b c start count : ℕ}
    {blocks : List EighthWindowBlock} {certs : List EighthBlockCheck}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hGroup : checkPaired (eighthWindowBlockCheck b c)
      ((blocks.drop start).take count) certs = true)
    (hRest : EighthWindowsVerified b c (blocks.drop (start + count))) :
    EighthWindowsVerified b c (blocks.drop start) := by
  intro block hBlock tail hTail v hV hLo
  have hSplit : block ∈ (blocks.drop start).take count ++ (blocks.drop start).drop count := by
    simpa only [List.take_append_drop] using hBlock
  rcases List.mem_append.mp hSplit with hChecked | hAfter
  · obtain ⟨cert,_,hCert⟩ := exists_paired_of_check hGroup hChecked
    exact eighth_window_block_excludes hb hc hCert hTail hV hLo
  · exact hRest block (by simpa only [List.drop_drop, Nat.add_comm] using hAfter)
      tail hTail v hV hLo

end OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks
