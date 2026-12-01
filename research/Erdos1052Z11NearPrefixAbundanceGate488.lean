import Erdos1052Z11FarPrefixAbundanceGate361
import Erdos1052Z11NearExactTenPrefixCuts

namespace OMA.Erdos1052Z11NearPrefixAbundanceGate488

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361 core45_prefix_gate361)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

/-- Apply the small-tail abundance test after adjoining a close prime to the core. -/
theorem core45_near_prefix_gate488 {n b c x : ℕ} {xs : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → (c :: xs).Nodup → (c :: xs).toFinset ⊆ S →
      x ∈ S \ (c :: xs).toFinset → (∀ y ∈ S \ (c :: xs).toFinset, x ≤ y) →
      farPrefixGate361 (nearPrefixProducts b c xs) (13 - xs.length) x := by
  intro P T S G hCount hG hNodup hSub hx hMin
  have hRest : 14 - (c :: xs).length = 13 - xs.length := by simp only [List.length_cons]; omega
  have hGate := core45_prefix_gate361 h hS hm4 he4 hb hCore hCount hG hNodup hSub hx hMin
  rw [hRest] at hGate
  exact hGate


/-- Every next entry of an ordered small prefix passes the corresponding abundance test. -/
theorem core45_near_prefix_gates488 {n b c : ℕ} {xs : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let ys := c :: xs
    T.card ≤ 20 → G.card = 6 → ys.Pairwise (· < ·) → ys.toFinset ⊆ S →
      (∀ j (hj : j < ys.length), ∀ d ∈ T \ (ys.take j).toFinset, ys[j] ≤ d) →
      ∀ i (hi : i < xs.length), farPrefixGate361 (nearPrefixProducts b c (xs.take i)) (13 - i) xs[i] := by
  intro P T S G ys hCount hG hOrder hSub hMinima i hi
  have hj : i + 1 < ys.length := Nat.succ_lt_succ hi
  have hTakeLen : (ys.take (i + 1)).length = i + 1 := by
    simp [List.length_take, Nat.min_eq_left hj.le]
  have hTake : ys.take (i + 1) = c :: xs.take i := rfl
  have hAt : ys[i + 1] = xs[i] := rfl
  have hTakeSub : (ys.take (i + 1)).toFinset ⊆ S := by
    intro d hd
    exact hSub (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hd)))
  have hFresh : ys[i + 1] ∉ (ys.take (i + 1)).toFinset := by
    intro hd
    obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hd)
    have hk' : k < i + 1 := hTakeLen ▸ hk
    have hkList : k < ys.length := hk'.trans hj
    have hEq' : ys[k] = ys[i + 1] := by simpa only [List.getElem_take] using hEq
    exact (List.pairwise_iff_getElem.mp hOrder k (i + 1) hkList hj hk').ne hEq'
  have hx : xs[i] ∈ S \ (c :: xs.take i).toFinset := by
    rw [← hTake, ← hAt]
    exact Finset.mem_sdiff.mpr ⟨hSub (List.mem_toFinset.mpr (List.getElem_mem hj)), hFresh⟩
  have hMin : ∀ d ∈ S \ (c :: xs.take i).toFinset, xs[i] ≤ d := by
    rw [← hTake, ← hAt]
    intro d hd
    obtain ⟨hdS, hdBefore⟩ := Finset.mem_sdiff.mp hd
    exact hMinima (i + 1) hj d (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hdS).1, hdBefore⟩)
  have hNodup : (c :: xs.take i).Nodup := hTake ▸ (hOrder.imp ne_of_lt).take
  have hGate := core45_near_prefix_gate488 h hS hm4 he4 hb hCore hCount hG hNodup
    (hTake ▸ hTakeSub) hx hMin
  simpa only [List.length_take, Nat.min_eq_left hi.le] using hGate

#print axioms core45_near_prefix_gate488
#print axioms core45_near_prefix_gates488

end OMA.Erdos1052Z11NearPrefixAbundanceGate488
