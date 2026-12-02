import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11FiveLargeSupportDistribution

namespace OMA.Erdos1052Z11NineTerminalBinaryTopology

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

/-- An eleven-side third edge leaves the binary supplier with exactly
one child, which is terminal. Every other binary divisor has no children. -/
theorem core45_nine_single_binary_child_of_eleven_third {n b x y z r s t a : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    x ∈ B → E = {y, z} → N = {r, s, t} → r ≠ s → (a ∈ E ∨ a = r) →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
    C x = {s} ∧ C s = ∅ ∧ ∀ p ∈ B, p ≠ x → C p = ∅ := by
  intro P T G m e B E N C hxB hESet hNSet hrs hKind hEdges
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hp))))
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hsG : s ∈ G := Finset.mem_of_mem_filter _ hsN
  have hNeBE {p q : ℕ} (hp : p ∈ B) (hq : q ∈ E) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBE hp (heq.symm ▸ hq)
  have hNeBN {p q : ℕ} (hp : p ∈ B) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBN hp (heq.symm ▸ hq)
  have hNeEN {p q : ℕ} (hp : p ∈ E) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hEN hp (heq.symm ▸ hq)
  have hBNotThird {p : ℕ} (hp : p ∈ B) : p ≠ a :=
    hKind.elim (hNeBE hp) (fun ha => ha.symm ▸ hNeBN hp hrN)
  have hsNotThird : s ≠ a :=
    hKind.elim (fun ha => (hNeEN ha hsN).symm) (fun ha => ha.symm ▸ hrs.symm)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [if_pos rfl, if_true, if_neg (hNeBE hxB hyE), if_neg (hBNotThird hxB),
      Finset.union_empty] using hEdges x (hBG hxB)
  · simpa only [if_neg (hNeBN hxB hsN).symm, if_neg (hNeEN hyE hsN).symm,
      if_neg hsNotThird, Finset.empty_union] using hEdges s hsG
  · intro p hp hpx
    simpa only [if_neg hpx, if_neg (hNeBE hp hyE), if_neg (hBNotThird hp),
      Finset.empty_union] using hEdges p (hBG hp)

#print axioms core45_nine_single_binary_child_of_eleven_third

end OMA.Erdos1052Z11NineTerminalBinaryTopology
