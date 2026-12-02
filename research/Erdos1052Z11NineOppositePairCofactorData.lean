import Erdos1052Z11NineFourTwoThreeBinaryChildrenData
import Erdos1052Z11NineOneNonseedEarlyBlockData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOppositePairCofactorData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NineFourTwoThreeBinaryChildrenData
  (core45_nine_four_two_three_binary_children_data)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 21000000

/-- The opposite Sophie pairs and the eleven pair use the same cofactor
assignment. Their factors and terminal children account for all nine
large exteriors. -/
theorem core45_nine_opposite_pair_cofactor_data {n b x y z r s t a q v : ℕ}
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
    let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → x ∈ B → a ∈ B → E = {y,z} → y ≠ z →
    N = {r,s,t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
    ∀ sign : Bool, (Q sign).primeFactors = {x,q} → (Q (!sign)).primeFactors = {a,v} →
      q ≠ x → v ≠ a →
      ∃ cf : ℕ → ℕ,
        (∀ p ∈ G, 0 < cf p) ∧
        (cf x * cf q * cf s) * (cf a * cf v * cf t) * (cf y * cf z * cf r) ≤ 10 ^ 508 ∧
        0 < r ∧
        x + 1 = 2 * 11 ^ j x * cf x * s ∧ q + 1 = 2 * 11 ^ j q * cf q ∧
        s + 1 = 2 ^ w s * 11 ^ j s * cf s ∧
        a + 1 = 2 * 11 ^ j a * cf a * t ∧ v + 1 = 2 * 11 ^ j v * cf v ∧
        t + 1 = 2 ^ w t * 11 ^ j t * cf t ∧
        y + 1 = 2 * 11 ^ j y * cf y * r ∧ z + 1 = 2 * 11 ^ j z * cf z ∧
        r + 1 = 2 ^ w r * 11 ^ j r * cf r ∧ 122 * (y * z) = 1 + 11 ^ e ∧
        j y ≤ e ∧ j z ≤ e ∧ e ≤ 379078 ∧ w r + 385 ≤ m ∧
        (({x,q,s} : Finset ℕ) ∪ {a,v,t}) ∪ {y,z,r} ⊆ G := by
  intro P T G m e B E N C Q w j hCount hNine hxB haB hESet hyz hNSet hrs hrt hst
    hEdges sign hxPair haPair hqx hva
  let F (sign : Bool) := (Q sign).primeFactors
  change F sign = {x,q} at hxPair
  change F (!sign) = {a,v} at haPair
  let u := m / 2
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  obtain ⟨hDisj, hUnion, _, _⟩ := core45_nine_early_sophie_block_products
    h hS hm4 he4 hb hCore hCount hNine (show 2503 ≤ u by omega)
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
  have hFB (p : Bool) : F p ⊆ B := by
    cases p
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  have hDisjSign : Disjoint (F sign) (F (!sign)) := by
    cases sign
    · exact hDisj.symm
    · exact hDisj
  have hUnionSign : B = F sign ∪ F (!sign) := by
    cases sign
    · exact hUnion.symm.trans (Finset.union_comm _ _)
    · exact hUnion.symm
  have hxF : x ∈ F sign := hxPair.symm ▸ Finset.mem_insert_self _ _
  have haF : a ∈ F (!sign) := haPair.symm ▸ Finset.mem_insert_self _ _
  have hqF : q ∈ F sign := hxPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hvF : v ∈ F (!sign) := haPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hqB : q ∈ B := hFB sign hqF
  have hvB : v ∈ B := hFB (!sign) hvF
  have hCross {p p' : ℕ} (hp : p ∈ F sign) (hp' : p' ∈ F (!sign)) : p ≠ p' :=
    fun heq => Finset.disjoint_left.mp hDisjSign hp (heq.symm ▸ hp')
  have hxa : x ≠ a := hCross hxF haF
  have hqa : q ≠ a := hCross hqF haF
  have hvx : v ≠ x := (hCross hxF hvF).symm
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hxG := hBG hxB
  have haG := hBG haB
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hzE : z ∈ E := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have htN : t ∈ N := hNSet.symm ▸
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hParts : G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition
      (fun p hp => Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hp))))
      (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
      hm4 he4 hCoprime
  obtain ⟨hPartition, hBE, hBN, hEN⟩ := hParts
  have hNeBE {p p' : ℕ} (hp : p ∈ B) (hp' : p' ∈ E) : p ≠ p' :=
    fun heq => Finset.disjoint_left.mp hBE hp (heq.symm ▸ hp')
  have hNeBN {p p' : ℕ} (hp : p ∈ B) (hp' : p' ∈ N) : p ≠ p' :=
    fun heq => Finset.disjoint_left.mp hBN hp (heq.symm ▸ hp')
  have hNeEN {p p' : ℕ} (hp : p ∈ E) (hp' : p' ∈ N) : p ≠ p' :=
    fun heq => Finset.disjoint_left.mp hEN hp (heq.symm ▸ hp')
  obtain ⟨cf, hPositive, hJoint, hShape, hwBinary, _, _, hrPos, hySucc, hzSucc, hrSucc,
    hRaw, hje, hke, heHi, _, hwBudget⟩ :=
    core45_nine_four_two_three_binary_children_data h hS hm4 he4 hb hCore hCount hNine
      hxB haB hESet hyz hNSet hrs hrt hst hEdges
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  change ∀ p ∈ B, w p = 1 at hwBinary
  have hxC : C x = {s} := by
    rw [hEdges x hxG, if_pos rfl, if_neg (hNeBE hxB hyE), if_neg hxa,
      Finset.union_empty, Finset.union_empty]
  have haC : C a = {t} := by
    rw [hEdges a haG, if_neg hxa.symm, if_neg (hNeBE haB hyE), if_pos rfl,
      Finset.empty_union, Finset.empty_union]
  have hxSucc : x + 1 = 2 * 11 ^ j x * cf x * s := by
    simpa only [hwBinary x hxB, pow_one, hxC, Finset.prod_singleton] using hShape x hxG
  have haSucc : a + 1 = 2 * 11 ^ j a * cf a * t := by
    simpa only [hwBinary a haB, pow_one, haC, Finset.prod_singleton] using hShape a haG
  have hIdle {p : ℕ} (hp : p ∈ B) (hpx : p ≠ x) (hpa : p ≠ a) :
      p + 1 = 2 * 11 ^ j p * cf p := by
    simpa only [hwBinary p hp, pow_one, hEdges p (hBG hp), if_neg hpx,
      if_neg (hNeBE hp hyE), if_neg hpa, Finset.empty_union, Finset.prod_empty, mul_one]
      using hShape p (hBG hp)
  have hTerminal {p : ℕ} (hp : p ∈ N) : p + 1 = 2 ^ w p * 11 ^ j p * cf p := by
    simpa only [hEdges p (hNG hp), if_neg (hNeBN hxB hp).symm, if_neg (hNeEN hyE hp).symm,
      if_neg (hNeBN haB hp).symm, Finset.empty_union, Finset.prod_empty, mul_one]
      using hShape p (hNG hp)
  have hBCf : (∏ p ∈ B, cf p) = (cf x * cf q) * (cf a * cf v) := by
    rw [hUnionSign, Finset.prod_union hDisjSign, hxPair, haPair,
      Finset.prod_pair hqx.symm, Finset.prod_pair hva.symm]
  have hECf : (∏ p ∈ E, cf p) = cf y * cf z := by
    rw [hESet, Finset.prod_pair hyz]
  have hrNot : r ∉ ({s,t} : Finset ℕ) := by simp [hrs, hrt]
  have hNCf : (∏ p ∈ N, cf p) = cf r * (cf s * cf t) := by
    rw [hNSet, Finset.prod_insert hrNot, Finset.prod_pair hst]
  have hCap : (cf x * cf q * cf s) * (cf a * cf v * cf t) * (cf y * cf z * cf r) ≤ 10 ^ 508 := calc
    _ = ∏ p ∈ G, cf p := by
      rw [hPartition, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
        Finset.prod_union hBE, hBCf, hECf, hNCf]
      ac_rfl
    _ ≤ _ := hJoint
  have hTriple {p₁ p₂ p₃ : ℕ} (h₁ : p₁ ∈ G) (h₂ : p₂ ∈ G) (h₃ : p₃ ∈ G) :
      ({p₁,p₂,p₃} : Finset ℕ) ⊆ G :=
    Finset.insert_subset h₁ (Finset.insert_subset h₂ (Finset.singleton_subset_iff.mpr h₃))
  have hAll : (({x,q,s} : Finset ℕ) ∪ {a,v,t}) ∪ {y,z,r} ⊆ G :=
    Finset.union_subset
      (Finset.union_subset (hTriple hxG (hBG hqB) (hNG hsN)) (hTriple haG (hBG hvB) (hNG htN)))
      (hTriple (hEG hyE) (hEG hzE) (hNG hrN))
  exact ⟨cf, hPositive, hCap, hrPos, hxSucc, hIdle hqB hqx hqa, hTerminal hsN,
    haSucc, hIdle hvB hvx hva, hTerminal htN, hySucc, hzSucc, hrSucc, hRaw,
    hje, hke, heHi, hwBudget, hAll⟩

#print axioms core45_nine_opposite_pair_cofactor_data

end OMA.Erdos1052Z11NineOppositePairCofactorData
