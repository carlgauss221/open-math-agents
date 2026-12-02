import Erdos1052Z11NineSharedBinarySourceClose
import Erdos1052Z11NineCleanSophieBlock
import Erdos1052Z11NineOneNonseedEarlyBlockData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOppositeBinaryBlocks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NineSharedBinarySourceClose
  (core45_nine_same_sophie_pair_binary_sources_impossible)
open OMA.Erdos1052Z11NineCleanSophieBlock (core45_nine_clean_sophie_block_card)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 21000000

/-- The two distinct binary parents must come from opposite Sophie blocks
in the range left by the binary child cut. -/
theorem core45_nine_two_binary_sources_opposite_blocks {n b x y z r s t a : ℕ}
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
    T.card ≤ 20 → G.card = 9 → x ∈ B → a ∈ B → E = {y, z} → y ≠ z →
    N = {r, s, t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) → B.card = 4 → m < 16986 → a ≠ x →
      ∃ sign : Bool, x ∈ (Q sign).primeFactors ∧ a ∈ (Q (!sign)).primeFactors := by
  intro P T G m e B E N C Q hCount hNine hxB haB hESet hyz hNSet hrs hrt hst hEdges
    hFourB hmHi hax
  let u := m / 2
  let F (sign : Bool) := (Q sign).primeFactors
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huEnough : 2503 ≤ u := by omega
  obtain ⟨hDisj, hUnion, _, _⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine huEnough
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hPrime {p : ℕ} (hp : p ∈ G) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hp)))
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hBE : Disjoint B E := (large_seed_support_partition
    (fun _ hp => hPrime hp)
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 hCoprime).2.1
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  obtain ⟨_, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hQNZ (sign : Bool) : Q sign ≠ 0 := by
    cases sign
    · exact (Nat.zero_lt_of_lt hMinus).ne'
    · exact (Nat.zero_lt_of_lt hPlus).ne'
  have hWindow : m < 8314 ∨ 8314 ≤ m ∧ m < 16986 := by omega
  have hNoSame (sign : Bool) (hxF : x ∈ F sign) (haF : a ∈ F sign) : False := by
    rcases hWindow with hmSmall | ⟨hmLarge, _⟩
    · exact core45_nine_same_sophie_pair_binary_sources_impossible h hS hm4 he4 hb hCore
        sign hCount hNine hFourB hmSmall hxF haF hESet hyz hNSet hrs hrt hst hEdges
    · have hDisjSign : Disjoint (F sign) (F (!sign)) := by
        cases sign
        · exact hDisj.symm
        · exact hDisj
      have hClean (p : ℕ) (hpB : p ∈ B) (hpQ : p ∣ Q (!sign)) (q : ℕ) (hqG : q ∈ G) :
          ¬ q ∣ p + 1 := by
        have hpG := hBG hpB
        have hpF : p ∈ F (!sign) := Nat.mem_primeFactors.mpr ⟨hPrime hpG, hpQ, hQNZ (!sign)⟩
        have hpx : p ≠ x := fun hEq => Finset.disjoint_left.mp hDisjSign hxF (hEq ▸ hpF)
        have hpa : p ≠ a := fun hEq => Finset.disjoint_left.mp hDisjSign haF (hEq ▸ hpF)
        have hpy : p ≠ y := fun hEq => Finset.disjoint_left.mp hBE hpB (hEq.symm ▸ hyE)
        have hEmpty : C p = ∅ := by
          rw [hEdges p hpG, if_neg hpx, if_neg hpy, if_neg hpa, Finset.empty_union,
            Finset.empty_union]
        intro hDvd
        have hMem : q ∈ C p := Finset.mem_filter.mpr ⟨hqG, hDvd⟩
        rw [hEmpty] at hMem
        exact Finset.notMem_empty q hMem
      have hOther : 3 ≤ (F (!sign)).card := core45_nine_clean_sophie_block_card
        h hS hm4 he4 hb hCore (!sign) hCount hNine hmLarge hClean
      have hPair : ({x, a} : Finset ℕ) ⊆ F sign :=
        Finset.insert_subset hxF (Finset.singleton_subset_iff.mpr haF)
      have hFirst : 2 ≤ (F sign).card := by
        simpa only [Finset.card_pair hax.symm] using Finset.card_le_card hPair
      have hTotal : (F true).card + (F false).card = 4 := by
        rw [← Finset.card_union_of_disjoint hDisj, hUnion, hFourB]
      have hSum : (F sign).card + (F (!sign)).card = 4 := by
        cases sign
        · exact (Nat.add_comm _ _).trans hTotal
        · exact hTotal
      omega
  rcases Finset.mem_union.mp (hUnion.symm ▸ hxB) with hxT | hxF <;>
    rcases Finset.mem_union.mp (hUnion.symm ▸ haB) with haT | haF
  · exact (hNoSame true hxT haT).elim
  · exact ⟨true, hxT, haF⟩
  · exact ⟨false, hxF, haT⟩
  · exact (hNoSame false hxF haF).elim

#print axioms core45_nine_two_binary_sources_opposite_blocks

end OMA.Erdos1052Z11NineOppositeBinaryBlocks
