import Erdos1052Z11NineElevenChainArithmetic
import Erdos1052Z11NineElevenChainCofactors
import Erdos1052Z11NineElevenChainResidues
import Erdos1052Z11NineElevenChainValuationCuts
import Erdos1052Z11NineSingleEleven6500Cut
import Erdos1052Z11NineTenLargeBinaryCapsAllEleven
import Erdos1052Z11NineThreeNonseedSuccessorShapes

namespace OMA.Erdos1052Z11NineExcludeElevenChain

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineElevenChainArithmetic (two_step_eleven_chain_arithmetic)
open OMA.Erdos1052Z11NineElevenChainCofactors (core45_nine_eleven_chain_cofactors)
open OMA.Erdos1052Z11NineElevenChainResidues (eleven_chain_residue_gap)
open OMA.Erdos1052Z11NineElevenChainValuationCuts
  (eleven_chain_last_binary_weight_ge_5200 eleven_chain_eleven_exp_le_63618
    not_dvd_add_of_positive_correction_in_gap)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineThreeNonseedSuccessorShapes (core45_nine_three_nonseed_successor_shapes)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 8000

/-- The sole large eleven factor cannot supply a two-step chain ending in a leaf. -/
theorem core45_nine_exclude_eleven_chain {n b r s : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → C Y = {r} → C r = {s} → C s = ∅ → False := by
  intro P T G e Y E C hCount hNine hOne hCY hCr hCs
  let m := padicValNat 2 n
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hm : m ≤ 213670 := by
    have hCap := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount
      (show 9 ≤ G.card from hNine.ge)).1
    change m ≤ (if G.card = 9 then 213670 else 394346) at hCap
    simpa only [if_pos hNine] using hCap
  have heLo : 13094 ≤ e :=
    core45_nine_single_eleven_exp_ge_13094 h hS hm4 he4 hb hCore hCount hNine hOne
  obtain ⟨A, D, F, j, k, hr, hs, hA, hD, hF, hCap, ha, hSum, hRaw, hRForm, hSForm⟩ :=
    core45_nine_eleven_chain_cofactors h hS hm4 he4 hb hCore hCount hNine hOne hCY hCr hCs
  change w r ≤ 1712 at ha
  change w r + w s ≤ m - 384 at hSum
  change e % 4 = 2 at he4
  obtain ⟨hPower, M, hMPos, hMSize, hMDvd⟩ :=
    two_step_eleven_chain_arithmetic (a := w r) (b := w s) (e := e)
      (show 1 ≤ e by omega) ha hA hD hF hr hs hCap hRaw hRForm hSForm
  have hLast : 5200 ≤ w s := eleven_chain_last_binary_weight_ge_5200 ha heLo hPower
  have heHi : e ≤ 63618 := eleven_chain_eleven_exp_le_63618 ha hm he4 hSum hPower
  have hDiv : (2 : ℕ) ^ 5200 ∣ 11 ^ e + M := (pow_dvd_pow 2 hLast).trans hMDvd
  exact not_dvd_add_of_positive_correction_in_gap hMPos hMSize
    (eleven_chain_residue_gap heLo heHi he4) hDiv

/-- With three nonseeds the two children of the eleven factor are both direct leaves. -/
theorem core45_nine_three_nonseed_direct_eleven_pair {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 3 →
      ∃ r s t p : ℕ, N = {r, s, t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ r < Y ∧ s < Y ∧
        p ∈ B ∧ C p = {t} ∧ (∀ x ∈ B, x ≠ p → C x = ∅) ∧ C s = ∅ ∧ C t = ∅ ∧
        C Y = {r, s} ∧ C r = ∅ := by
  intro P T G m e X Y B E N C hCount hNine hOne hThree
  obtain ⟨r, s, t, p, hN, hrs, hrt, hst, hrY, hsY, hpB, hCp, hOther, hCs, hCt, hShapes⟩ :=
    core45_nine_three_nonseed_successor_shapes h hS hm4 he4 hb hCore hCount hNine hOne hThree
  refine ⟨r, s, t, p, hN, hrs, hrt, hst, hrY, hsY, hpB, hCp, hOther, hCs, hCt, ?_⟩
  rcases hShapes with hDirect | ⟨hCY, hCr⟩
  · exact hDirect
  · exact (core45_nine_exclude_eleven_chain h hS hm4 he4 hb hCore
      hCount hNine hOne hCY hCr hCs).elim

#print axioms core45_nine_exclude_eleven_chain
#print axioms core45_nine_three_nonseed_direct_eleven_pair

end OMA.Erdos1052Z11NineExcludeElevenChain
