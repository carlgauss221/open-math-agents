import Erdos1052Z11ThreeNonseedsRequireBinaryLink
import Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
import Erdos1052Z11Core45SixLargeSeedCases
import Erdos1052Z11FiveLargeElevenSupplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeNonseedSupplierCasesAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ThreeNonseedsRequireBinaryLink
  (core45_three_large_nonseeds_have_binary_link_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

/-- After choosing the two large primes supplied by the two seed supports,
the third has a larger supplier in the binary support, at the sole eleven
seed divisor, or at one of the two chosen primes. -/
theorem core45_three_nonseed_supplier_cases_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 3 →
      ∃ r s t p y : ℕ, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ N = {r, s, t} ∧ E = {y} ∧
        p ∈ B ∧ p ≠ y ∧ r + 1 ≤ p ∧ s + 1 ≤ y ∧ r ∣ p + 1 ∧ s ∣ y + 1 ∧
        ((∃ q ∈ B, t + 1 ≤ q ∧ t ∣ q + 1) ∨
          (t + 1 ≤ r ∧ t ∣ r + 1) ∨ (t + 1 ≤ y ∧ t ∣ y + 1) ∨
          (t + 1 ≤ s ∧ t ∣ s + 1)) := by
  intro P T G m e X Y B E N hCount hG hN
  obtain ⟨p, hpB, r, hrN, hrDvd⟩ :=
    core45_three_large_nonseeds_have_binary_link_at_twenty h hS hm4 he4 hb hCore hCount hG hN
  change p ∈ B at hpB
  change r ∈ N at hrN
  have hCounts := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCounts
  have hE : E.card = 1 := by omega
  have hB : B.card = 2 := by omega
  obtain ⟨⟨y, hyE, s, hsN, hsDvd⟩, _⟩ :=
    core45_six_large_three_nonseed_requires_eleven_link
      h hS hm4 he4 hb hCore hCount hG hB hE hN
  change y ∈ E at hyE
  change s ∈ N at hsN
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hpy : p ≠ y := by
    rintro rfl
    have hd := Nat.dvd_gcd (Finset.mem_filter.mp hpB).2 (Finset.mem_filter.mp hyE).2
    change p ∣ X.gcd Y at hd
    rw [hCoprime.gcd_eq_one] at hd
    exact (hP p (hGP (Finset.mem_of_mem_filter _ hpB))).1.ne_one (Nat.dvd_one.mp hd)
  have hrs : r ≠ s := by
    intro heq
    obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
    have hrP := hGP (Finset.mem_of_mem_filter _ hrN)
    obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
    exact hpy (hUnique r hrPrime hrTwo (Finset.mem_filter.mp hrP).2
      p (hGP (Finset.mem_of_mem_filter _ hpB)) y (hGP (Finset.mem_of_mem_filter _ hyE))
      hrDvd (heq.symm ▸ hsDvd))
  obtain ⟨z, hSingle⟩ := Finset.card_eq_one.mp hE
  have hyz : y = z := Finset.mem_singleton.mp (hSingle ▸ hyE)
  have hESet : E = {y} := by simpa only [hyz] using hSingle
  have hsRest : s ∈ N.erase r := Finset.mem_erase.mpr ⟨hrs.symm, hsN⟩
  have hRestCard : ((N.erase r).erase s).card = 1 := by
    rw [Finset.card_erase_of_mem hsRest, Finset.card_erase_of_mem hrN, hN]
  obtain ⟨t, hRest⟩ := Finset.card_eq_one.mp hRestCard
  have htRest : t ∈ (N.erase r).erase s := hRest ▸ Finset.mem_singleton_self t
  obtain ⟨hts, htErase⟩ := Finset.mem_erase.mp htRest
  obtain ⟨htr, htN⟩ := Finset.mem_erase.mp htErase
  have hNSet : N = {r, s, t} := calc
    _ = insert r (N.erase r) := (Finset.insert_erase hrN).symm
    _ = insert r (insert s ((N.erase r).erase s)) :=
      congrArg (insert r) (Finset.insert_erase hsRest).symm
    _ = _ := by rw [hRest]
  have hGPrime (v : ℕ) (hv : v ∈ G) : v.Prime := (hP v (hGP hv)).1
  have hGLarge (v : ℕ) (hv : v ∈ G) : 122 < v :=
    (by decide +kernel : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hv).2
  have hAfter {u v : ℕ} (hu : u ∈ G) (hv : v ∈ G) (hDiv : u ∣ v + 1) : u + 1 ≤ v := by
    obtain ⟨huPrime, huTwo⟩ := hP u (hGP hu)
    obtain ⟨hvPrime, hvTwo⟩ := hP v (hGP hv)
    have hTwice := two_mul_le huPrime huTwo hvPrime hvTwo hDiv
    have huLo := huPrime.two_le
    omega
  have hrBefore : r + 1 ≤ p :=
    hAfter (Finset.mem_of_mem_filter _ hrN) (Finset.mem_of_mem_filter _ hpB) hrDvd
  have hsBefore : s + 1 ≤ y :=
    hAfter (Finset.mem_of_mem_filter _ hsN) (Finset.mem_of_mem_filter _ hyE) hsDvd
  have hPartition : G = (B ∪ E) ∪ N :=
    (large_seed_support_partition hGPrime hGLarge hm4 he4 hCoprime).1
  obtain ⟨q, hqG, htBefore, htDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore htN
  change q ∈ G at hqG
  refine ⟨r, s, t, p, y, hrs, htr.symm, hts.symm, hNSet, hESet, hpB, hpy,
    hrBefore, hsBefore, hrDvd, hsDvd, ?_⟩
  rcases Finset.mem_union.mp (hPartition ▸ hqG) with hqSeed | hqN
  · rcases Finset.mem_union.mp hqSeed with hqB | hqE
    · exact Or.inl ⟨q, hqB, htBefore, htDvd⟩
    · rw [hESet, Finset.mem_singleton] at hqE
      subst q
      exact Or.inr (Or.inr (Or.inl ⟨htBefore, htDvd⟩))
  · rw [hNSet] at hqN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqN
    rcases hqN with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨htBefore, htDvd⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨htBefore, htDvd⟩))
    · omega

#print axioms core45_three_nonseed_supplier_cases_at_twenty

end OMA.Erdos1052Z11ThreeNonseedSupplierCasesAtTwenty
