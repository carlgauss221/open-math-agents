import Erdos1052Z11Core45FiveLargeAtTwentySeedCases
import Erdos1052Z11Core45FiveLargeElevenSupplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FiveLargeTwoNonseedLinks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtTwentySeedCases (core45_five_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45FiveLargeElevenSupplier
  (core45_five_large_eleven_supplier_of_binary_witness)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- With five large exteriors and two large nonseeds, one binary factor
supplies a nonseed and the eleven factor supplies the other. These are the
only successor divisibilities between large exteriors. -/
theorem core45_five_large_two_nonseed_links {n b : ℕ}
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
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 5 → N.card = 2 →
      ∃ p ∈ B, ∃ q ∈ N, ∃ r ∈ N, ∃ y ∈ E, ∃ p' ∈ B,
        p ≠ p' ∧ q ≠ r ∧ B = {p, p'} ∧ N = {q, r} ∧ E = {y} ∧
        q ∣ p + 1 ∧ w q ≤ m / 4 + 5 ∧ m - m / 4 - 2222 ≤ w r ∧
        m - 2217 ≤ w q + w r ∧ r + 1 ≤ y ∧ r ∣ y + 1 ∧
        (∀ u ∈ G, u ∣ p + 1 → u = q) ∧ (∀ u ∈ G, u ∣ y + 1 → u = r) ∧
        (∀ u ∈ G, ¬ u ∣ p' + 1) ∧
        (∀ u ∈ G, ∀ v ∈ G, u ∣ v + 1 → (u = q ∧ v = p) ∨ (u = r ∧ v = y)) := by
  intro P T G m e B E N w hCount hG hN
  obtain ⟨hE, hCases⟩ := core45_five_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  obtain ⟨hB, _, hWitness⟩ := hCases.resolve_left (by
    rintro ⟨_, hOne⟩
    change N.card = 1 at hOne
    omega)
  change B.card = 2 at hB
  obtain ⟨p, hpB, q, hqN, hqDvd, hqWeight, r, hrN, hrq, hNPair, hrWeight, hCombined,
      y, hyE, hESingle, hrAfter, hrDvd⟩ :=
    core45_five_large_eleven_supplier_of_binary_witness h hS hm4 he4 hb hCore
      hCount hG hE hN hWitness
  change p ∈ B at hpB
  change q ∈ N at hqN
  change r ∈ N at hrN
  change N = {q, r} at hNPair
  change y ∈ E at hyE
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpG : p ∈ G := Finset.mem_of_mem_filter _ hpB
  have hqG : q ∈ G := Finset.mem_of_mem_filter _ hqN
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hNoEleven (u : ℕ) (hu : u ∈ G) : u ∉ ({11} : Finset ℕ) :=
    (Finset.mem_filter.mp (hGP hu)).2
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoElevenSeed⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hIntoN {u v : ℕ} (hu : u ∈ G) (hv : v ∈ G) (hd : u ∣ v + 1) : u ∈ N := by
    obtain ⟨huPrime, huTwo⟩ := hP u (hGP hu)
    exact Finset.mem_filter.mpr ⟨hu,
      fun hBin => hNoBinary u huPrime huTwo (hNoEleven u hu) hBin v (hGP hv) hd,
      fun hEl => hNoElevenSeed u huPrime huTwo (hNoEleven u hu) hEl v (hGP hv) hd⟩
  have hSource {u v z : ℕ} (hu : u ∈ G) (hv : v ∈ G) (hz : z ∈ G)
      (hd : u ∣ v + 1) (hd' : u ∣ z + 1) : v = z := by
    obtain ⟨huPrime, huTwo⟩ := hP u (hGP hu)
    exact hUnique u huPrime huTwo (hNoEleven u hu) v (hGP hv) z (hGP hz) hd hd'
  have hAllLinks : ∀ u ∈ G, ∀ v ∈ G, u ∣ v + 1 →
      (u = q ∧ v = p) ∨ (u = r ∧ v = y) := by
    intro u hu v hv hd
    rcases Finset.mem_insert.mp (hNPair ▸ hIntoN hu hv hd) with rfl | huR
    · exact Or.inl ⟨rfl, hSource hqG hv hpG hd hqDvd⟩
    · obtain rfl := Finset.mem_singleton.mp huR
      exact Or.inr ⟨rfl, hSource hrG hv hyG hd hrDvd⟩
  have hErase : (B.erase p).card = 1 := by
    rw [Finset.card_erase_of_mem hpB, hB]
  obtain ⟨p', hRest⟩ := Finset.card_eq_one.mp hErase
  have hp'Rest : p' ∈ B.erase p := hRest.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hp'p, hp'B⟩ := Finset.mem_erase.mp hp'Rest
  have hp'G : p' ∈ G := Finset.mem_of_mem_filter _ hp'B
  have hBPair : B = {p, p'} := by rw [← hRest, Finset.insert_erase hpB]
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hNotBoth {z : ℕ} (hzB : z ∈ B) : z ∉ E := by
    intro hzE
    have hzPrime := (hP z (hGP (Finset.mem_of_mem_filter _ hzB))).1
    have hzX := (Finset.mem_filter.mp hzB).2
    have hzY := (Finset.mem_filter.mp hzE).2
    exact (hzPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hzX)) hzY
  have hpy : p ≠ y := fun heq => hNotBoth hpB (heq.symm ▸ hyE)
  have hp'y : p' ≠ y := fun heq => hNotBoth hp'B (heq.symm ▸ hyE)
  have hOnlyP : ∀ u ∈ G, u ∣ p + 1 → u = q := by
    intro u hu hd
    exact (hAllLinks u hu p hpG hd).elim And.left fun hr => (hpy hr.2).elim
  have hOnlyY : ∀ u ∈ G, u ∣ y + 1 → u = r := by
    intro u hu hd
    exact (hAllLinks u hu y hyG hd).elim (fun hq => (hpy hq.2.symm).elim) And.left
  have hNoneP' : ∀ u ∈ G, ¬ u ∣ p' + 1 := by
    intro u hu hd
    exact (hAllLinks u hu p' hp'G hd).elim (fun hq => hp'p hq.2) (fun hr => hp'y hr.2)
  exact ⟨p, hpB, q, hqN, r, hrN, y, hyE, p', hp'B, hp'p.symm, hrq.symm,
    hBPair, hNPair, hESingle, hqDvd, hqWeight, hrWeight, hCombined, hrAfter, hrDvd,
    hOnlyP, hOnlyY, hNoneP', hAllLinks⟩

#print axioms core45_five_large_two_nonseed_links

end OMA.Erdos1052Z11Core45FiveLargeTwoNonseedLinks
