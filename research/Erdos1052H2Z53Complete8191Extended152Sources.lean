import Erdos1052H2Z53Complete8191SourceClosure
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open private short_source_cofactor_after_chain from Erdos1052H2Z53Complete8191SourceClosure

/-- The sources tested past the first small exceptions of the complete 8191 chain. -/
def testedAfter152450047 : Finset ℕ := {1048573, 1438207, 1724413, 13891081, 152450047}

/-- The remaining small sources at cofactor below 32768. -/
def sourceExceptionsAfter152450047 (q : ℕ) : Finset ℕ :=
  if q = 1048573 then {2147477503, 28451979781} else
  if q = 1438207 then {304899883} else
  if q = 1724413 then {1462302223} else
  if q = 13891081 then {1778058367, 2944909171} else
  ∅

private def sourceCertificates (q : ℕ) : List (ℕ × ℕ) :=
  if q = 1048573 then [
    (2, 5), (4, 3), (8, 7), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 13),
    (212, 5), (256, 3), (424, 3), (512, 5),
    (848, 7), (1024, 3), (1696, 3), (3392, 5),
    (4096, 3), (5618, 33647), (6784, 3), (8192, 5),
    (11236, 3), (13568, 11), (16384, 3), (22472, 5),
    (27136, 3)
  ] else
  if q = 1438207 then [
    (2, 709), (4, 3), (8, 5), (16, 3),
    (32, 29), (64, 3), (106, 3), (128, 5),
    (256, 3), (424, 3), (512, 7), (848, 5),
    (1024, 3), (1696, 3), (2048, 5), (3392, 19),
    (4096, 3), (5618, 5), (6784, 3), (8192, 2137),
    (11236, 3), (13568, 5), (16384, 3), (22472, 18049),
    (27134, 277), (27136, 3)
  ] else
  if q = 1724413 then [
    (2, 5), (4, 3), (8, 43), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 8317),
    (212, 5), (256, 3), (424, 3), (512, 5),
    (1024, 3), (1696, 3), (2048, 13), (3392, 5),
    (4096, 3), (5618, 181), (6784, 3), (8192, 5),
    (11236, 3), (13568, 11), (16384, 3), (22472, 5),
    (27134, 31), (27136, 3)
  ] else
  if q = 13891081 then [
    (2, 11), (4, 3), (8, 7), (16, 3),
    (32, 4723), (64, 3), (106, 3), (256, 3),
    (424, 3), (512, 7), (848, 7), (1024, 3),
    (1696, 3), (2048, 11), (3392, 31), (4096, 3),
    (5618, 106441), (6784, 3), (8192, 101), (11236, 3),
    (13568, 19), (16384, 3), (22472, 23), (27134, 13),
    (27136, 3)
  ] else
  if q = 152450047 then [
    (2, 409), (4, 3), (8, 5), (16, 3),
    (32, 97), (64, 3), (106, 3), (128, 5),
    (212, 19), (256, 3), (424, 3), (512, 7),
    (848, 5), (1024, 3), (1696, 3), (2048, 5),
    (3392, 23), (4096, 3), (5618, 5), (6784, 3),
    (8192, 19), (11236, 3), (13568, 5), (16384, 3),
    (22472, 37), (27134, 13), (27136, 3)
  ] else
  []

private def SourceCertificate (q r : ℕ) : Prop :=
  ∀ i : Fin 21, ∀ j : Fin 4, 0 < (i : ℕ) →
    let k := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * r
    let p := q * k - 1
    k < 32768 → ¬ q ∣ k →
      p ∈ sourceExceptionsAfter152450047 q ∨
      let f := ((sourceCertificates q).find? fun t => t.1 == k).getD (0, 1) |>.2
      1 < f ∧ f < p ∧ f ∣ p

set_option maxHeartbeats 4000000 in
private theorem checked_sources :
    ∀ q ∈ testedAfter152450047, ∀ r ∈ ({1,13567,430783} : Finset ℕ), SourceCertificate q r := by
  intro q hq r hr
  simp only [testedAfter152450047, Finset.mem_insert, Finset.mem_singleton] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;>
    (rcases hq with rfl | rfl | rfl | rfl | rfl) <;> unfold SourceCertificate <;> decide +kernel

private theorem no_source_in_chain :
    ∀ q ∈ testedAfter152450047, ∀ p ∈ complete8191SourceChainCore, ¬ q ∣ p + 1 := by
  decide +kernel

/-- An extended cofactor sieve for four sources of the complete 8191 chain and for 152450047. -/
theorem source_cases_with_extended_cofactor_after_152450047 {m e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3div : 3 ∣ m / 2)
    (hCore : complete8191SourceChainCore ⊆ P)
    (hcut : ∀ p ∈ P, p ∉ complete8191SourceChainCore → 130634420 ≤ p)
    (hqT : q ∈ testedAfter152450047) (hq : q ∈ P) (hp : p ∈ P) (hd : q ∣ p + 1) :
    p ∈ sourceExceptionsAfter152450047 q ∨ q * 32768 - 1 ≤ p := by
  by_cases hfar : q * 32768 - 1 ≤ p
  · exact Or.inr hfar
  left
  have hpC : p ∉ complete8191SourceChainCore := fun h => no_source_in_chain q hqT p h hd
  have hq53 := (show ∀ q ∈ testedAfter152450047, q ≠ 53 by decide) q hqT
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 32768 := by
    by_contra! hlarge
    have hle := Nat.mul_le_mul_left q hlarge
    omega
  obtain ⟨hnq, i, j, r, hi0, hi, hj, hr, hform⟩ :=
    short_source_cofactor_after_chain hP E hm4 h3div hCore hcut hp hpC hq hq53 hk (by omega)
  have hEq : p = q * (2 ^ i * 53 ^ j * r) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  rcases checked_sources q hqT r hr ⟨i, hi⟩ ⟨j, hj⟩ hi0 (hform ▸ hlim) (hform ▸ hnq) with hin | hf
  · exact hEq.symm ▸ hin
  · exact (Nat.not_prime_of_dvd_of_lt hf.2.2 hf.1 hf.2.1 (hEq ▸ (hP p hp).1)).elim

end OMA.Erdos1052Z53With421.Branch8191
