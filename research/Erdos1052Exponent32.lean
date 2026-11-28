import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic

/-! Checked finite certificates for two exponent classes in Erdős 1052.

The balance equation and uniqueness condition come from H2 of the reduction in
pull request 15903. A certificate propagates odd prime divisors through the
simple factors and finds an odd square outside the unique repeated prime.

For e = 32 modulo 64 the checked table excludes 240 primes and leaves 74.
For e = 64 modulo 128 it excludes 245 primes and leaves 69. The reduction
already excludes z = 7 in the first class.
-/

namespace Erdos1052Exponent32

open scoped BigOperators

structure PowerBalance (k n a z e : ℕ) (P : Finset ℕ) : Prop where
  exponent : e % (2 * k) = k
  equation : (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1) = 2 * n
  simple : ∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → p ∈ P
  unique : ∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n

/-- The original exponent-32 balance condition. -/
abbrev Balance := PowerBalance 32

private theorem root_factor_dvd {k z e : ℕ} (he : e % (2 * k) = k) :
    z ^ k + 1 ∣ z ^ e + 1 := by
  let j := 2 * (e / (2 * k)) + 1
  have hj : Odd j := ⟨e / (2 * k), rfl⟩
  have he' : e = k * j := by
    calc
      e = e % (2 * k) + (2 * k) * (e / (2 * k)) := (Nat.mod_add_div _ _).symm
      _ = k * j := by
        rw [he]
        dsimp [j]
        ring
  have hd := hj.nat_add_dvd_pow_add_pow (z ^ k) 1
  rwa [one_pow, ← pow_mul, ← he'] at hd

private theorem cancel_two {p k n : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p ^ k ∣ 2 * n) : p ^ k ∣ n := by
  have hnd : ¬ p ∣ 2 := by
    intro h
    exact h2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
  have hc : p.Coprime 2 := (hp.coprime_iff_not_dvd).mpr hnd
  exact (hc.pow_left k).dvd_of_dvd_mul_left hd

private theorem dvd_prod_of_dvd_term {d q : ℕ} {P : Finset ℕ}
    (hq : q ∈ P) (hd : d ∣ q + 1) : d ∣ ∏ x ∈ P, (x + 1) := by
  rw [← Finset.mul_prod_erase P (fun x => x + 1) hq]
  exact dvd_mul_of_dvd_left hd _

theorem mem_of_root {k n a z e p : ℕ} {P : Finset ℕ} (h : PowerBalance k n a z e P)
    (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z) (hd : p ∣ z ^ k + 1) : p ∈ P := by
  have hd' := hd.trans (root_factor_dvd h.exponent)
  have hleft : p ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd' _) _
  rw [h.equation] at hleft
  have hn : p ^ 1 ∣ 2 * n := by simpa using hleft
  exact h.simple p hp h2 hz (by simpa using cancel_two hp h2 hn)

theorem mem_of_successor {k n a z e p q : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hq : q ∈ P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hd : p ∣ q + 1) : p ∈ P := by
  have hleft : p ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ x ∈ P, (x + 1) :=
    dvd_mul_of_dvd_right (dvd_prod_of_dvd_term hq hd) _
  rw [h.equation] at hleft
  have hn : p ^ 1 ∣ 2 * n := by simpa using hleft
  exact h.simple p hp h2 hz (by simpa using cancel_two hp h2 hn)

private theorem contradiction_of_square {k n a z e p : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hd : p ^ 2 ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1)) : False := by
  rw [h.equation] at hd
  exact h.unique p hp h2 hz (cancel_two hp h2 hd)

theorem root_square {k n a z e p : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hsq : p ^ 2 ∣ z ^ k + 1) : False :=
  contradiction_of_square h hp h2 hz
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hsq.trans (root_factor_dvd h.exponent)) _) _)

theorem successor_square {k n a z e p q : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hq : q ∈ P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hsq : p ^ 2 ∣ q + 1) : False :=
  contradiction_of_square h hp h2 hz (dvd_mul_of_dvd_right (dvd_prod_of_dvd_term hq hsq) _)

theorem root_and_successor {k n a z e p q : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hq : q ∈ P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hr : p ∣ z ^ k + 1) (hs : p ∣ q + 1) : False := by
  have hx : p ∣ (2 ^ a + 1) * (z ^ e + 1) :=
    dvd_mul_of_dvd_right (hr.trans (root_factor_dvd h.exponent)) _
  have hy := dvd_prod_of_dvd_term hq hs
  apply contradiction_of_square h hp h2 hz
  simpa only [pow_two] using mul_dvd_mul hx hy

theorem two_successors {k n a z e p q r : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hq : q ∈ P) (hr : r ∈ P) (hqr : q ≠ r)
    (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z) (hdq : p ∣ q + 1) (hdr : p ∣ r + 1) : False := by
  have hremain : r ∈ P.erase q := Finset.mem_erase.mpr ⟨hqr.symm, hr⟩
  have hsq : p ^ 2 ∣ ∏ x ∈ P, (x + 1) := by
    rw [← Finset.mul_prod_erase P (fun x => x + 1) hq, pow_two]
    exact mul_dvd_mul hdq (dvd_prod_of_dvd_term hremain hdr)
  exact contradiction_of_square h hp h2 hz (dvd_mul_of_dvd_right hsq _)

set_option maxRecDepth 8192 in
theorem excludes_23 {n a e : ℕ} {P : Finset ℕ} (h : Balance n a 23 e P) : False := by
  have h257 := mem_of_root h (p := 257) (by decide) (by decide) (by decide) (by decide)
  have h43 := mem_of_successor h h257 (p := 43) (by decide) (by decide) (by decide) (by decide)
  have h11 := mem_of_successor h h43 (p := 11) (by decide) (by decide) (by decide) (by decide)
  exact two_successors h h257 h11 (p := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem excludes_137 {n a e : ℕ} {P : Finset ℕ} (h : Balance n a 137 e P) : False := by
  have hq := mem_of_root h (p := 1601) (by decide) (by decide) (by decide) (by decide)
  exact successor_square h hq (p := 3) (by decide) (by decide) (by decide) (by decide)

end Erdos1052Exponent32

namespace Erdos1052Exponent32

/-! A certificate checker for the numerical exclusions from the companion scan.
An origin of zero denotes the factor z^k + 1. A nonzero origin q denotes q + 1.
The checker only uses origins already forced by earlier steps. -/

private abbrev Link := ℕ × ℕ

private inductive Collision where
  | square (prime origin : ℕ)
  | pair (prime first second : ℕ)

private structure Certificate where
  z : ℕ
  chain : List Link
  collision : Collision

private def sourceFactor (k z origin : ℕ) : ℕ :=
  if origin = 0 then z ^ k + 1 else origin + 1

private abbrev sourceKnown (seen : List ℕ) (origin : ℕ) : Prop :=
  origin = 0 ∨ origin ∈ seen

private abbrev validPrime (bank : List ℕ) (z p : ℕ) : Prop :=
  p ∈ bank ∧ p ≠ 2 ∧ p ≠ z

private def checkChain (bank : List ℕ) (k z : ℕ) (seen : List ℕ) : List Link → Bool
  | [] => true
  | (p, origin) :: rest =>
    decide (validPrime bank z p ∧ sourceKnown seen origin ∧ p ∣ sourceFactor k z origin) &&
      checkChain bank k z (p :: seen) rest

private def seenAfter (seen : List ℕ) (chain : List Link) : List ℕ :=
  chain.foldl (fun acc link => link.1 :: acc) seen

private def checkCollision (bank : List ℕ) (k z : ℕ) (seen : List ℕ) : Collision → Bool
  | .square p origin =>
    decide (validPrime bank z p ∧ sourceKnown seen origin ∧ p ^ 2 ∣ sourceFactor k z origin)
  | .pair p first second =>
    decide (validPrime bank z p ∧ first ≠ second ∧
      sourceKnown seen first ∧ sourceKnown seen second ∧
      p ∣ sourceFactor k z first ∧ p ∣ sourceFactor k z second)

private def checkCertificate (bank : List ℕ) (k : ℕ) (c : Certificate) : Bool :=
  checkChain bank k c.z [] c.chain &&
    checkCollision bank k c.z (seenAfter [] c.chain) c.collision

private theorem mem_of_checked_link {k n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) {bank seen : List ℕ}
    (hprime : ∀ p ∈ bank, p.Prime) (hseen : ∀ p ∈ seen, p ∈ P)
    {p origin : ℕ}
    (ok : validPrime bank z p ∧ sourceKnown seen origin ∧ p ∣ sourceFactor k z origin) :
    p ∈ P := by
  obtain ⟨⟨hp, h2, hz⟩, hsource, hd⟩ := ok
  by_cases hroot : origin = 0
  · apply mem_of_root h (hprime p hp) h2 hz
    simpa [sourceFactor, hroot] using hd
  · apply mem_of_successor h (hseen origin (hsource.resolve_left hroot)) (hprime p hp) h2 hz
    simpa [sourceFactor, hroot] using hd

private theorem mem_of_checked_chain {k n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) {bank : List ℕ} (hprime : ∀ p ∈ bank, p.Prime)
    (chain : List Link) (seen : List ℕ) (hseen : ∀ p ∈ seen, p ∈ P)
    (ok : checkChain bank k z seen chain = true) :
    ∀ p ∈ seenAfter seen chain, p ∈ P := by
  induction chain generalizing seen with
  | nil => simpa [seenAfter] using hseen
  | cons link rest ih =>
    obtain ⟨p, origin⟩ := link
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hp := mem_of_checked_link h hprime hseen ok.1
    change ∀ q ∈ seenAfter (p :: seen) rest, q ∈ P
    refine ih (p :: seen) ?_ ok.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hseen q hq

private theorem false_of_checked_collision {k n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) {bank seen : List ℕ}
    (hprime : ∀ p ∈ bank, p.Prime) (hseen : ∀ p ∈ seen, p ∈ P)
    (collision : Collision) (ok : checkCollision bank k z seen collision = true) : False := by
  cases collision with
  | square p origin =>
    simp only [checkCollision, decide_eq_true_eq] at ok
    obtain ⟨⟨hp, h2, hz⟩, hsource, hd⟩ := ok
    by_cases hroot : origin = 0
    · apply root_square h (hprime p hp) h2 hz
      simpa [sourceFactor, hroot] using hd
    · apply successor_square h (hseen origin (hsource.resolve_left hroot)) (hprime p hp) h2 hz
      simpa [sourceFactor, hroot] using hd
  | pair p first second =>
    simp only [checkCollision, decide_eq_true_eq] at ok
    obtain ⟨⟨hp, h2, hz⟩, hne, hfirst, hsecond, hd1, hd2⟩ := ok
    by_cases hfirstRoot : first = 0
    · have hsecondSimple : second ≠ 0 := by
        intro heq
        exact hne (hfirstRoot.trans heq.symm)
      apply root_and_successor h (hseen second (hsecond.resolve_left hsecondSimple))
        (hprime p hp) h2 hz
      · simpa [sourceFactor, hfirstRoot] using hd1
      · simpa [sourceFactor, hsecondSimple] using hd2
    · by_cases hsecondRoot : second = 0
      · apply root_and_successor h (hseen first (hfirst.resolve_left hfirstRoot))
          (hprime p hp) h2 hz
        · simpa [sourceFactor, hsecondRoot] using hd2
        · simpa [sourceFactor, hfirstRoot] using hd1
      · apply two_successors h (hseen first (hfirst.resolve_left hfirstRoot))
          (hseen second (hsecond.resolve_left hsecondRoot)) hne (hprime p hp) h2 hz
        · simpa [sourceFactor, hfirstRoot] using hd1
        · simpa [sourceFactor, hsecondRoot] using hd2

private theorem false_of_checked_certificate {k n a e : ℕ} {P : Finset ℕ}
    {bank : List ℕ} (hprime : ∀ p ∈ bank, p.Prime)
    {c : Certificate} (h : PowerBalance k n a c.z e P) (ok : checkCertificate bank k c = true) : False := by
  simp only [checkCertificate, Bool.and_eq_true] at ok
  exact false_of_checked_collision h hprime
    (mem_of_checked_chain h hprime c.chain [] (by simp) ok.1) c.collision ok.2

private theorem prime_cons {p : ℕ} {ps : List ℕ}
    (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime) : ∀ q ∈ p :: ps, q.Prime := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact hps q hq

private theorem primes_nil : ∀ q ∈ ([] : List ℕ), q.Prime := by simp


-- Numerical certificates found by the modular-arithmetic scans.
private def primeBank : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43,
  47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 103, 107,
  109, 113, 139, 149, 157, 167, 173, 191, 193, 199, 229, 257,
  269, 281, 293, 307, 313, 347, 349, 397, 449, 491, 557, 563,
  577, 587, 641, 647, 653, 727, 739, 761, 769, 929, 967, 983,
  1103, 1153, 1217, 1259, 1409, 1601, 1741, 1901, 2213, 2347, 2423, 2531,
  2689, 2753, 3137, 3299, 3329, 3457, 3877, 3931, 4159, 4289, 4339, 4481,
  4801, 5099, 5569, 5953, 6029, 6529, 6827, 7297, 7489, 7559, 7681, 7937,
  8093, 8641, 8677, 9281, 9497, 9601, 9857, 10177, 10433, 11393, 11777, 11969,
  13249, 13313, 13441, 13537, 13697, 14081, 14593, 14657, 15101, 15361, 15937, 16001,
  16361, 17921, 18049, 19009, 19073, 19841, 20353, 20627, 20929, 21569, 22721, 23041,
  23297, 25013, 25601, 25793, 26497, 27073, 28289, 29761, 30593, 30977, 31489, 32371,
  34369, 35969, 36097, 36353, 37889, 38149, 38273, 40577, 40961, 41729, 43649, 45697,
  45953, 49921, 51137, 51713, 52609, 53441, 53633, 55681, 57089, 57601, 60289, 62401,
  65537, 68993, 70529, 72577, 81707, 82507, 85889, 86263, 100129, 100801, 102913, 103681,
  105601, 107777, 108161, 114113, 117889, 119297, 120577, 128257, 128321, 134401, 137537, 138497,
  140417, 143873, 151681, 164449, 165569, 166657, 186113, 200257, 203393, 205441, 205633, 211073,
  214849, 225601, 238657, 255617, 258967, 259841, 276949, 292993, 299137, 328897, 335681, 340801,
  346433, 351041, 381697, 383489, 386689, 388481, 419201, 440507, 444929, 449153, 451201, 475649,
  486379, 490241, 492673, 495041, 511843, 520193, 522113, 522881, 524801, 603457, 616321, 632897,
  634241, 635969, 661889, 665857, 742913, 762241, 816961, 902401, 924929, 964097, 991873, 1012481,
  1066049, 1093249, 1109249, 1120001, 1207681, 1269953, 1286657, 1450753, 1458817, 1460033, 1565441, 1633057,
  1634603, 1804801, 1828609, 1868033, 2030683, 2036257, 2079617, 2364619, 2372737, 2484353, 2576641, 2607403,
  2918273, 2940097, 3072001, 3215197, 3230593, 3232769, 3266113, 3290561, 3400193, 3427777, 3657217, 3853313,
  4072513, 4094743, 4326401, 4375937, 4376833, 4452737, 4669697, 4906229, 5927681, 6166913, 6894337, 7576321,
  7699649, 8129921, 8498177, 9194881, 9807617, 10079567, 10702721, 11070593, 12127873, 12587009, 12653057, 12866561,
  12953921, 14187713, 15644417, 16244609, 17110337, 17189569, 19554881, 23247233, 27362497, 29669377, 29820289, 30409217,
  30835489, 31310849, 33787777, 34594561, 41131009, 47622401, 49497089, 52360193, 53347201, 54724993, 58627969, 61017259,
  61670977, 67861249, 77165953, 86847361, 89358209, 102126593, 112047233, 117255937, 135038273, 163531649, 171149057, 178061441,
  181518977, 212311553, 234511873, 264378113, 273066049, 278987521, 284561281, 312741761, 366103553, 389303617, 421127297, 424178561,
  658302209, 676931201, 777584257, 843517057, 885456769, 947479297
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem primeBank_sound : ∀ p ∈ primeBank, p.Prime := by
  unfold primeBank
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private def smallDivisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def candidateCovered (excluded remaining : List ℕ) (z : ℕ) : Bool :=
  smallDivisors.any (fun d => decide (1 < d ∧ d < z ∧ d ∣ z)) ||
    decide (z ∈ excluded ∨ z ∈ remaining)

private theorem mem_of_coverage {z : ℕ} {excluded remaining : List ℕ}
    (checked : (List.range' 7 2093).all (candidateCovered excluded remaining) = true)
    (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100) (hn : z ∉ excluded) :
    z ∈ remaining := by
  have hmem : z ∈ List.range' 7 2093 := List.mem_range'_1.mpr ⟨hlo, hhi⟩
  have hc := List.all_eq_true.mp checked z hmem
  simp only [candidateCovered, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hd | hz | hz
  · obtain ⟨d, _, hcheck⟩ := List.any_eq_true.mp hd
    obtain ⟨h1, hdz, hdiv⟩ := of_decide_eq_true hcheck
    rcases (Nat.dvd_prime hp).mp hdiv with he | he <;> omega
  · exact (hn hz).elim
  · exact hz


private def certificates32 : List Certificate := [
  ⟨7, [(7699649, 0)], .square 5 7699649⟩,
  ⟨11, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨13, [(1601, 0)], .square 3 1601⟩,
  ⟨17, [(1409, 0), (165569, 0)], .pair 3 1409 165569⟩,
  ⟨19, [(151681, 0), (149, 151681)], .square 5 149⟩,
  ⟨23, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨29, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨31, [(4801, 0)], .square 7 4801⟩,
  ⟨37, [(449, 0)], .square 3 449⟩,
  ⟨43, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨47, [(292993, 0), (59, 292993), (191, 292993)], .pair 3 59 191⟩,
  ⟨61, [(3853313, 0)], .square 3 3853313⟩,
  ⟨67, [(577, 0)], .square 17 577⟩,
  ⟨71, [(449, 0)], .square 3 449⟩,
  ⟨73, [(603457, 0), (53, 603457)], .square 3 53⟩,
  ⟨79, [(449, 0)], .square 3 449⟩,
  ⟨83, [(577, 0)], .square 17 577⟩,
  ⟨89, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨97, [(577, 0)], .square 17 577⟩,
  ⟨103, [(632897, 0)], .square 3 632897⟩,
  ⟨107, [(4801, 0)], .square 7 4801⟩,
  ⟨109, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨113, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨127, [(1207681, 0), (86263, 1207681), (41, 86263)], .pair 7 1207681 41⟩,
  ⟨131, [(449, 0)], .square 3 449⟩,
  ⟨137, [(1601, 0)], .square 3 1601⟩,
  ⟨139, [(1601, 0)], .square 3 1601⟩,
  ⟨151, [(7937, 0)], .square 3 7937⟩,
  ⟨167, [(19009, 0), (5, 19009), (1901, 19009)], .pair 3 5 1901⟩,
  ⟨173, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨193, [(475649, 0)], .square 3 475649⟩,
  ⟨197, [(128321, 0)], .square 3 128321⟩,
  ⟨211, [(16001, 0)], .square 3 16001⟩,
  ⟨223, [(2753, 0)], .square 3 2753⟩,
  ⟨233, [(4289, 0), (5, 4289)], .pair 3 4289 5⟩,
  ⟨239, [(31310849, 0)], .square 5 31310849⟩,
  ⟨241, [(5569, 0), (557, 5569)], .square 3 557⟩,
  ⟨257, [(65537, 0)], .square 3 65537⟩,
  ⟨263, [(57089, 0), (520193, 0)], .pair 3 57089 520193⟩,
  ⟨269, [(335681, 0)], .square 3 335681⟩,
  ⟨271, [(1217, 0), (346433, 0)], .pair 3 1217 346433⟩,
  ⟨277, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨281, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨283, [(3329, 0)], .square 3 3329⟩,
  ⟨307, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨311, [(577, 0)], .square 17 577⟩,
  ⟨313, [(137537, 0)], .square 3 137537⟩,
  ⟨331, [(30977, 0)], .square 3 30977⟩,
  ⟨347, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨349, [(11969, 0)], .square 3 11969⟩,
  ⟨353, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨359, [(273066049, 0)], .square 5 273066049⟩,
  ⟨373, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨379, [(389303617, 0), (7559, 389303617)], .square 3 7559⟩,
  ⟨383, [(7489, 0), (107, 7489)], .square 3 107⟩,
  ⟨389, [(419201, 0)], .square 3 419201⟩,
  ⟨397, [(449, 0)], .square 3 449⟩,
  ⟨419, [(257, 0), (351041, 0)], .pair 3 257 351041⟩,
  ⟨421, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨431, [(577, 0)], .square 17 577⟩,
  ⟨433, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨439, [(328897, 0), (164449, 328897)], .square 5 164449⟩,
  ⟨443, [(25601, 0), (17, 25601)], .square 3 17⟩,
  ⟨449, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨457, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨461, [(29761, 0), (647, 29761)], .square 3 647⟩,
  ⟨463, [(140417, 0)], .square 3 140417⟩,
  ⟨479, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨487, [(17189569, 0), (5, 17189569), (9497, 17189569)], .pair 3 5 9497⟩,
  ⟨491, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨499, [(577, 0)], .square 17 577⟩,
  ⟨503, [(257, 0), (11777, 0)], .pair 3 257 11777⟩,
  ⟨521, [(34369, 0), (5, 34369), (491, 34369)], .pair 3 5 491⟩,
  ⟨523, [(1460033, 0)], .square 3 1460033⟩,
  ⟨547, [(19009, 0), (5, 19009), (1901, 19009)], .pair 3 5 1901⟩,
  ⟨557, [(449, 0)], .square 3 449⟩,
  ⟨563, [(53441, 0)], .square 3 53441⟩,
  ⟨569, [(495041, 0), (82507, 495041), (20627, 82507)], .square 3 20627⟩,
  ⟨577, [(203393, 0), (386689, 0), (109, 203393)], .pair 5 386689 109⟩,
  ⟨587, [(4481, 0)], .square 3 4481⟩,
  ⟨593, [(635969, 0), (5, 635969)], .pair 3 635969 5⟩,
  ⟨599, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨601, [(3457, 0), (13, 3457)], .pair 7 3457 13⟩,
  ⟨613, [(100801, 0), (13, 100801), (3877, 100801)], .pair 7 13 3877⟩,
  ⟨619, [(577, 0)], .square 17 577⟩,
  ⟨631, [(449, 0)], .square 3 449⟩,
  ⟨643, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨647, [(13697, 0)], .square 3 13697⟩,
  ⟨653, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨659, [(1565441, 0)], .square 3 1565441⟩,
  ⟨661, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨673, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨677, [(1601, 0)], .square 3 1601⟩,
  ⟨683, [(449, 0)], .square 3 449⟩,
  ⟨691, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨701, [(2753, 0)], .square 3 2753⟩,
  ⟨719, [(28289, 0), (5, 28289)], .pair 3 28289 5⟩,
  ⟨727, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨733, [(4801, 0)], .square 7 4801⟩,
  ⟨739, [(1601, 0)], .square 3 1601⟩,
  ⟨743, [(449, 0)], .square 3 449⟩,
  ⟨751, [(51137, 0)], .square 3 51137⟩,
  ⟨757, [(1601, 0)], .square 3 1601⟩,
  ⟨761, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨769, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨773, [(1601, 0)], .square 3 1601⟩,
  ⟨797, [(22721, 0), (1458817, 0), (43, 1458817), (11, 43)], .pair 3 22721 11⟩,
  ⟨809, [(577, 0)], .square 17 577⟩,
  ⟨811, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨821, [(3329, 0)], .square 3 3329⟩,
  ⟨823, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨827, [(449, 0)], .square 3 449⟩,
  ⟨853, [(340801, 0), (2213, 340801)], .square 3 2213⟩,
  ⟨857, [(13249, 0)], .square 5 13249⟩,
  ⟨859, [(1601, 0)], .square 3 1601⟩,
  ⟨863, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨877, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨881, [(1269953, 0)], .square 3 1269953⟩,
  ⟨887, [(1093249, 0)], .square 5 1093249⟩,
  ⟨911, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨919, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨929, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨937, [(26497, 0), (13249, 26497)], .square 5 13249⟩,
  ⟨941, [(4072513, 0), (2036257, 4072513), (37, 2036257), (3931, 2036257), (19, 37), (983, 3931), (5, 19)], .pair 3 983 5⟩,
  ⟨947, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨953, [(37889, 0)], .square 3 37889⟩,
  ⟨967, [(19554881, 0), (173, 19554881)], .pair 3 19554881 173⟩,
  ⟨977, [(449, 0)], .square 3 449⟩,
  ⟨997, [(45697, 0), (73, 45697), (313, 45697), (37, 73), (157, 313), (19, 37), (79, 157)], .pair 5 19 79⟩,
  ⟨1009, [(2372737, 0), (67, 2372737), (17, 67)], .square 3 17⟩,
  ⟨1013, [(577, 0)], .square 17 577⟩,
  ⟨1019, [(62401, 0), (41, 62401), (761, 62401)], .pair 3 41 761⟩,
  ⟨1031, [(577, 0)], .square 17 577⟩,
  ⟨1033, [(214849, 0)], .square 5 214849⟩,
  ⟨1039, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1049, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1051, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1061, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1063, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1069, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1087, [(577, 0)], .square 17 577⟩,
  ⟨1091, [(30593, 0), (5099, 30593)], .pair 3 30593 5099⟩,
  ⟨1093, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1097, [(27073, 0), (13537, 27073), (967, 13537)], .square 11 967⟩,
  ⟨1103, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1109, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1117, [(577, 0)], .square 17 577⟩,
  ⟨1123, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨1129, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1151, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1153, [(665857, 0)], .square 577 665857⟩,
  ⟨1163, [(12953921, 0), (23, 12953921)], .pair 3 12953921 23⟩,
  ⟨1171, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1187, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1193, [(257, 0), (3137, 0)], .pair 3 257 3137⟩,
  ⟨1229, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1237, [(577, 0)], .square 17 577⟩,
  ⟨1249, [(769, 0), (41729, 0)], .pair 5 769 41729⟩,
  ⟨1259, [(20353, 0), (10177, 20353), (727, 10177)], .pair 7 10177 727⟩,
  ⟨1277, [(577, 0)], .square 17 577⟩,
  ⟨1283, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1289, [(449, 0)], .square 3 449⟩,
  ⟨1291, [(1066049, 0)], .square 3 1066049⟩,
  ⟨1301, [(522881, 0)], .square 3 522881⟩,
  ⟨1307, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1321, [(924929, 0)], .square 3 924929⟩,
  ⟨1327, [(61670977, 0), (30835489, 61670977), (5, 30835489), (440507, 30835489)], .pair 3 5 440507⟩,
  ⟨1373, [(3427777, 0), (17, 3427777)], .square 3 17⟩,
  ⟨1381, [(114113, 0), (11, 114113)], .pair 3 114113 11⟩,
  ⟨1399, [(449, 0)], .square 3 449⟩,
  ⟨1409, [(11969, 0)], .square 3 11969⟩,
  ⟨1423, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1427, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1433, [(3290561, 0)], .square 3 3290561⟩,
  ⟨1439, [(762241, 0), (816961, 0)], .pair 19 762241 816961⟩,
  ⟨1447, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1453, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1459, [(15937, 0), (128257, 0)], .pair 13 15937 128257⟩,
  ⟨1471, [(6529, 0), (5, 6529), (653, 6529)], .pair 3 5 653⟩,
  ⟨1483, [(4669697, 0), (11, 4669697)], .pair 3 4669697 11⟩,
  ⟨1487, [(5953, 0), (229, 5953), (5, 229), (23, 229)], .pair 3 5 23⟩,
  ⟨1499, [(577, 0)], .square 17 577⟩,
  ⟨1511, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1523, [(14657, 0), (349, 14657)], .square 5 349⟩,
  ⟨1531, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1543, [(2753, 0)], .square 3 2753⟩,
  ⟨1549, [(2918273, 0), (486379, 2918273), (5, 486379)], .pair 3 2918273 5⟩,
  ⟨1553, [(257, 0), (186113, 0)], .pair 3 257 186113⟩,
  ⟨1567, [(843517057, 0), (103, 843517057), (4094743, 843517057), (13, 103), (511843, 4094743), (41, 511843)], .pair 7 13 41⟩,
  ⟨1571, [(22721, 0), (661889, 0)], .pair 3 22721 661889⟩,
  ⟨1579, [(1217, 0), (1409, 0)], .pair 3 1217 1409⟩,
  ⟨1583, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1597, [(11969, 0)], .square 3 11969⟩,
  ⟨1601, [(9281, 0), (388481, 0)], .pair 3 9281 388481⟩,
  ⟨1609, [(257, 0), (6166913, 0)], .pair 3 257 6166913⟩,
  ⟨1613, [(10433, 0), (47, 10433)], .pair 3 10433 47⟩,
  ⟨1619, [(21569, 0), (5, 21569)], .pair 3 21569 5⟩,
  ⟨1627, [(9194881, 0), (16361, 9194881)], .square 3 16361⟩,
  ⟨1637, [(257, 0), (9857, 0)], .pair 3 257 9857⟩,
  ⟨1657, [(17110337, 0), (307, 17110337)], .pair 7 17110337 307⟩,
  ⟨1663, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1667, [(8641, 0), (29, 8641), (149, 8641)], .pair 3 29 149⟩,
  ⟨1669, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1693, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1697, [(20929, 0), (13, 20929)], .pair 7 20929 13⟩,
  ⟨1699, [(200257, 0), (100129, 200257), (17, 100129)], .square 3 17⟩,
  ⟨1709, [(9601, 0), (4801, 9601)], .square 7 4801⟩,
  ⟨1723, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1741, [(7937, 0)], .square 3 7937⟩,
  ⟨1753, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1759, [(449, 0)], .square 3 449⟩,
  ⟨1777, [(10177, 0), (238657, 0)], .pair 7 10177 238657⟩,
  ⟨1783, [(769, 0), (205633, 0)], .pair 11 769 205633⟩,
  ⟨1787, [(444929, 0), (3400193, 0)], .pair 3 444929 3400193⟩,
  ⟨1789, [(25793, 0)], .square 3 25793⟩,
  ⟨1811, [(7937, 0)], .square 3 7937⟩,
  ⟨1831, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1867, [(449, 0)], .square 3 449⟩,
  ⟨1873, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1877, [(577, 0)], .square 17 577⟩,
  ⟨1889, [(14187713, 0), (2364619, 14187713), (5, 2364619)], .pair 3 14187713 5⟩,
  ⟨1901, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1913, [(135038273, 0), (3215197, 135038273)], .pair 7 135038273 3215197⟩,
  ⟨1931, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1933, [(577, 0)], .square 17 577⟩,
  ⟨1949, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨1951, [(449, 0)], .square 3 449⟩,
  ⟨1973, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1993, [(2940097, 0)], .square 7 2940097⟩,
  ⟨1997, [(577, 0)], .square 17 577⟩,
  ⟨1999, [(449, 0)], .square 3 449⟩,
  ⟨2003, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨2011, [(449, 0)], .square 3 449⟩,
  ⟨2017, [(4481, 0)], .square 3 4481⟩,
  ⟨2029, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨2063, [(449, 0)], .square 3 449⟩,
  ⟨2081, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨2083, [(3266113, 0), (1633057, 3266113), (1741, 1633057)], .pair 67 1633057 1741⟩,
  ⟨2089, [(8641, 0), (29, 8641), (149, 8641)], .pair 3 29 149⟩,
  ⟨2099, [(49921, 0), (109, 49921), (229, 49921)], .pair 5 109 229⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates32_checked :
    certificates32.all (checkCertificate primeBank 32) = true := by decide

/-- Excluded values of the repeated prime for e = 32 modulo 64. -/
def excludedPrimes : List ℕ := certificates32.map Certificate.z

set_option maxRecDepth 8192 in
theorem excludedPrimes_count : excludedPrimes.length = 240 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem excludedPrimes_nodup : excludedPrimes.Nodup := by decide

theorem excludes_of_mem {n a z e : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hz : z ∈ excludedPrimes) : False := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
  exact false_of_checked_certificate primeBank_sound h
    ((List.all_eq_true.mp certificates32_checked) c hc)

/-- Remaining primes in [7, 2100) for e = 32 modulo 64. -/
def remainingPrimes : List ℕ := [
  41, 53, 59, 101, 149, 157, 163, 179, 181, 191, 199, 227,
  229, 251, 293, 317, 337, 367, 401, 409, 467, 509, 541, 571,
  607, 617, 641, 709, 787, 829, 839, 883, 907, 971, 983, 991,
  1021, 1181, 1201, 1213, 1217, 1223, 1231, 1279, 1297, 1303, 1319, 1361,
  1367, 1429, 1451, 1481, 1489, 1493, 1559, 1607, 1621, 1721, 1733, 1747,
  1801, 1823, 1847, 1861, 1871, 1879, 1907, 1979, 1987, 2027, 2039, 2053,
  2069, 2087
]

set_option maxRecDepth 8192 in
theorem remainingPrimes_count : remainingPrimes.length = 74 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem coverage32_checked :
    (List.range' 7 2093).all (candidateCovered excludedPrimes remainingPrimes) = true := by decide

theorem mem_remaining_of_balance {n a z e : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100) :
    z ∈ remainingPrimes :=
  mem_of_coverage coverage32_checked hp hlo hhi (fun hz => excludes_of_mem h hz)


private def certificates64 : List Certificate := [
  ⟨7, [(35969, 0), (5, 35969)], .pair 3 35969 5⟩,
  ⟨13, [(3230593, 0), (1259, 3230593)], .square 3 1259⟩,
  ⟨17, [(769, 0), (138497, 0), (5, 769)], .pair 3 138497 5⟩,
  ⟨19, [(36097, 0), (18049, 36097)], .square 5 18049⟩,
  ⟨29, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨31, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨41, [(120577, 0), (60289, 120577), (6029, 60289)], .square 3 6029⟩,
  ⟨43, [(178061441, 0)], .square 13 178061441⟩,
  ⟨47, [(634241, 0), (15101, 634241)], .square 3 15101⟩,
  ⟨53, [(72577, 0), (11, 72577), (3299, 72577)], .pair 3 11 3299⟩,
  ⟨59, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨61, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨67, [(30977, 0)], .square 3 30977⟩,
  ⟨71, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨73, [(20353, 0), (10177, 20353), (727, 10177)], .pair 7 10177 727⟩,
  ⟨79, [(257, 0), (19841, 0)], .pair 3 257 19841⟩,
  ⟨83, [(4481, 0)], .square 3 4481⟩,
  ⟨89, [(257, 0), (211073, 0)], .pair 3 257 211073⟩,
  ⟨97, [(205441, 0), (139, 205441), (739, 205441)], .pair 5 139 739⟩,
  ⟨101, [(77165953, 0), (2030683, 77165953), (17, 2030683)], .square 3 17⟩,
  ⟨103, [(1409, 0), (5, 1409)], .pair 3 1409 5⟩,
  ⟨107, [(37889, 0)], .square 3 37889⟩,
  ⟨109, [(4375937, 0), (2423, 4375937)], .pair 3 4375937 2423⟩,
  ⟨113, [(257, 0), (181518977, 0)], .pair 3 257 181518977⟩,
  ⟨131, [(7297, 0), (89, 7297)], .square 3 89⟩,
  ⟨137, [(89358209, 0)], .square 3 89358209⟩,
  ⟨139, [(257, 0), (2576641, 0), (293, 2576641)], .pair 3 257 293⟩,
  ⟨149, [(284561281, 0), (29, 284561281), (4906229, 284561281)], .pair 3 29 4906229⟩,
  ⟨151, [(105601, 0), (397, 105601), (199, 397)], .square 5 199⟩,
  ⟨157, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨163, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨167, [(1409, 0), (107777, 0)], .pair 3 1409 107777⟩,
  ⟨173, [(257, 0), (1120001, 0)], .pair 3 257 1120001⟩,
  ⟨179, [(51713, 0)], .square 3 51713⟩,
  ⟨181, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨191, [(9807617, 0), (1634603, 9807617)], .pair 3 9807617 1634603⟩,
  ⟨193, [(11070593, 0)], .square 3 11070593⟩,
  ⟨197, [(299137, 0), (23, 299137), (929, 299137)], .pair 3 23 929⟩,
  ⟨199, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨223, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩,
  ⟨227, [(16244609, 0), (5, 16244609)], .pair 3 16244609 5⟩,
  ⟨229, [(676931201, 0)], .square 3 676931201⟩,
  ⟨233, [(13441, 0), (11, 13441), (47, 13441)], .pair 3 11 47⟩,
  ⟨239, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨241, [(18049, 0)], .square 5 18049⟩,
  ⟨257, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨271, [(991873, 0), (38149, 991873)], .square 5 38149⟩,
  ⟨277, [(49497089, 0), (5, 49497089)], .pair 3 49497089 5⟩,
  ⟨281, [(13441, 0), (11, 13441), (47, 13441)], .pair 3 11 47⟩,
  ⟨283, [(257, 0), (40577, 0)], .pair 3 257 40577⟩,
  ⟨293, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨307, [(492673, 0), (13, 492673)], .pair 7 492673 13⟩,
  ⟨311, [(12866561, 0)], .square 3 12866561⟩,
  ⟨313, [(11393, 0)], .square 3 11393⟩,
  ⟨317, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨331, [(3329, 0)], .square 3 3329⟩,
  ⟨337, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨347, [(769, 0), (2689, 0)], .pair 5 769 2689⟩,
  ⟨349, [(1868033, 0), (563, 1868033)], .pair 3 1868033 563⟩,
  ⟨359, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨367, [(490241, 0), (81707, 490241)], .pair 3 490241 81707⟩,
  ⟨373, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨379, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨383, [(143873, 0)], .square 3 143873⟩,
  ⟨397, [(641, 0), (12587009, 0)], .pair 3 641 12587009⟩,
  ⟨401, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨409, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨431, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨433, [(1409, 0), (5, 1409)], .pair 3 1409 5⟩,
  ⟨439, [(34594561, 0)], .square 4159 34594561⟩,
  ⟨449, [(264378113, 0)], .square 3 264378113⟩,
  ⟨457, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨461, [(3329, 0)], .square 3 3329⟩,
  ⟨467, [(212311553, 0), (13, 212311553)], .pair 7 212311553 13⟩,
  ⟨479, [(6894337, 0)], .square 11 6894337⟩,
  ⟨491, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨503, [(4481, 0)], .square 3 4481⟩,
  ⟨509, [(143873, 0)], .square 3 143873⟩,
  ⟨523, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨541, [(23041, 0), (41, 23041), (281, 23041)], .pair 3 41 281⟩,
  ⟨557, [(641, 0), (10702721, 0)], .pair 3 641 10702721⟩,
  ⟨563, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨569, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨571, [(7576321, 0), (17, 7576321)], .square 3 17⟩,
  ⟨577, [(47622401, 0)], .square 3 47622401⟩,
  ⟨593, [(257, 0), (41131009, 0), (5, 41131009)], .pair 3 257 5⟩,
  ⟨599, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨601, [(55681, 0), (11, 55681), (2531, 55681)], .pair 3 11 2531⟩,
  ⟨607, [(53347201, 0), (258967, 53347201), (32371, 258967), (8093, 32371), (71, 8093)], .square 3 71⟩,
  ⟨613, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨617, [(28289, 0), (5, 28289)], .pair 3 28289 5⟩,
  ⟨619, [(23041, 0), (86847361, 0), (41, 23041)], .pair 7 86847361 41⟩,
  ⟨631, [(14593, 0), (7297, 14593), (89, 7297)], .square 3 89⟩,
  ⟨647, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨653, [(33787777, 0), (276949, 33787777)], .square 5 276949⟩,
  ⟨673, [(769, 0), (102913, 0)], .pair 7 769 102913⟩,
  ⟨683, [(641, 0), (53633, 0)], .pair 3 641 53633⟩,
  ⟨691, [(1409, 0), (5, 1409)], .pair 3 1409 5⟩,
  ⟨701, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨709, [(769, 0), (31489, 0)], .pair 5 769 31489⟩,
  ⟨719, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨739, [(12653057, 0), (112047233, 0)], .pair 3 12653057 112047233⟩,
  ⟨743, [(119297, 0), (59, 119297)], .pair 3 119297 59⟩,
  ⟨751, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨757, [(641, 0), (52360193, 0)], .pair 3 641 52360193⟩,
  ⟨761, [(7937, 0)], .square 3 7937⟩,
  ⟨769, [(45953, 0)], .square 3 45953⟩,
  ⟨787, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨797, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨809, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨821, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨823, [(383489, 0)], .square 3 383489⟩,
  ⟨829, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨839, [(259841, 0), (11, 259841)], .pair 3 259841 11⟩,
  ⟨853, [(366103553, 0), (61017259, 366103553), (5, 61017259)], .pair 3 366103553 5⟩,
  ⟨859, [(13697, 0)], .square 3 13697⟩,
  ⟨877, [(1409, 0), (4452737, 0)], .pair 3 1409 4452737⟩,
  ⟨881, [(67861249, 0)], .square 5 67861249⟩,
  ⟨887, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨929, [(37889, 0)], .square 3 37889⟩,
  ⟨937, [(8498177, 0)], .square 3 8498177⟩,
  ⟨941, [(3457, 0), (13, 3457)], .pair 7 3457 13⟩,
  ⟨947, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨967, [(257, 0), (5927681, 0)], .pair 3 257 5927681⟩,
  ⟨971, [(30409217, 0)], .square 3 30409217⟩,
  ⟨977, [(1109249, 0)], .square 3 1109249⟩,
  ⟨983, [(43649, 0)], .square 3 43649⟩,
  ⟨991, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨997, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1009, [(1012481, 0)], .square 3 1012481⟩,
  ⟨1013, [(171149057, 0)], .square 3 171149057⟩,
  ⟨1019, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1031, [(9601, 0), (4801, 9601)], .square 7 4801⟩,
  ⟨1039, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1049, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1051, [(522113, 0), (173, 522113)], .pair 3 522113 173⟩,
  ⟨1061, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1087, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1091, [(12127873, 0), (777584257, 0)], .pair 11 12127873 777584257⟩,
  ⟨1093, [(1409, 0), (5, 1409)], .pair 3 1409 5⟩,
  ⟨1097, [(13697, 0)], .square 3 13697⟩,
  ⟨1103, [(4376833, 0), (102126593, 0), (11, 4376833)], .pair 3 102126593 11⟩,
  ⟨1109, [(278987521, 0)], .square 11 278987521⟩,
  ⟨1117, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1123, [(7937, 0)], .square 3 7937⟩,
  ⟨1129, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1151, [(166657, 0), (8129921, 0), (23, 166657)], .pair 3 8129921 23⟩,
  ⟨1153, [(54724993, 0), (27362497, 54724993), (41, 27362497), (113, 27362497)], .pair 3 41 113⟩,
  ⟨1163, [(16001, 0)], .square 3 16001⟩,
  ⟨1171, [(257, 0), (36353, 0)], .pair 3 257 36353⟩,
  ⟨1181, [(257, 0), (2484353, 0)], .pair 3 257 2484353⟩,
  ⟨1187, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1193, [(57601, 0), (83, 57601), (347, 57601)], .pair 3 83 347⟩,
  ⟨1201, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨1213, [(11393, 0)], .square 3 11393⟩,
  ⟨1223, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1229, [(13313, 0), (17921, 0)], .pair 3 13313 17921⟩,
  ⟨1231, [(1409, 0), (424178561, 0)], .pair 3 1409 424178561⟩,
  ⟨1249, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1259, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1277, [(449153, 0)], .square 3 449153⟩,
  ⟨1279, [(7937, 0)], .square 3 7937⟩,
  ⟨1283, [(108161, 0)], .square 3 108161⟩,
  ⟨1297, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1301, [(36097, 0), (18049, 36097)], .square 5 18049⟩,
  ⟨1303, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨1307, [(421127297, 0)], .square 3 421127297⟩,
  ⟨1321, [(658302209, 0)], .square 3 658302209⟩,
  ⟨1327, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1373, [(4481, 0)], .square 3 4481⟩,
  ⟨1381, [(6529, 0), (5, 6529), (653, 6529)], .pair 3 5 653⟩,
  ⟨1399, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1409, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1427, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1429, [(257, 0), (524801, 0)], .pair 3 257 524801⟩,
  ⟨1451, [(3232769, 0), (5, 3232769)], .pair 3 3232769 5⟩,
  ⟨1453, [(616321, 0)], .square 7 616321⟩,
  ⟨1459, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1481, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨1483, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1489, [(769, 0), (29820289, 0)], .pair 5 769 29820289⟩,
  ⟨1493, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1511, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1523, [(23247233, 0)], .square 3 23247233⟩,
  ⟨1531, [(13697, 0)], .square 3 13697⟩,
  ⟨1543, [(769, 0), (52609, 0)], .pair 5 769 52609⟩,
  ⟨1559, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1567, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1571, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1579, [(3072001, 0), (17, 3072001)], .square 3 17⟩,
  ⟨1583, [(1286657, 0)], .square 3 1286657⟩,
  ⟨1597, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1601, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1607, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1609, [(18049, 0)], .square 5 18049⟩,
  ⟨1613, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1619, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1621, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1627, [(769, 0), (70529, 0)], .pair 5 769 70529⟩,
  ⟨1637, [(255617, 0)], .square 3 255617⟩,
  ⟨1663, [(769, 0), (23297, 0)], .pair 11 769 23297⟩,
  ⟨1693, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1697, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1699, [(257, 0), (17921, 0)], .pair 3 257 17921⟩,
  ⟨1709, [(1450753, 0), (29, 1450753), (25013, 1450753)], .pair 3 29 25013⟩,
  ⟨1723, [(381697, 0), (29669377, 0)], .pair 29 381697 29669377⟩,
  ⟨1733, [(15361, 0), (7681, 15361), (23, 7681), (167, 7681)], .pair 3 23 167⟩,
  ⟨1741, [(257, 0), (2079617, 0)], .pair 3 257 2079617⟩,
  ⟨1747, [(257, 0), (9857, 0)], .pair 3 257 9857⟩,
  ⟨1753, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1777, [(19073, 0)], .square 17 19073⟩,
  ⟨1787, [(163531649, 0)], .square 5 163531649⟩,
  ⟨1789, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1801, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1811, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1823, [(769, 0), (4326401, 0), (5, 769)], .pair 3 4326401 5⟩,
  ⟨1847, [(3657217, 0), (1828609, 3657217), (5, 1828609), (173, 1828609)], .pair 3 5 173⟩,
  ⟨1861, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨1867, [(20353, 0), (10177, 20353), (727, 10177)], .pair 7 10177 727⟩,
  ⟨1871, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1873, [(234511873, 0), (117255937, 234511873), (58627969, 117255937), (5, 58627969), (173, 58627969)], .pair 3 5 173⟩,
  ⟨1877, [(742913, 0)], .square 3 742913⟩,
  ⟨1879, [(19073, 0)], .square 17 19073⟩,
  ⟨1901, [(103681, 0), (47, 103681), (1103, 103681)], .pair 3 47 1103⟩,
  ⟨1907, [(947479297, 0), (10079567, 947479297)], .square 3 10079567⟩,
  ⟨1913, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1933, [(134401, 0), (17, 134401)], .square 3 17⟩,
  ⟨1973, [(9857, 0), (38273, 0)], .pair 3 9857 38273⟩,
  ⟨1987, [(769, 0), (2689, 0)], .pair 5 769 2689⟩,
  ⟨1993, [(1804801, 0), (902401, 1804801), (451201, 902401), (225601, 451201), (13, 225601), (8677, 225601), (4339, 8677)], .pair 7 13 4339⟩,
  ⟨1997, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1999, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨2003, [(964097, 0)], .square 3 964097⟩,
  ⟨2011, [(68993, 0)], .square 3 68993⟩,
  ⟨2017, [(15644417, 0), (2607403, 15644417), (71, 2607403)], .square 3 71⟩,
  ⟨2027, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨2039, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨2053, [(14081, 0), (2347, 14081), (587, 2347)], .pair 3 14081 587⟩,
  ⟨2063, [(35969, 0), (117889, 0)], .pair 5 35969 117889⟩,
  ⟨2069, [(257, 0), (41729, 0)], .pair 3 257 41729⟩,
  ⟨2081, [(257, 0), (885456769, 0), (43, 257)], .pair 11 885456769 43⟩,
  ⟨2083, [(312741761, 0), (149, 312741761)], .pair 3 312741761 149⟩,
  ⟨2087, [(257, 0), (85889, 0)], .pair 3 257 85889⟩,
  ⟨2089, [(4481, 0)], .square 3 4481⟩,
  ⟨2099, [(3457, 0), (13, 3457)], .pair 7 3457 13⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates64_checked :
    certificates64.all (checkCertificate primeBank 64) = true := by decide

/-- Excluded values of the repeated prime for e = 64 modulo 128. -/
def excludedPrimes64 : List ℕ := certificates64.map Certificate.z

set_option maxRecDepth 8192 in
theorem excludedPrimes64_count : excludedPrimes64.length = 245 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem excludedPrimes64_nodup : excludedPrimes64.Nodup := by decide

theorem excludes64_of_mem {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 64 n a z e P) (hz : z ∈ excludedPrimes64) : False := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
  exact false_of_checked_certificate primeBank_sound h
    ((List.all_eq_true.mp certificates64_checked) c hc)

/-- Remaining primes in [7, 2100) for e = 64 modulo 128. -/
def remainingPrimes64 : List ℕ := [
  11, 23, 37, 127, 211, 251, 263, 269, 353, 389, 419, 421,
  443, 463, 487, 499, 521, 547, 587, 641, 643, 659, 661, 677,
  727, 733, 773, 811, 827, 857, 863, 883, 907, 911, 919, 953,
  1021, 1033, 1063, 1069, 1217, 1237, 1289, 1291, 1319, 1361, 1367, 1423,
  1433, 1439, 1447, 1471, 1487, 1499, 1549, 1553, 1657, 1667, 1669, 1721,
  1759, 1783, 1831, 1889, 1931, 1949, 1951, 1979, 2029
]

set_option maxRecDepth 8192 in
theorem remainingPrimes64_count : remainingPrimes64.length = 69 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem coverage64_checked :
    (List.range' 7 2093).all (candidateCovered excludedPrimes64 remainingPrimes64) = true := by decide

theorem mem_remaining64_of_balance {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 64 n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100) :
    z ∈ remainingPrimes64 :=
  mem_of_coverage coverage64_checked hp hlo hhi (fun hz => excludes64_of_mem h hz)

end Erdos1052Exponent32
