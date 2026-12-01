import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11FarNineSeedOrderFactors
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNinePrimeSeedExclusions

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarNineSeedOrderFactors (orderFactorPowers prime_of_order_factor_mem)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 256

private def orderInputs : List ℕ :=
  farNinePrimeList.filter fun p => decide ((p - 1) % 4 = 0)

private def orderIndexProduct : ℕ :=
  (orderInputs.map fun p => (p - 1) / 4).prod

/-- Consecutive blocks keep the kernel computation of the odd covering product small. -/
private def oddBlock (b : ℕ) : List ℕ :=
  (List.range' (b * 256) 256).map fun j => 2 * j + 1

private def orderFactorProduct : ℕ :=
  (orderFactorPowers.map fun (p, e) => p ^ e).prod

private def orderIndexProductValue : ℕ :=
  0xe548ea07de04b494e957653b932d5be1d9143dab1ac4b70f3c399cbd8bb22d3aaf3f1eed8d183ff20f3dd1bdec9470d725de3d7c7b2dd111ac5f21666ddb733e13fd13d670b4265ba0a6a31db984bc3e54096fcb77fe4d0a481cf5268cf6f281024aea019596a0c27c0244d49360cc61bcee35f884456be87efb8953e06423dadeb26af559f46f4f4e8a022cc24d38f3556b7373f4f092a38dd7edb80a6a9ecf332c1c5cad7411f023373e179fdfd18ef98912be23dd2e27364ce58ff2e963797c9ea031bdc984deb046134e8381ec51d697bfecb5256a59613758bcd76e617a96b1016cae4c70ac4928f512f296c344b604fc70b94ece16a1fbed1a736772b06e785f13391178c63d7a2e8c57b0ad2cc212ae0ade39454062f7d356baa245ff8a274aa5d815141b3da69c0089a273e899d63059238d1284b5f3c5a8c95203d8d226b6ece5bb2c7c041d04253e38dedf8b810171fde3ae8a072bfeda309761a6bae3f547110c3c894c532872feefb73e746242925888f7f34c7fbcf23da3ba7fc0994af5487ae7048e1d4db8a57a43db48e100358cd4bfa9efc67346bb0866c4b18e66046b00d0165a4d1b6aee8658f270a8d4fcb1ccec839184cb99f3b1e0ee717b72703c7319e30189744fcba8904799404ba9820f1803d76984b103dfab52853f4101665b76d3e0d4fc078dd71bedb48a9ddb019f5db54b24b14198a110a70e7ff8ff12b8a24866295e6043a91b1f9d3e12a0b04f8f864579e29736e1bcbcf9f6c85bb2a031e0d6fccf0eedf825e30ae2e3423f3aaa719247ab1849e968333a1102217da3d1467c7151e64f0625b0d4d896d2efec16487f6c798a1ffe30b4a966dd448a1915eb4f6c2ede211e29920e86f7f2b8065978e4f8c2ebba8a770497b4b05871ee04cb12fa2971db4997fe2f1ba3ccccce8192183797c000000000000000

private theorem order_index_product_eq : orderIndexProduct = orderIndexProductValue := by
  rfl

private def blockGcdCheck (b : ℕ) : Bool :=
  decide (Nat.gcd orderIndexProductValue (oddBlock b).prod ∣ orderFactorProduct)

private theorem order_gcd_page_0 :
    ((List.range' 0 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_1 :
    ((List.range' 8 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_2 :
    ((List.range' 16 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_3 :
    ((List.range' 24 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_4 :
    ((List.range' 32 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_5 :
    ((List.range' 40 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_6 :
    ((List.range' 48 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_7 :
    ((List.range' 56 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_8 :
    ((List.range' 64 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_9 :
    ((List.range' 72 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_10 :
    ((List.range' 80 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_11 :
    ((List.range' 88 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_12 :
    ((List.range' 96 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_13 :
    ((List.range' 104 8).all blockGcdCheck) = true := by
  decide +kernel

private theorem order_gcd_page_14 :
    ((List.range' 112 4).all blockGcdCheck) = true := by
  decide +kernel

private theorem block_gcd_dvd_factor_product {b : ℕ} (hb : b < 116) :
    Nat.gcd orderIndexProduct (oddBlock b).prod ∣ orderFactorProduct := by
  rw [order_index_product_eq]
  apply of_decide_eq_true
  change blockGcdCheck b = true
  by_cases h : b < 8
  · exact List.all_eq_true.mp order_gcd_page_0 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 16
  · exact List.all_eq_true.mp order_gcd_page_1 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 24
  · exact List.all_eq_true.mp order_gcd_page_2 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 32
  · exact List.all_eq_true.mp order_gcd_page_3 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 40
  · exact List.all_eq_true.mp order_gcd_page_4 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 48
  · exact List.all_eq_true.mp order_gcd_page_5 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 56
  · exact List.all_eq_true.mp order_gcd_page_6 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 64
  · exact List.all_eq_true.mp order_gcd_page_7 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 72
  · exact List.all_eq_true.mp order_gcd_page_8 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 80
  · exact List.all_eq_true.mp order_gcd_page_9 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 88
  · exact List.all_eq_true.mp order_gcd_page_10 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 96
  · exact List.all_eq_true.mp order_gcd_page_11 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 104
  · exact List.all_eq_true.mp order_gcd_page_12 b
     (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 112
  · exact List.all_eq_true.mp order_gcd_page_13 b
     (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp order_gcd_page_14 b
    (List.mem_range'_1.mpr (by omega))

private theorem dvd_list_product_of_mem {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) :
    a ∣ xs.prod := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
      rw [List.prod_cons]
      rcases List.mem_cons.mp ha with rfl | h
      · exact dvd_mul_right _ _
      · exact (ih h).trans (dvd_mul_left _ _)

private theorem exists_dvd_of_prime_dvd_list_product {s : ℕ} (hs : s.Prime)
    {xs : List ℕ} (h : s ∣ xs.prod) : ∃ x ∈ xs, s ∣ x := by
  induction xs with
  | nil => exact (hs.ne_one (Nat.dvd_one.mp (by simpa using h))).elim
  | cons x xs ih =>
      rw [List.prod_cons, hs.dvd_mul] at h
      rcases h with hx | hxs
      · exact ⟨x, List.mem_cons_self, hx⟩
      · obtain ⟨y, hy, hd⟩ := ih hxs
        exact ⟨y, List.mem_cons_of_mem x hy, hd⟩

private theorem dvd_some_odd_block {s : ℕ} (hs : s % 2 = 1) (hHi : s < 59244) :
    ∃ b < 116, s ∣ (oddBlock b).prod := by
  let j := s / 2
  let b := j / 256
  have hb : b < 116 := by dsimp [b, j]; omega
  have hj : j ∈ List.range' (b * 256) 256 :=
    List.mem_range'_1.mpr (by dsimp [b]; omega)
  have hm : s ∈ oddBlock b :=
    List.mem_map.mpr ⟨j, hj, by dsimp [j]; omega⟩
  exact ⟨b, hb, dvd_list_product_of_mem hm⟩

private theorem mem_order_inputs {p s : ℕ} (hp : p ∈ farNinePrimeList)
    (hOrder : 4 * s ∣ p - 1) : p ∈ orderInputs := by
  have h4 : 4 ∣ p - 1 := (dvd_mul_right 4 s).trans hOrder
  exact List.mem_filter.mpr ⟨hp, decide_eq_true (Nat.dvd_iff_mod_eq_zero.mp h4)⟩

private theorem index_mem_factor_bases {p s : ℕ} (hp : p ∈ orderInputs) (hs : s.Prime)
    (hsLo : 3 ≤ s) (hsHi : s < 59244) (hOrder : 4 * s ∣ p - 1) :
    s ∈ orderFactorPowers.map Prod.fst := by
  have h4 : 4 ∣ p - 1 := (dvd_mul_right 4 s).trans hOrder
  have hd : s ∣ (p - 1) / 4 := (Nat.dvd_div_iff_mul_dvd h4).2 (by simpa [mul_comm] using hOrder)
  have hProd : (p - 1) / 4 ∣ orderIndexProduct :=
    dvd_list_product_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hOdd : s % 2 = 1 := hs.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨b, hb, hBlock⟩ := dvd_some_odd_block hOdd hsHi
  have hG := (Nat.dvd_gcd (hd.trans hProd) hBlock).trans (block_gcd_dvd_factor_product hb)
  obtain ⟨x, hx, hDx⟩ := exists_dvd_of_prime_dvd_list_product hs hG
  obtain ⟨⟨q, e⟩, hqe, rfl⟩ := List.mem_map.mp hx
  have hq : q.Prime := prime_of_order_factor_mem hqe
  have hEq : s = q := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hDx)
  exact List.mem_map.mpr ⟨(q, e), hqe, hEq.symm⟩

/-- All order-compatible pairs with a prime half-index in the specified subinterval. -/
def farNineOrderPairs (lower upper : ℕ) : List (ℕ × ℕ) :=
  orderInputs.flatMap fun p =>
    ((orderFactorPowers.map Prod.fst).filter fun s =>
      decide (lower ≤ s ∧ s < upper ∧ 4 * s ∣ p - 1)).map fun s => (p, s)

theorem mem_far_nine_order_pairs_iff {lower upper p s : ℕ}
    (hLower : 3 ≤ lower) (hUpper : upper ≤ 59244) :
    (p, s) ∈ farNineOrderPairs lower upper ↔
      p ∈ farNinePrimeList ∧ s.Prime ∧ lower ≤ s ∧ s < upper ∧ 4 * s ∣ p - 1 := by
  constructor
  · intro h
    obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, hEq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    obtain ⟨hBase, hChecks⟩ := List.mem_filter.mp ht
    obtain ⟨⟨v, k⟩, hFactor, rfl⟩ := List.mem_map.mp hBase
    have hPrime : v.Prime := prime_of_order_factor_mem hFactor
    exact ⟨(List.mem_filter.mp hq).1, hPrime, of_decide_eq_true hChecks⟩
  · rintro ⟨hp, hs, hsLo, hsHi, hOrder⟩
    have hpOrder := mem_order_inputs hp hOrder
    have hFactor := index_mem_factor_bases hpOrder hs (hLower.trans hsLo)
      (hsHi.trans_le hUpper) hOrder
    exact List.mem_flatMap.mpr ⟨p, hpOrder, List.mem_map.mpr
      ⟨s, List.mem_filter.mpr ⟨hFactor, decide_eq_true ⟨hsLo, hsHi, hOrder⟩⟩, rfl⟩⟩

def farNineBinaryOrderPairs : List (ℕ × ℕ) :=
  farNineOrderPairs 2503 52109

def farNineElevenOrderPairs : List (ℕ × ℕ) :=
  farNineOrderPairs 191 59244

theorem far_nine_order_pair_counts :
    farNineBinaryOrderPairs.length = 18 ∧ farNineElevenOrderPairs.length = 42 := by
  decide +kernel

private def seedCheck (base : ℕ) (row : ℕ × ℕ) : Bool :=
  decide ((squarePower row.1 base 17 (2 * row.2) + 1) % row.1 ≠ 0)

private theorem not_dvd_of_seed_check {base p s : ℕ} (hs : s < 65536)
    (hCheck : seedCheck base (p, s) = true) : ¬ p ∣ base ^ (2 * s) + 1 := by
  have hBits : 2 * s < (2 : ℕ) ^ 17 := by norm_num; omega
  have hMod : (squarePower p base 17 (2 * s) + 1) % p = (base ^ (2 * s) + 1) % p :=
    (squarePower_modEq p base 17 (2 * s) hBits).add (Nat.ModEq.refl 1)
  intro hd
  exact (of_decide_eq_true hCheck) (hMod.trans (Nat.dvd_iff_mod_eq_zero.mp hd))

private theorem binary_order_pairs_checked :
    farNineBinaryOrderPairs.all (seedCheck 2) = true := by
  decide +kernel

private theorem eleven_order_pairs_checked :
    farNineElevenOrderPairs.all (seedCheck 11) = true := by
  decide +kernel

theorem far_nine_binary_not_dvd (p : ℕ) (hp : p ∈ farNinePrimeList)
    (s : ℕ) (hs : s.Prime) (hsLo : 2503 ≤ s) (hsHi : s < 52109)
    (hOrder : 4 * s ∣ p - 1) : ¬ p ∣ (2 : ℕ) ^ (2 * s) + 1 := by
  have hMem : (p, s) ∈ farNineBinaryOrderPairs :=
    (mem_far_nine_order_pairs_iff (by decide) (by decide)).mpr ⟨hp, hs, hsLo, hsHi, hOrder⟩
  exact not_dvd_of_seed_check (hsHi.trans (by decide))
    (List.all_eq_true.mp binary_order_pairs_checked (p, s) hMem)

theorem far_nine_prime_eleven_not_dvd (p : ℕ) (hp : p ∈ farNinePrimeList)
    (t : ℕ) (ht : t.Prime) (htLo : 191 ≤ t) (htHi : t < 59244)
    (hOrder : 4 * t ∣ p - 1) : ¬ p ∣ (11 : ℕ) ^ (2 * t) + 1 := by
  have hMem : (p, t) ∈ farNineElevenOrderPairs :=
    (mem_far_nine_order_pairs_iff (by decide) (by decide)).mpr ⟨hp, ht, htLo, htHi, hOrder⟩
  exact not_dvd_of_seed_check (htHi.trans (by decide))
    (List.all_eq_true.mp eleven_order_pairs_checked (p, t) hMem)

#print axioms mem_far_nine_order_pairs_iff
#print axioms far_nine_order_pair_counts
#print axioms far_nine_binary_not_dvd
#print axioms far_nine_prime_eleven_not_dvd

end OMA.Erdos1052Z11FarNinePrimeSeedExclusions
