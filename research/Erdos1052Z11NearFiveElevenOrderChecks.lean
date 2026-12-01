import Erdos1052Z11NearExactTenSeedFifthTable
import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11FarNinePrimeSeedExclusions
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11NearFiveElevenOrderChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)
open private oddBlock dvd_list_product_of_mem exists_dvd_of_prime_dvd_list_product
  from Erdos1052Z11FarNinePrimeSeedExclusions

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 50000

private def profileCatalog (b c : ℕ) : List ℕ := c :: beforeSixthList b c

private def nearCatalog : List ℕ :=
  profileCatalog 57541523965341613 25364273089539473407 ++
  profileCatalog 57541523965341613 40509232342592651263 ++
  profileCatalog 57541523968855453 25364273089539473407 ++
  profileCatalog 57541523968855453 40509232342592651263

private theorem near_catalog_mem {b c p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p = c ∨ p ∈ beforeSixthTable b c) : p ∈ nearCatalog := by
  have hProfile : p ∈ profileCatalog b c :=
    List.mem_cons.mpr (hp.imp id List.mem_toFinset.mp)
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [nearCatalog, hProfile]

private def orderInputs : List ℕ :=
  nearCatalog.filter (fun p => decide ((p - 1) % 4 = 0))

private def orderIndexProduct : ℕ := (orderInputs.map fun p => (p - 1) / 4).prod

private def orderIndexProductValue : ℕ :=
  0x67d1faf8c72b84376646baba07bad39500ecd49ec11927091f6c029656f7dea9dea606e5e0952ec1edd8956e183871c05e1ae11b60b5e2a5e99fcbcec47450d32131a97098d04f25d5e55a8ff236cd1893995ab18be8687c9b68f2c8b268f958b66c9e8a504521448433975ed64d4f81d68c3b1884026fa68d82527f3ba62ca8f60ca55fb0fb6254061ecdb9929dd676e72bd678ee1a9724621c2c17dcef8692132873970929eae3f57a2afdeda3c04ba8694e7d59373786aa0547fe4630933c9458b377b6c2a3dd77bc5b83697b4350db6306f3ade97cba5495af51c8e2c9365de5dd47eabca7fb157f6082f66bb85692b3d7774b0229211f7f72b6894928e38cbb3b39a71f752a58c3905b2528ebe402d43927ed035f765bf0d672456d88da63459c5f6dedb2a0447cbda0b0ee6ef39a263c5b6811fafacda993ac2dacaa97585115682fd9005b8f4817362b4ca964b7c4bd0e37c88316379477590ccab625fe2588f4741f33e2aaf7c4b9ba53205a11d2dbb6d37dbec45d9740ce2c93c26eb54b00a5cb6640aca0826aa6a3823efa5f7548bd6afe12bda8627f4d1b225631804d8fb4283498571393c74b0e01d589fccce0492f84bf0375c723325eb883de9bafe7dd1cb65581571c75a052cb0300c1710ad108c51d9ad7ab8d8e14d83e562c8b6f99bdbd8c2ba7ebf699665c03eb71c6c8300907c45d934c42cb3971fe53b32c8148ecbc2765dc98477ed9a39982c8f8e2272eb9b7c57de48221509e3d0be08613b7718ce9e0f79a5f54f7c59657279e9890ebc856f6b7bb0c5c1a3d0cb4aa7acd65577fa71d4e3c2d700fa6edd42e67d2f1aa3102c5f249c89dfefc321df028f8be2580a4ed912bfad9db9e4535d159dab6eb2bd7a91a21d7de4d2a8bd58770311ffb201a2b2cc59e4dfe584b0eefca9c615061ce8739aed5efae5f653ca4cd860f43189d781fa250b253571aa959cea2ba24bdd3936d34e54a650e23ca9c9d074360b80eb72fb2766576fc87c43d3ff22d578a26bb83da413e0531313527cdb9caa710693b6cf1a854af271bc400e0cffe6903041b0872c61f83e0c295fe8b85f19838dca6645e4fea980ad1cd33019f544914265a55c72f26c5f38f53078fbf41b32f38f1e208bcf3030373b5dee260ecd8a1eb0625af655aede9c7c75d941aa182261066e2fde5066fa7ff7f193b32276f9060009c752680a581d587b6a50e43581da77aaa9740e585033f202384280dfc098d44a96da21803b46f4262268cf604ca16e93ac3c19476ba47d50eec41d6f877dcacb604de4b78430121d1b1ab2394882f231f232c3d0a5eab54c1646d3e6dc383dccfd2894db4a9bdb8760a4f5177e1bd36995b48af4250b6e634130300efb7f24951653a4e641cd40763244c3221b43575031ced1009226ea1b6e62a02be861d012d31172944c6aa8697e1028d8f6224072e80ae6760dc62eb01958f27cc1c1aeb3ef60dacc58225cc44d8564f325f7166335a77521cfb0a3d2fb1c82f0947243adf912d2c10fff603f2b050a160b9dc0e4530f473abe69912c520de74a6bf3e39a924c84d0d0a3c279b24a74806955fd38ba846d77c9dcb48ee613deaa8c56204da6913718e1742b7cf7e0344dc86f2fd730338b0287626ba769da2d3d504185de902ac92f90c75388b01ead71f1b8b126636f34d5eda7b767c0df16275e8dea45a116f56e27c00e6e376db20d60125aa2f305c2a4c1af3f9a2ebc1f6315b090493c93eb12fd0d1eb62802d9b53340b38e8e2262dcc5f6f8c705567ba517fa3ee86c378e9413622404d53a8e03909193af5a7d4a0a658e996d3b2d78e927d2e4896bf1bd6f13e0e762895889279fb6072cc420090febbced1cd34334e09f4bf3c14ec25629be1e0f19289543e91000000000000000000000000000000000000000000000000

private theorem order_index_product_eq : orderIndexProduct = orderIndexProductValue := by
  rfl

private def orderFactorPowers : List (ℕ × ℕ) := [
  (3, 216), (5, 82), (7, 34), (11, 40), (13, 18), (19, 4), (31, 8),
  (37, 10), (41, 4), (47, 10), (89, 4), (97, 4), (101, 8), (127, 4),
  (131, 4), (137, 2), (139, 4), (149, 4), (163, 4), (173, 4), (181, 4),
  (199, 4), (251, 4), (269, 4), (317, 4), (439, 4), (491, 4), (569, 2),
  (691, 4), (823, 2), (827, 4), (1033, 2), (1153, 4), (1787, 4), (2617, 4),
  (2671, 4), (3023, 4), (4139, 4), (4679, 4), (5059, 4), (5077, 2), (6569, 2),
  (7193, 4), (14081, 4)
]

private def orderFactorProduct : ℕ := (orderFactorPowers.map fun (q, e) => q ^ e).prod

private def blockGcdCheck (b : ℕ) : Bool :=
  decide (Nat.gcd orderIndexProductValue (oddBlock b).prod ∣ orderFactorProduct)

private theorem block_gcd_page_0 :
    (List.range' 0 5).all blockGcdCheck = true := by
  decide +kernel

private theorem block_gcd_page_1 :
    (List.range' 5 5).all blockGcdCheck = true := by
  decide +kernel

private theorem block_gcd_page_2 :
    (List.range' 10 5).all blockGcdCheck = true := by
  decide +kernel

private theorem block_gcd_page_3 :
    (List.range' 15 5).all blockGcdCheck = true := by
  decide +kernel

private theorem block_gcd_page_4 :
    (List.range' 20 5).all blockGcdCheck = true := by
  decide +kernel

private theorem block_gcd_page_5 :
    (List.range' 25 5).all blockGcdCheck = true := by
  decide +kernel

private theorem block_gcd_page_6 :
    (List.range' 30 5).all blockGcdCheck = true := by
  decide +kernel

private theorem block_gcd_page_7 :
    (List.range' 35 5).all blockGcdCheck = true := by
  decide +kernel

private theorem block_gcd_page_8 :
    (List.range' 40 5).all blockGcdCheck = true := by
  decide +kernel

private theorem block_gcd_dvd_of_lt {b : ℕ} (hb : b < 45) :
    Nat.gcd orderIndexProductValue (oddBlock b).prod ∣ orderFactorProduct := by
  apply of_decide_eq_true
  change blockGcdCheck b = true
  by_cases h : b < 5
  · exact List.all_eq_true.mp block_gcd_page_0 b (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 10
  · exact List.all_eq_true.mp block_gcd_page_1 b (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 15
  · exact List.all_eq_true.mp block_gcd_page_2 b (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 20
  · exact List.all_eq_true.mp block_gcd_page_3 b (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 25
  · exact List.all_eq_true.mp block_gcd_page_4 b (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 30
  · exact List.all_eq_true.mp block_gcd_page_5 b (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 35
  · exact List.all_eq_true.mp block_gcd_page_6 b (List.mem_range'_1.mpr (by omega))
  by_cases h : b < 40
  · exact List.all_eq_true.mp block_gcd_page_7 b (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp block_gcd_page_8 b (List.mem_range'_1.mpr (by omega))

private theorem order_factor_prime {q : ℕ} (hq : q ∈ orderFactorPowers.map Prod.fst) : q.Prime := by
  simp only [orderFactorPowers, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num1

private theorem dvd_some_odd_block {t : ℕ} (hOdd : t % 2 = 1) (hHi : t ≤ 22891) :
    ∃ b < 45, t ∣ (oddBlock b).prod := by
  let j := t / 2
  let b := j / 256
  have hb : b < 45 := by dsimp [b, j]; omega
  have hj : j ∈ List.range' (b * 256) 256 :=
    List.mem_range'_1.mpr (by dsimp [b]; omega)
  have hMem : t ∈ oddBlock b :=
    List.mem_map.mpr ⟨j, hj, by dsimp [j]; omega⟩
  exact ⟨b, hb, dvd_list_product_of_mem hMem⟩

private def orderIndices : List ℕ :=
  (orderFactorPowers.map Prod.fst).filter (fun t => decide (191 ≤ t ∧ t ≤ 22891))

private theorem order_index_mem {p t : ℕ} (hp : p ∈ orderInputs) (ht : t.Prime)
    (htLo : 191 ≤ t) (htHi : t ≤ 22891) (hOrder : 4 * t ∣ p - 1) :
    t ∈ orderIndices := by
  have h4 : 4 ∣ p - 1 := (dvd_mul_right 4 t).trans hOrder
  have htDvd : t ∣ (p - 1) / 4 :=
    (Nat.dvd_div_iff_mul_dvd h4).mpr (by simpa [mul_comm] using hOrder)
  have hpProd : (p - 1) / 4 ∣ orderIndexProduct :=
    dvd_list_product_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [order_index_product_eq] at hpProd
  have htOdd : t % 2 = 1 := ht.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨b, hb, hbDvd⟩ := dvd_some_odd_block htOdd htHi
  have hBlock : Nat.gcd orderIndexProductValue (oddBlock b).prod ∣ orderFactorProduct :=
    block_gcd_dvd_of_lt hb
  have htProd := (Nat.dvd_gcd (htDvd.trans hpProd) hbDvd).trans hBlock
  obtain ⟨x, hx, hxDvd⟩ := exists_dvd_of_prime_dvd_list_product ht htProd
  obtain ⟨⟨q, e⟩, hqMem, rfl⟩ := List.mem_map.mp hx
  have hqPrime : q.Prime := order_factor_prime (List.mem_map.mpr ⟨(q, e), hqMem, rfl⟩)
  have hEq : t = q := (Nat.prime_dvd_prime_iff_eq ht hqPrime).mp (ht.dvd_of_dvd_pow hxDvd)
  exact List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨(q, e), hqMem, hEq.symm⟩, decide_eq_true ⟨htLo, htHi⟩⟩

private def orderResidueCheck (p t : ℕ) : Bool :=
  if 4 * t ∣ p - 1 then decide ((1 + 11 ^ (2 * t)) % p ≠ 0) else true

private theorem residues_checked :
    orderInputs.all (fun p => orderIndices.all (orderResidueCheck p)) = true := by
  decide +kernel

private theorem floors_checked : nearCatalog.all (fun p => decide ((122 : ℕ) < p)) = true := by
  decide +kernel

theorem near_five_catalog_gt_122 {b c p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p = c ∨ p ∈ beforeSixthTable b c) : 122 < p :=
  of_decide_eq_true (List.all_eq_true.mp floors_checked p (near_catalog_mem hb hc hp))

theorem near_five_catalog_eleven_not_dvd {b c p t : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p = c ∨ p ∈ beforeSixthTable b c) (ht : t.Prime) (htLo : 191 ≤ t) (htHi : t ≤ 22891)
    (hOrder : 4 * t ∣ p - 1) : ¬ p ∣ 1 + 11 ^ (2 * t) := by
  have h4 : 4 ∣ p - 1 := (dvd_mul_right 4 t).trans hOrder
  have hpInput : p ∈ orderInputs :=
    List.mem_filter.mpr ⟨near_catalog_mem hb hc hp, decide_eq_true (Nat.dvd_iff_mod_eq_zero.mp h4)⟩
  have htInput := order_index_mem hpInput ht htLo htHi hOrder
  have hCheck := List.all_eq_true.mp (List.all_eq_true.mp residues_checked p hpInput) t htInput
  rw [orderResidueCheck, if_pos hOrder] at hCheck
  exact fun hDvd => (of_decide_eq_true hCheck) (Nat.dvd_iff_mod_eq_zero.mp hDvd)

#print axioms near_five_catalog_gt_122
#print axioms near_five_catalog_eleven_not_dvd

end OMA.Erdos1052Z11NearFiveElevenOrderChecks
