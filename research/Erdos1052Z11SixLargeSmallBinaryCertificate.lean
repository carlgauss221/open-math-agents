import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearExactTenSeedFifthTable
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11FarShortElevenSlices
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11SixLargeSmallBinaryCertificate

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_late_prime_catalog_lengths)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_of_slices)

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 60000

/-- The product of all retained binary half-indices. The literal lets every
row compute its gcd without multiplying the catalog again. -/
private def indexProduct : ℕ :=
  0x2e59306e2cabca76f63bfee36e8f80102a0e0b3c0caa92a45a2f6e1edf7ee1c28f9fde67b1cbbba9dadba2feef4679a2cbdb8c9c283e3401522d0cc677cb250c682ea02a64c268fccd4c998b1f0d7f89a4b9abc134530887a147826aafa6896ba933c490b24cdf94257cfcaef00e5371c556f064e1aef398671c1648d5e46bf42d5870d5d99de73514e65222b6bd0f710f13f0843a460ada56029cd703a17d679a0d8a89c58ff6ba35b0fc1c30fd75d02a3dfbae57ba9518d57c39491097bd38a02cb1d7623a01c162caa1242967ad4933a28275fee3efccd09be26dc07494182a9e2a019dee79c9d3e46aa89198accb006e4caaf0f38f01aed6b9163d2faaca32fb5f6361387704a960fb68d309143e35392b5650651f9033a83c811f9bebaadf412cb5f575edee79f3d7dff85239b6453aa97db87274a308743e20ceb7139372a63b5600607005783a257fa744d10835ab2438f077d58a8bbd20361fd528c856c4f07a685393f6ffab2f74deb0487ee8c0a87f179b1553196f09ad568e4b67d8f2f4279823177eb679036d2085862bfecf3b1e142238d88f501502735b962c20ddb7e26bcdeffffb664dc6901b7108eedeae044f5806f3cfae7672cd6cc69bfd3e4c0c762fb8cd4e5dc8c338d24acad813c8a9466d39daadb340338e2be7f1925f08e428cf556a2c457bee2e26ee271cf65388b149607879ff1faa9b980872d4202c93a6f30414a1706a599bdef4756b1574e81bed33c6305da77e0db156740af4668e6a93390f26c8eaff323dab050cd968619b9655f5345f405b60f558c37ff1230b105d9dc7f29e971d80a39876c9fe355094ddfdfda41174a1b04dd355f87f95f63b75a91f5f3f2ff3d2629f98e3fdf5d7af9b220c76714baaf9719b021408761802d40c53b19b2174f569eb3824dffa2fc054a47e0968be1ee9a86d801d1133307cb1fea5a0bbbacf1b4c7350a6e6ebf4d62d145dfef16fbc888c6175b97c412e05a5a9139329e13925244ef2c5a19eb06a737200eabbb2f5b6efdf62c73f8fab3328aa58dd54fa63860408aafa1b1dfc33eec473d89a67b39b0d27f6af305c4f840cf0210776e4efecc0dacb73dc814e521d8795cdc3f692040933234085133f5b4afd40f10e98639158ef8132f94984eaeab209fb4fa4050ad2ad83d3fa785eb50219440549f1ce1d0a96a686f2f57b36953973f9ffa212c67009eb5b628716fbfd0a1ce53f20d55572d59fd9dae357e20500b6453b50088c6609524edf38467928154c7c44f082cd062472f47156b067547c1378108239a0bd7e24f304bb82ea6e1ce1cea8242f4f0a91d482757b16f258588f812f142464d0f4d881d4cec432e355091c6d05a9f359faf9d8df07a44a1ba1e870cc745673e28d9cc040563a68a4b7742d476e2ab9bb6eba53be94fc118d0cfc5c1eb7b167312aaed9ede2d703632ed9ec82bd0876ba1e8c3c93b1b79c97d8e69dd589d5a725ff1d4b8b6f2a8fbc196eca5ccfab404e31ca43764b7c49e7c3c05c61d75446a6b7dbfab925e71685ee3cbc91ea19a0ad38db2593e7e2976f3fbce77c155daff3cdc4d5f59da4c334a938d627063a3700036d533c5d7def376c0847461bb01e58b38b52e02456a3557ca73a97890c53480ef11a2f729a359e4873197705dd0d69466ca9738df1cad67176d11a216393d66d2c2643be3bd25bf678ed33cb1bf9a6ac1a6a1a90237807ecf35d36db5e64396f4e0b5b759cc121d93d977123bb9f9ba76c87b7ee4a4cd7e86f1d3298dea176257059dd17fa8bd70aa8aaf528f04dcf966feae198ce83e6cb16a90ccd96b418ca9231cc6c0dc34add06aa05d5728e2c3628726342665c58790ed0a83e87831ea4c24931e9072fe49c2474fd2fda894c7c2538a00fe751a71992496b10c3c3c996e6c0a9741b86416cf51e88d751240d5d4803aeeea64b1ced7cfb97cfbd518357e766c394fb3ab8ed9e2c6737d45cc9332de74b514ba73afa5ffb0e4ff860471babbb08c3390a1e48801cf1e2d0993210f395a7dc9bf82da48526bcfa4a0a5ef13c05e26d504dcfcb2e0ff96a2439caf9cf6e0aa646e424c892faaa75cdd29b0cbe32e2556e0350205a4fc5ffbe32fa3f462b55590b084b5a5263f16b09ec09c29c8662c06d7bad4e617b081c1978a25bedac38f2660c0b44b70a291a271a13b5acea46cba1b8f6d506d257500ba832ae38d4c88c361f0d1822fc20782a0a8d2ef99db40da330b76897505d2f9d20150217d686aade4552ba058db4e1c813686911127ac0ed754e1f3d7f2a5328028235196284824cffb2650d92a36493975ccef0065f83d2eacc2c1c880e278930a89b9

private theorem last_index_prime : Nat.Prime 6569 := by norm_num

private theorem index_product_eq : nearEighteenBinaryHalfIndices.prod = indexProduct := by
  decide +kernel

private theorem two_not_in_catalog : 2 ∉ nearEighteenBinaryHalfIndices := by
  decide +kernel

private def orderTarget (p : ℕ) : ℕ :=
  if p = 107835577906855462346497 then 6569 else 1

private def rowCheck (p : ℕ) : Bool :=
  decide (5 < p) &&
    if p % 4 = 1 then decide (Nat.gcd ((p-1)/4) indexProduct = orderTarget p) else true

private theorem far_rows_checked : farNinePrimeList.all rowCheck = true := by
  apply all_of_slices (size := 185) (parts := 4)
  · decide
  · exact far_late_prime_catalog_lengths.2.le.trans (by decide)
  · intro i hi
    interval_cases i <;> decide +kernel

private theorem near_rows_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (c :: beforeSixthList b c).all rowCheck = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private theorem last_pair_not_dvd :
    ¬ (107835577906855462346497 : ℕ) ∣ 2 ^ (2 * 6569) + 1 := by
  decide +kernel

private theorem binary_seed_not_dvd_of_row {p s : ℕ} (hp : p.Prime) (hs : s.Prime)
    (hsCat : s ∈ nearEighteenBinaryHalfIndices) (hCheck : rowCheck p = true) :
    ¬ p ∣ (2 : ℕ) ^ (2*s) + 1 := by
  intro hDvd
  unfold rowCheck at hCheck
  obtain ⟨hpLargeChecked,hGcdChecked⟩ := Bool.and_eq_true_iff.mp hCheck
  have hpLarge : 5 < p := of_decide_eq_true hpLargeChecked
  have hsOdd : Odd s := hs.odd_of_ne_two (fun hTwo => two_not_in_catalog (hTwo ▸ hsCat))
  have hOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hp hpLarge hs hsOdd hDvd
  have hpMod : p % 4 = 1 := by
    have hFour := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hOrder)
    omega
  rw [if_pos hpMod] at hGcdChecked
  have hGcd : Nat.gcd ((p-1)/4) indexProduct = orderTarget p := of_decide_eq_true hGcdChecked
  have hsIndexProduct : s ∣ indexProduct := index_product_eq ▸ List.dvd_prod hsCat
  have hsGcd : s ∣ Nat.gcd ((p-1)/4) indexProduct :=
    Nat.dvd_gcd (Nat.dvd_div_of_mul_dvd hOrder) hsIndexProduct
  rw [hGcd, orderTarget] at hsGcd
  by_cases hpLast : p = 107835577906855462346497
  · rw [if_pos hpLast] at hsGcd
    have hsLast : s = 6569 :=
      (last_index_prime.eq_one_or_self_of_dvd s hsGcd).resolve_left hs.ne_one
    exact last_pair_not_dvd (hsLast ▸ hpLast ▸ hDvd)
  · rw [if_neg hpLast] at hsGcd
    exact hs.not_dvd_one hsGcd

/-- No prime in the distant prefix catalog divides the binary seed
at any retained prime half-index. -/
theorem far_six_large_small_binary_not_dvd {p s : ℕ} (hp : p.Prime) (hs : s.Prime)
    (hsCat : s ∈ nearEighteenBinaryHalfIndices) (hpFar : p ∈ farNinePrimeList) :
    ¬ p ∣ (2 : ℕ) ^ (2*s) + 1 :=
  binary_seed_not_dvd_of_row hp hs hsCat (List.all_eq_true.mp far_rows_checked p hpFar)

/-- The close prime and the first five possible exterior primes likewise
supply no divisor of the binary seed. -/
theorem near_six_large_small_binary_not_dvd {p s b c : ℕ} (hp : p.Prime) (hs : s.Prime)
    (hsCat : s ∈ nearEighteenBinaryHalfIndices) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpNear : p = c ∨ p ∈ beforeSixthList b c) :
    ¬ p ∣ (2 : ℕ) ^ (2*s) + 1 :=
  binary_seed_not_dvd_of_row hp hs hsCat
    (List.all_eq_true.mp (near_rows_checked hb hc) p (List.mem_cons.mpr hpNear))

#print axioms far_six_large_small_binary_not_dvd
#print axioms near_six_large_small_binary_not_dvd

end OMA.Erdos1052Z11SixLargeSmallBinaryCertificate
