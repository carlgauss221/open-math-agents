import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenPrefixAt2362

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 9000

private def elevenQuotient2362 : ℕ :=
  0x12fc048ed432c14493ef92e06190f2a32598459a74f639c070213b50f90520ed97717306c140b3a3edc684468f6c2df2cdd4ae1d624ea62c290f94a712442a09739cb212722a48d5773ae4ef4d1a73f5f3cbcb76f883dbe12b939c78843e864de39ee5e814d64fc2c90223c2e068b3945a21d9076860b024490b7b759e82eeae75e154e06ab643d23fa2359846059e6f3d948d0dea526fe244ab65bf8d30697078864129dd8e2627f4f8e9b045fbf7a4496e3ab35e90a4d2ec96c62751f095ba6423a04e47e554aa360439df5bdc7ca00d6f251444c47ba56af902820ab8f2c605230a8d58264accc6f05ca22ee96564042dfff2ad2edcb7aacc5ab19b73e3410a3903a66b457899069f036e66210f7df1aac63a581ff5d0c84f0bcf6b95e26c982b8a9e39b8668c6dfef0be35c4b91ecb2fd60dd4d47debf47edd54211c2caae62fb7b5a291a0851596b4d0f121b56d95bb5c3b07885802aa075c8f67b299b1fe55546344b019ec1b819198b5218aba66d0f70c91d2b0543c1b0d64e3ca71d41f3a340a3a7da18bf5d0ae766049113ef798032934e8ed44aab387176159812cc3d623e298867be8bc4d4736dca7091a8f09311615943a386bf9ce24be86012c65ff85dcddd27c8144368407815789ba1c073d9ea78af1ec1ae6e739d458f7b5570b66bcb41cd20b349196649ca59196be94df470b6c9e4289d57905d4213eebabb2bc8c428052b62af1d5e826bf7bf50112a957afa569a2ce7987fc0108579622d9be0f531064038b299a19064c0ff8a3ed22f228dd6d797a90f9781778b12f19aeca97b7dad8fb54231886d3f955977f9dda324f7ec5b83383b8ef4b699df144bbc4f55223eb648cc20738240f4331a89d2aad3277608f7c0c5eb15dc1ac7f7ff52d27443a694246da6087b03d3c3e918a38d25072abe1877a0e3a3c833bc8e90947137403796b8cb21e2c76581c531609aa865c203040eb633a981d0af233eb29a33173557730d007c598628f605c4e824ab1c5a16667b00a8fe89b31d7323c79adf11e7573d789073897ff949aa0ceacb732abfcfd40df32e004930a12c2532b5a33c1225088c37d026dc09be734fd8b90fb6eb1dad5ec6f44f14dc27ca181254f62dd06fb1463c1bd6ee7feb0a68f694326159b25f251c3c67470a2c520a800febed2d9d3488982496318a4165297d1de648b1ab61387fd308cf703220136895bfc1c05ed1fac938c1f442dd3b2479eeacb938bf7e276a4579aa4f766732a78e7c9d96449cb31235ffc010ff6c83d28cbb9b25ed9a97cb72296ea6c0d6ea18d46d7a4a54cd28c8e137d7f57d49e12088a62858739ae5af3c0af8606d2182fea419c243a878da248b9912c1940cddc19c9acf44310e2ae3576b6013f92ad5d3224ba24b1f0a60b956176a1ecc408f039693eaeaa96e800f3c6b391

private theorem eleven_quotient_eq : elevenQuotient2362 = (1 + 11 ^ (2362 : ℕ)) / 122 := by
  decide +kernel

private def prefixSeedCell (p : ℕ) : Bool := decide (elevenQuotient2362 % p ≠ 0)

private theorem no_dvd_of_checked_cell {p : ℕ} (h : prefixSeedCell p = true) :
    ¬ p ∣ (1 + 11 ^ (2362 : ℕ)) / 122 := by
  have hMod : elevenQuotient2362 % p ≠ 0 := of_decide_eq_true h
  simpa only [eleven_quotient_eq, Nat.dvd_iff_mod_eq_zero] using hMod

private theorem far_prefix_checked : farNinePrimeList.all prefixSeedCell = true := by
  decide +kernel

/-- No divisor of the normalized eleven seed at exponent 2362 occurs in the far prefix. -/
theorem far_prefix_prime_not_dvd_eleven_at_2362 {p : ℕ} (hp : p ∈ farNinePrimeList) :
    ¬ p ∣ (1 + 11 ^ (2362 : ℕ)) / 122 :=
  no_dvd_of_checked_cell (List.all_eq_true.mp far_prefix_checked p hp)

private def prefixSeedTreeCheck : CoreTree → Bool
  | .leaf values => values.all prefixSeedCell
  | .branch _ _ left right => prefixSeedTreeCheck left && prefixSeedTreeCheck right

private theorem seed_cell_of_tree {tree : CoreTree} (hCheck : prefixSeedTreeCheck tree = true)
    {p : ℕ} (hp : p ∈ tree.toList) : prefixSeedCell p = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck p hp
  | branch size pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    rcases List.mem_append.mp hp with hMem | hMem
    · exact ihLeft hLeft hMem
    · exact ihRight hRight hMem

private theorem checked_prefix_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixSeedTreeCheck left = true) (hRight : prefixSeedTreeCheck right = true) :
    prefixSeedTreeCheck (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

private theorem near_part_1_checked : prefixSeedTreeCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

private theorem near_part_2_checked : prefixSeedTreeCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

private theorem near_part_3_checked : prefixSeedTreeCheck nearNinePrimeTreePart3 = true := by
  decide +kernel

private theorem near_part_4_checked : prefixSeedTreeCheck nearNinePrimeTreePart4 = true := by
  decide +kernel

private theorem near_part_5_checked : prefixSeedTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

private theorem near_part_6_checked : prefixSeedTreeCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

private theorem near_part_7_checked : prefixSeedTreeCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

private theorem near_part_8_checked : prefixSeedTreeCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

private theorem near_tree_checked : prefixSeedTreeCheck nearNinePrimeTree = true :=
  @checked_prefix_branch 7150 52976280099104918601852716301048997 _ _
    (@checked_prefix_branch 3575 155584290694644343131942246416383 _ _
      (@checked_prefix_branch 1787 555744822012244173745307767807 _ _
        near_part_1_checked
        near_part_2_checked)
      (@checked_prefix_branch 1788 3919552781254213051187031355534927 _ _
        near_part_3_checked
        near_part_4_checked))
    (@checked_prefix_branch 3575 2759365161742270170970266233944408063 _ _
      (@checked_prefix_branch 1787 439898402831351004766838391299663251 _ _
        near_part_5_checked
        near_part_6_checked)
      (@checked_prefix_branch 1788 12820296468332833691689467445196020543 _ _
        near_part_7_checked
        near_part_8_checked))

private theorem close_primes_checked : ∀ p ∈ closePrimes, prefixSeedCell p = true := by
  decide +kernel

private theorem seed_cell_of_catalog {p : ℕ} (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) :
    prefixSeedCell p = true :=
  hCat.elim (close_primes_checked p) (seed_cell_of_tree near_tree_checked)

/-- No divisor of the normalized eleven seed at exponent 2362 occurs in the close prefix. -/
theorem near_prefix_prime_not_dvd_eleven_at_2362 {p : ℕ}
    (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) : ¬ p ∣ (1 + 11 ^ (2362 : ℕ)) / 122 :=
  no_dvd_of_checked_cell (seed_cell_of_catalog hp)

/-- The normalized eleven seed is composite at exponent 2362. -/
theorem eleven_seed_composite_at_2362 :
    let Y := (1 + 11 ^ (2362 : ℕ)) / 122
    1 < Y ∧ ¬ Y.Prime := by
  have hLo : 2 < elevenQuotient2362 := by decide +kernel
  have hFermat : FermatCheck elevenQuotient2362 2 8165 := by
    unfold FermatCheck
    decide +kernel
  simpa only [eleven_quotient_eq] using And.intro ((by decide : (1 : ℕ) ≤ 2).trans_lt hLo)
    (not_prime_of_fermat_check (by decide) hLo hFermat)

end OMA.Erdos1052Z11ElevenPrefixAt2362
