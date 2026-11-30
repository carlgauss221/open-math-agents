import Erdos1052Z11NearFourSieveData
import Erdos1052Z11NearFourBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourSieve

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (nearProducts firstCut belowSeededCut first_cut_valid)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private free from Erdos1052Z11Core45FarSieveData
open private smallDivisors from Erdos1052Z11Core46SieveTable

set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1024

theorem q_cut_valid {b c p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearFirst b c) :
    belowSeededCut (extendProducts (nearProducts b c) p) 2 (qCut b c p) ∧
      qCut b c p ≤ 4500000000000000000000 := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ p ∈ nearFirst b c,
      belowSeededCut (extendProducts (nearProducts b c) p) 2 (qCut b c p) ∧
        qCut b c p ≤ 4500000000000000000000 := by decide +kernel
  exact hCheck b hb c hc p hp

private def mulChoices (support : Finset ℕ) : Finset ℕ :=
  insert 1 (support ∪
    (((support ×ˢ support).filter fun rs => rs.1 ≠ rs.2).image fun rs => rs.1 * rs.2))

private def multipliers (support : Finset ℕ) (hi : ℕ) : Finset ℕ :=
  (mulChoices support).filter fun d => 0 < d ∧ 2 * d ≤ hi

private theorem prod_mem_mulChoices {F support : Finset ℕ}
    (hF : F ⊆ support) (hCard : F.card ≤ 2) :
    (∏ c ∈ F, c) ∈ mulChoices support := by
  have hForms : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
  rcases hForms with hEmpty | hOne | hTwo
  · rw [Finset.card_eq_zero.mp hEmpty, Finset.prod_empty]
    exact Finset.mem_insert_self _ _
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hF (Finset.mem_singleton_self _)))
  · obtain ⟨c, d, hNe, rfl⟩ := Finset.card_eq_two.mp hTwo
    have hc := hF (Finset.mem_insert_self c {d})
    have hd := hF (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    have hNot : c ∉ ({d} : Finset ℕ) := by simpa using hNe
    rw [Finset.prod_insert hNot, Finset.prod_singleton]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(c, d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hd⟩, hNe⟩, rfl⟩))

private def extraWitness : ℕ → ℕ
  | 42852742213896716287 => 197
  | 47954191611475263487 => 20849
  | 49774569534354317311 => 113
  | 50728546202701266943 => 139
  | 51085964955279121471 => 1447
  | 51455668387592047567 => 677
  | 52654090774858563583 => 54690779051
  | 55700194471064895487 => 43997
  | 65937202113627029503 => 107
  | 69751751028710047711 => 834947
  | 79174461951756959743 => 298411
  | 80385479231966019583 => 499
  | 81018233914772729167 => 1054927
  | 81018465743200992511 => 491
  | 81018465745236918271 => 173
  | 81018465748148479231 => 3779131177
  | 81018465748189705471 => 1625227469
  | 85035878851719701137 => 677
  | 85705230584069576611 => 11539027
  | 90663652906237165567 => 1283
  | 90663652942873100287 => 11617
  | 90663652948409581567 => 173
  | 94105045525888631167 => 1291
  | 94105046760595785727 => 233
  | 98771376158045649871 => 251
  | 99549129081299782111 => 353
  | 99549130387436145151 => 1361
  | 101457092358157893631 => 3313
  | 108082702715301281791 => 127
  | 108864885183665819647 => 101
  | 110530033943953276927 => 197
  | 111400388935270306873 => 10075843741
  | 111400390399700762623 => 359
  | 117844703871738105601 => 24859
  | 117845040928580344543 => 757
  | 117845041029105098497 => 194119043
  | 123688551064662966271 => 12043
  | 124662166083737452543 => 293
  | 131874404288662863871 => 257
  | 147573952589676412927 => 193707721
  | 148613716233539262463 => 2297
  | 153175516211752443727 => 25471
  | 153175536795739376467 => 1571
  | 153175536799588548607 => 293
  | 153175536805171161907 => 17239
  | 162036931420925090461 => 8059
  | 162036931486401982207 => 2111
  | 162036931496296955647 => 259531
  | 171145350675183239167 => 433
  | 171410478365138997247 => 499
  | 171410968855586865151 => 101
  | 188210074638746461927 => 1013
  | 188210091044917778233 => 16871
  | 199098280749690257407 => 820231
  | 204343859821116485887 => 130523
  | 235690082162039250943 => 809
  | 235690082167961944063 => 16033
  | 244636361793658185163 => 19095647
  | 249324307153656950143 => 1371540601
  | 258788878582206619987 => 14011
  | 263748053863113949183 => 241
  | 283006176131756261623 => 149
  | 287334912459769163263 => 12071
  | 289597470217996058623 => 2239
  | 306351069590856925183 => 52453
  | 323571678620268311551 => 10449073
  | 324072935659090916671 => 170583211
  | 324073858589832559867 => 149
  | 324073862992593916927 => 149
  | 354400487567129575423 => 1191628483
  | 359821239460837720063 => 541
  | 376420182103554524671 => 52067
  | 383634630138052739071 => 15043521917
  | 395085499448455307227 => 439
  | 444911058102868928383 => 19296216829
  | 471378815486952422407 => 2348321
  | 471380116841715388933 => 47389
  | 517577757183276821503 => 229
  | 1095040434221887874467 => 109
  | 1116024822438280212721 => 2719
  | 1116024822889250488351 => 239
  | 1116028014947062513663 => 1627
  | 1123891229016140672383 => 6277
  | 1180588242467934961663 => 457
  | 1225404294365914990447 => 2647
  | 1266791391228111355903 => 34511
  | 1294286714481073246207 => 293
  | 1296291725628341842927 => 193
  | 1296295451367400723711 => 1091
  | 1296295451970375667711 => 100783169
  | 1345499989865120018401 => 151
  | 1360574061627515218207 => 1993259
  | 1371287612630444767807 => 102031
  | 1423338832202136409933 => 92353649
  | 1450614296247126720511 => 1709269
  | 1450618446499794649087 => 14081
  | 1450618447085969604607 => 631
  | 1534538520552210956287 => 653
  | 1580342018528730397951 => 229
  | 1623308833393410572287 => 69491
  | 1623313477730526298111 => 5976413
  | 1768480543103252430847 => 103
  | 1782406006827664799743 => 8362583
  | 1782406222964324909983 => 6990701
  | 1782406246350421835263 => 234803
  | 1782406246459266543103 => 401
  | 1782406246460173520383 => 9397
  | 1885520657412415029247 => 6114551
  | 1979016817034607460351 => 109
  | 2109990468618605821951 => 11399
  | 2232056031879473659903 => 263071
  | 2361176483836361441791 => 5209
  | 2361183241434822606847 => 228479
  | 2447010819565779106111 => 12299633
  | 2450801575921875057331 => 277
  | 2592583485178238323243 => 544239533
  | 2592590900428767579967 => 3331
  | 2680153687226417414143 => 1007119
  | 2742567653842223955967 => 51488761
  | 2742575501689389842431 => 107
  | 2878561678691673477631 => 7867
  | 2901236890419023839231 => 3407
  | 2901236894350583005183 => 193842277201
  | 3011361154709318408887 => 5743513
  | 3069068263134416863231 => 6673
  | 3269501757137863774207 => 821
  | 3364639876902946270903 => 15063661
  | 3564812446148153311231 => 211
  | 3771040931379492368053 => 99719
  | 3771041313068802105343 => 109
  | 3771041314822911033343 => 139
  | 3771041314824829927423 => 199
  | 3958022308201051031743 => 4363
  | 3989188914458511202303 => 587287
  | 3989200724326157778943 => 479
  | 4140622002988191121147 => 549180227
  | _ => 1

private def witness (x : ℕ) : ℕ :=
  match smallDivisors.find? (fun d => x % d == 0) with
  | some d => d
  | none => extraWitness x

private def cell (lo : ℕ) (allowed : Finset ℕ) (x : ℕ) : Bool :=
  if lo < x then
    let d := witness x
    decide ((2 ≤ d ∧ d < x ∧ d ∣ x) ∨ x ∈ allowed)
  else true

private def rowOK (lo hi : ℕ) (allowed : Finset ℕ) (d j : ℕ) : Bool :=
  let base := 11 ^ j * d
  (List.range ((hi / base).log2)).all fun i =>
    cell lo allowed (2 ^ (i + 1) * base - 1)

private def windowChecked (support : Finset ℕ) (lo hi : ℕ) (allowed : Finset ℕ) : Prop :=
  ∀ d ∈ multipliers support hi, ∀ j : Fin 21, rowOK lo hi allowed d j = true

private instance (support : Finset ℕ) (lo hi : ℕ) (allowed : Finset ℕ) :
    Decidable (windowChecked support lo hi allowed) := by
  unfold windowChecked
  infer_instance

private theorem window_cover {F support allowed : Finset ℕ} {lo hi x a j : ℕ}
    (hCheck : windowChecked support lo hi allowed)
    (hGlobal : hi ≤ 4500000000000000000000) (hx : x.Prime) (hxLo : lo < x) (hxHi : x < hi)
    (hF : F ⊆ support) (hCard : F.card ≤ 2) (ha : 1 ≤ a)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ c ∈ F, c) :
    x ∈ allowed := by
  let d := ∏ c ∈ F, c
  change x + 1 = 2 ^ a * 11 ^ j * d at hShape
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hShape)
  have hSucc : x + 1 ≤ hi := Nat.succ_le_of_lt hxHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * d ≤ hi := by
    calc
      _ ≤ 2 ^ a * d := Nat.mul_le_mul_right d hTwo
      _ ≤ 2 ^ a * 11 ^ j * d := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right _ (by positivity))
      _ ≤ _ := hShape ▸ hSucc
  have hd : d ∈ multipliers support hi := Finset.mem_filter.mpr
    ⟨prod_mem_mulChoices hF hCard, hdPos, hTwice⟩
  have hj : j < 21 := by
    by_contra! h
    have hJ : 11 ^ j ≤ x + 1 := by
      rw [hShape]
      exact (Nat.le_mul_of_pos_left (11 ^ j) (by positivity)).trans
        (Nat.le_mul_of_pos_right _ hdPos)
    exact (by decide +kernel : ¬ (11 : ℕ) ^ 21 ≤ 4500000000000000000000)
      ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h).trans (hJ.trans (hSucc.trans hGlobal)))
  let base := 11 ^ j * d
  have hBase : 0 < base := Nat.mul_pos (by positivity) hdPos
  have hPowerEq : (2 : ℕ) ^ a * base = x + 1 := by
    simpa only [base, Nat.mul_assoc] using hShape.symm
  have hA : (2 : ℕ) ^ a ≤ hi / base :=
    (Nat.le_div_iff_mul_le hBase).mpr (hPowerEq.le.trans hSucc)
  have hDivPos : 0 < hi / base := (by positivity : 0 < (2 : ℕ) ^ a).trans_le hA
  have hLog : a ≤ (hi / base).log2 := (Nat.le_log2 hDivPos.ne').mpr hA
  have hRow := hCheck d hd ⟨j, hj⟩
  change (List.range (hi / base).log2).all
    (fun i => cell lo allowed (2 ^ (i + 1) * base - 1)) = true at hRow
  have hAt := List.all_eq_true.mp hRow (a - 1) (List.mem_range.mpr (by omega))
  have hIndex : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hAt' : cell lo allowed x = true := by
    simpa only [hIndex, hPowerEq, Nat.add_sub_cancel] using hAt
  unfold cell at hAt'
  rw [if_pos hxLo] at hAt'
  rcases of_decide_eq_true hAt' with ⟨hWitnessLo, hWitnessHi, hDiv⟩ | hAllowed
  · rcases (Nat.dvd_prime hx).mp hDiv with hOne | hSame <;> omega
  · exact hAllowed

private def allowedQs (b c p : ℕ) : Finset ℕ :=
  ((nearFourPairs b c).filter fun pq => pq.1 = p).image Prod.snd

private theorem first_windows : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    windowChecked (insert c (free b)) (lowerThreshold (nearProducts b c)) (firstCut b c)
      (nearFirst b c) := by
  decide +kernel

private theorem second_windows {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ∀ p ∈ nearFirst b c,
      windowChecked (insert p (insert c (free b)))
        (max p (lowerThreshold (extendProducts (nearProducts b c) p))) (qCut b c p)
        (allowedQs b c p) := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

theorem near_first_cases {b c p a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p.Prime)
    (hpFloor : lowerThreshold (nearProducts b c) < p) (hpHi : p < firstCut b c)
    (hF : F ⊆ insert c (free b)) (hCard : F.card ≤ 2) (ha : 1 ≤ a)
    (hShape : p + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    p ∈ nearFirst b c :=
  window_cover (first_windows b hb c hc) ((first_cut_valid hb hc).2.trans (by decide))
    hp hpFloor hpHi hF hCard ha hShape

theorem near_pair_cases {b c p q a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p ∈ nearFirst b c)
    (hq : q.Prime) (hpq : p < q)
    (hqFloor : lowerThreshold (extendProducts (nearProducts b c) p) < q)
    (hqHi : q < qCut b c p) (hF : F ⊆ insert p (insert c (free b)))
    (hCard : F.card ≤ 2) (ha : 1 ≤ a)
    (hShape : q + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    (p, q) ∈ nearFourPairs b c := by
  have hAllowed := window_cover (second_windows hb hc p hp) (q_cut_valid hb hc hp).2
    hq (max_lt hpq hqFloor) hqHi hF hCard ha hShape
  obtain ⟨⟨p', q'⟩, hPair, rfl⟩ := Finset.mem_image.mp hAllowed
  obtain ⟨hMem, hFirst⟩ := Finset.mem_filter.mp hPair
  change p' = p at hFirst
  exact hFirst ▸ hMem

theorem near_four_pair_counts :
    (nearFourPairs 57541523965341613 25364273089539473407).card = 26 ∧
    (nearFourPairs 57541523965341613 40509232342592651263).card = 16 ∧
    (nearFourPairs 57541523968855453 25364273089539473407).card = 21 ∧
    (nearFourPairs 57541523968855453 40509232342592651263).card = 12 := by
  decide +kernel

end OMA.Erdos1052Z11NearFourSieve
