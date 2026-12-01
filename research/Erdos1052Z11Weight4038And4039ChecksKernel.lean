import Erdos1052Z11Weight4048And4049ChecksKernel

namespace OMA.Erdos1052Z11Weight4038And4039Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)

set_option exponentiation.threshold 7000

theorem weight_4038_4039_cases {w : ℕ} (hw : 4038 ≤ w ∧ w ≤ 4039) :
    w = 4038 ∨ w = 4039 := by omega

def weight4038And4039Cap (w : ℕ) : ℕ :=
  if w = 4038 then 764295490427066727105616685 else 382147745213533363552808342

def weight4038And4039Divisors (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4038 then
    [(11,19),(1331,7),(19487171,19),(2357947691,7),(23622252533,29),(23622320117,2273),
     (28798484957,19),(37727162561,1571),(285311670611,359),(301817304437,13),(1207269096671,7),(1815336459893,467),
     (2858300734157,7),(3484616679797,7),(4564986669881,7)]
  else
    [(1,127),(121,17),(14641,7),(214358881,89),(907039141,53),(2147483647,5),
     (2618044087,5),(16240345087,5),(25937424601,7),(27437936767,5),(109751736061,13),(165030587263,31),
     (259844777863,17),(259845521287,5),(316783334527,5),(414998788171,13),(1965081755527,5),(1965081755647,5),
     (2078764168447,5),(3319990348807,5)]

def weight4038And4039FermatRows (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4038 then [(161051,2),(9977430551,2),(178643795957,2),(2858292556493,2)]
  else [(1771561,2),(2147477503,2),(3429742051,2),(3138428376721,2)]

def weight4038And4039DivisorCheck (w q : ℕ) : Bool :=
  let r := nonseedValue2362 w q
  (weight4038And4039Divisors w).any fun (s, d) => decide (s = q ∧ 1 < d ∧ d < r ∧ d ∣ r)

def weight4038And4039Fits (w q : ℕ) : Bool :=
  decide (q ≤ weight4038And4039Cap w ∧ nonseedValue2362 w q % 3 = 1)

def weight4038And4039CoreCheck (w : ℕ) : Bool :=
  (List.range 26).all fun j => farTwoFreeMultiplierList.all fun A =>
    let q := 11 ^ j * A
    if weight4038And4039Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q) ||
        (weight4038And4039DivisorCheck w q ||
          ((weight4038And4039FermatRows w).map Prod.fst).contains q)
    else true

def weight4038And4039ExteriorCheck (w : ℕ) (catalog : List ℕ) : Bool :=
  catalog.all fun d => (List.range 8).all fun j =>
    let q := 11 ^ j * d
    if weight4038And4039Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q)
    else true

theorem weight_4038_4039_exterior_check_take_drop {w n : ℕ} {catalog : List ℕ}
    (hTake : weight4038And4039ExteriorCheck w (catalog.take n) = true)
    (hDrop : weight4038And4039ExteriorCheck w (catalog.drop n) = true) :
    weight4038And4039ExteriorCheck w catalog = true := by
  unfold weight4038And4039ExteriorCheck at *
  rw [← List.take_append_drop n catalog, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11Weight4038And4039Checks
