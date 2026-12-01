import Erdos1052Z11Weight4048And4049ChecksKernel

namespace OMA.Erdos1052Z11Weight4040And4041Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)

set_option exponentiation.threshold 7000

theorem weight_4040_4041_cases {w : ℕ} (hw : 4040 ≤ w ∧ w ≤ 4041) :
    w = 4040 ∨ w = 4041 := by omega

def weight4040And4041Cap (w : ℕ) : ℕ :=
  if w = 4040 then 62009922303152659370828341 else 13188367345183663264214428

def weight4040And4041Divisors (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4040 then
    [(11,5),(1331,5),(161051,5),(19487171,5),(2357947691,5),(9977430551,5),
     (23622252533,167),(23622320117,97),(28798484957,83),(37727162561,5),(178643795957,13),(285311670611,5),
     (1207269096671,5),(1815336459893,19),(4564986669881,5)]
  else
    [(1,7),(14641,23),(1771561,7),(214358881,199),(907039141,7),(2147477503,5),
     (2147483647,7),(2618044087,7),(3429742051,7),(16240345087,7),(25937424601,2383),(109751736061,79),
     (165030587263,5),(259844777863,5),(259845521287,727),(1965081755647,29),(2078764168447,7)]

def weight4040And4041FermatRows (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4040 then [(301817304437,2),(2858292556493,2),(2858300734157,2),(3484616679797,2)]
  else [(121,2),(27437936767,2),(316783334527,2),(414998788171,2),(1965081755527,2)]

def weight4040And4041DivisorCheck (w q : ℕ) : Bool :=
  let r := nonseedValue2362 w q
  (weight4040And4041Divisors w).any fun (s, d) => decide (s = q ∧ 1 < d ∧ d < r ∧ d ∣ r)

def weight4040And4041Fits (w q : ℕ) : Bool :=
  decide (q ≤ weight4040And4041Cap w ∧ nonseedValue2362 w q % 3 = 1)

def weight4040And4041CoreCheck (w : ℕ) : Bool :=
  (List.range 25).all fun j => farTwoFreeMultiplierList.all fun A =>
    let q := 11 ^ j * A
    if weight4040And4041Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q) ||
        (weight4040And4041DivisorCheck w q ||
          ((weight4040And4041FermatRows w).map Prod.fst).contains q)
    else true

def weight4040And4041ExteriorCheck (w : ℕ) (catalog : List ℕ) : Bool :=
  catalog.all fun d => (List.range 7).all fun j =>
    let q := 11 ^ j * d
    if weight4040And4041Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q)
    else true

theorem weight_4040_4041_exterior_check_take_drop {w n : ℕ} {catalog : List ℕ}
    (hTake : weight4040And4041ExteriorCheck w (catalog.take n) = true)
    (hDrop : weight4040And4041ExteriorCheck w (catalog.drop n) = true) :
    weight4040And4041ExteriorCheck w catalog = true := by
  unfold weight4040And4041ExteriorCheck at *
  rw [← List.take_append_drop n catalog, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11Weight4040And4041Checks
