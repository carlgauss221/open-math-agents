import Erdos1052Z11Weight4048And4049ChecksKernel

namespace OMA.Erdos1052Z11Weight4042Through4044Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)

set_option exponentiation.threshold 7000

theorem weight_4042_through_4044_cases {w : ℕ} (hw : 4042 ≤ w ∧ w ≤ 4044) :
    w = 4042 ∨ w = 4043 ∨ w = 4044 := by omega

def weight4042Through4044Cap (w : ℕ) : ℕ :=
  if w = 4042 then 3068098564953091840551460
  else if w = 4043 then 1534049282476545920275730 else 767024641238272960137865

def weight4042Through4044Divisors (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4042 then
    [(11,7),(161051,43),(19487171,7),(2357947691,107),(9977430551,7),(23622252533,233),(23622320117,7),(28798484957,7),(37727162561,7),(178643795957,7),(285311670611,53),(301817304437,29)]
  else if w = 4043 then
    [(1,8087),(121,7),(14641,631),(1771561,23),(214358881,7),(907039141,23),(2147477503,13),(2147483647,5),(2618044087,5),(3429742051,229),(16240345087,5),(25937424601,17),(27437936767,5),(109751736061,7),(165030587263,1483),(259844777863,379),(259845521287,5),(316783334527,5),(414998788171,7)]
  else
    [(11,5),(1331,5),(161051,5),(19487171,5),(2357947691,5),(9977430551,5),(23622252533,79),(23622320117,71),(28798484957,37),(37727162561,5),(178643795957,19),(285311670611,5)]

def weight4042Through4044FermatRows (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4042 then [(1331,2)] else []

def weight4042Through4044DivisorCheck (w q : ℕ) : Bool :=
  let r := nonseedValue2362 w q
  (weight4042Through4044Divisors w).any fun (s, d) => decide (s = q ∧ 1 < d ∧ d < r ∧ d ∣ r)

def weight4042Through4044Fits (w q : ℕ) : Bool :=
  decide (q ≤ weight4042Through4044Cap w ∧ nonseedValue2362 w q % 3 = 1)

def weight4042Through4044CoreCheck (w : ℕ) : Bool :=
  (List.range 24).all fun j => farTwoFreeMultiplierList.all fun A =>
    let q := 11 ^ j * A
    if weight4042Through4044Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q) ||
        (weight4042Through4044DivisorCheck w q ||
          ((weight4042Through4044FermatRows w).map Prod.fst).contains q)
    else true

def weight4042Through4044ExteriorCheck (w : ℕ) (catalog : List ℕ) : Bool :=
  catalog.all fun d => (List.range 5).all fun j =>
    let q := 11 ^ j * d
    if weight4042Through4044Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q)
    else true

theorem weight_4042_4044_exterior_check_take_drop {w n : ℕ} {catalog : List ℕ}
    (hTake : weight4042Through4044ExteriorCheck w (catalog.take n) = true)
    (hDrop : weight4042Through4044ExteriorCheck w (catalog.drop n) = true) :
    weight4042Through4044ExteriorCheck w catalog = true := by
  unfold weight4042Through4044ExteriorCheck at *
  rw [← List.take_append_drop n catalog, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11Weight4042Through4044Checks
