import Erdos1052Z11NineSophieSingletonChainBlockData

namespace OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction

open OMA.Erdos1052Z11NineSophieSingletonChainComposites
  (sophieSingletonChainBlock BlockObstruction ChainRow)
open private blockCheck obstruction_of_check from Erdos1052Z11NineSophieSingletonChainBlockData
open private squarePower squarePower_ne_one from Erdos1052PrimeIndexCertificates

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 20050

private def FermatCheck (x : ℕ) : Prop :=
  3 < x ∧ x - 1 < 2 ^ 18000 ∧ squarePower x 3 18000 (x - 1) % x ≠ 1 % x

private instance (x : ℕ) : Decidable (FermatCheck x) := by
  unfold FermatCheck
  infer_instance

private def flankBlockCheck (x d : ℕ) : Bool :=
  if d = 0 then decide (FermatCheck x) else blockCheck x d

private theorem flank_obstruction_of_check {x d : ℕ} (h : flankBlockCheck x d = true) :
    BlockObstruction x := by
  unfold flankBlockCheck at h
  split at h
  · left
    intro hPrime
    obtain ⟨hSize, hFuel, hFermat⟩ := of_decide_eq_true h
    let hPrimeFact : Fact x.Prime := ⟨hPrime⟩
    have hThree : (3 : ZMod x) ≠ 0 := fun hZero =>
      hSize.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 x).mp hZero))
    exact (squarePower_ne_one hFuel hFermat) (ZMod.pow_card_sub_one_eq_one hThree)
  · exact obstruction_of_check h

private def checkFlankRow (row : ChainRow) : Bool :=
  flankBlockCheck (sophieSingletonChainBlock false row.index) row.negativeDivisor &&
    flankBlockCheck (sophieSingletonChainBlock true row.index) row.positiveDivisor

private def firstPage00 : List ChainRow :=
  [⟨9851, 37, 7⟩, ⟨9859, 37, 73⟩, ⟨9887, 3, 3⟩, ⟨9901, 3, 3⟩, ⟨9907, 5, 73⟩, ⟨9923, 37, 7⟩,
   ⟨9973, 3, 3⟩, ⟨10037, 3, 3⟩, ⟨10103, 3, 3⟩]

private theorem firstPage00_checked : firstPage00.all checkFlankRow = true := by decide +kernel

private def firstPage01 : List ChainRow :=
  [⟨10151, 3, 3⟩, ⟨10193, 97, 223⟩, ⟨10301, 3, 3⟩, ⟨10477, 3, 3⟩, ⟨10487, 3, 3⟩, ⟨10513, 63073,
   67⟩, ⟨10529, 193, 5⟩, ⟨10559, 3, 3⟩, ⟨10597, 3, 3⟩]

private theorem firstPage01_checked : firstPage01.all checkFlankRow = true := by decide +kernel

private def firstPage02 : List ChainRow :=
  [⟨10651, 37, 73⟩, ⟨10667, 5, 7⟩, ⟨10691, 2729, 7⟩, ⟨10723, 37, 73⟩, ⟨10729, 0, 5⟩, ⟨10861, 3,
   3⟩, ⟨10889, 241, 5⟩, ⟨10891, 68501, 271⟩, ⟨10909, 3, 3⟩]

private theorem firstPage02_checked : firstPage02.all checkFlankRow = true := by decide +kernel

private def firstPage03 : List ChainRow :=
  [⟨10949, 3, 3⟩, ⟨10979, 1699, 7⟩, ⟨11027, 5, 7⟩, ⟨11119, 3, 3⟩, ⟨11149, 3, 3⟩, ⟨11239, 3, 3⟩,
   ⟨11257, 433, 1672639⟩, ⟨11321, 241, 23⟩, ⟨11423, 3, 3⟩]

private theorem firstPage03_checked : firstPage03.all checkFlankRow = true := by decide +kernel

private def firstPage04 : List ChainRow :=
  [⟨11443, 37, 73⟩, ⟨11549, 3, 3⟩, ⟨11551, 3, 3⟩, ⟨11597, 3, 3⟩, ⟨11701, 3, 3⟩, ⟨11717, 3, 3⟩,
   ⟨11743, 3, 3⟩, ⟨11789, 3, 3⟩, ⟨11903, 3, 3⟩]

private theorem firstPage04_checked : firstPage04.all checkFlankRow = true := by decide +kernel

private def firstPage05 : List ChainRow :=
  [⟨11939, 37, 7⟩, ⟨11969, 9335041, 5⟩, ⟨11971, 23743, 271⟩, ⟨12037, 3, 3⟩, ⟨12043, 59, 2593⟩,
   ⟨12149, 3, 3⟩, ⟨12161, 769, 157⟩, ⟨12203, 163, 7⟩, ⟨12253, 3, 3⟩]

private theorem firstPage05_checked : firstPage05.all checkFlankRow = true := by decide +kernel

private def firstPage06 : List ChainRow :=
  [⟨12301, 3, 3⟩, ⟨12373, 3, 3⟩, ⟨12409, 433, 5⟩, ⟨12437, 3, 3⟩, ⟨12457, 3437857, 23⟩, ⟨12511,
   3, 3⟩, ⟨12539, 587, 7⟩, ⟨12553, 433, 23⟩, ⟨12569, 241, 5⟩]

private theorem firstPage06_checked : firstPage06.all checkFlankRow = true := by decide +kernel

private def firstPage07 : List ChainRow :=
  [⟨12647, 3, 3⟩, ⟨12713, 241, 6451⟩]

private theorem firstPage07_checked : firstPage07.all checkFlankRow = true := by decide +kernel

private def lastPage00 : List ChainRow :=
  [⟨15497, 241, 0⟩, ⟨15583, 3, 3⟩, ⟨15607, 3, 3⟩, ⟨15641, 241, 0⟩, ⟨15661, 3, 3⟩, ⟨15679, 3, 3⟩,
   ⟨15739, 0, 73⟩, ⟨15773, 3, 3⟩, ⟨15791, 3, 3⟩]

private theorem lastPage00_checked : lastPage00.all checkFlankRow = true := by decide +kernel

private def lastPage01 : List ChainRow :=
  [⟨15797, 3, 3⟩, ⟨15859, 67, 262657⟩, ⟨15901, 3, 3⟩, ⟨15937, 3457, 379⟩, ⟨15959, 3, 3⟩, ⟨16033,
   1153, 0⟩, ⟨16067, 5, 7⟩, ⟨16087, 3, 3⟩, ⟨16127, 3, 3⟩]

private theorem lastPage01_checked : lastPage01.all checkFlankRow = true := by decide +kernel

private def lastPage02 : List ChainRow :=
  [⟨16193, 0, 10242761⟩, ⟨16231, 3, 3⟩, ⟨16253, 3, 3⟩, ⟨16319, 3, 3⟩, ⟨16363, 59, 487⟩, ⟨16369,
   577, 5⟩, ⟨16417, 196993, 23⟩, ⟨16451, 59, 7⟩, ⟨16493, 3, 3⟩]

private theorem lastPage02_checked : lastPage02.all checkFlankRow = true := by decide +kernel

private def lastPage03 : List ChainRow :=
  [⟨16619, 37, 7⟩, ⟨16631, 3, 3⟩, ⟨16649, 241, 5⟩, ⟨16693, 3, 3⟩, ⟨16747, 5, 73⟩, ⟨16787, 5, 7⟩,
   ⟨16829, 3, 3⟩, ⟨16871, 3, 3⟩, ⟨16987, 5, 73⟩]

private theorem lastPage03_checked : lastPage03.all checkFlankRow = true := by decide +kernel

private def lastPage04 : List ChainRow :=
  [⟨17011, 19163, 80191⟩, ⟨17029, 3, 3⟩, ⟨17093, 3, 3⟩, ⟨17107, 5, 73⟩, ⟨17159, 3, 3⟩, ⟨17189,
   3, 3⟩, ⟨17341, 3, 3⟩, ⟨17417, 241, 1027211⟩, ⟨17483, 37, 7⟩]

private theorem lastPage04_checked : lastPage04.all checkFlankRow = true := by decide +kernel

private def lastPage05 : List ChainRow :=
  [⟨17489, 97, 5⟩, ⟨17519, 3, 3⟩, ⟨17551, 3, 3⟩, ⟨17597, 3, 3⟩, ⟨17623, 3, 3⟩, ⟨17683, 0, 73⟩,
   ⟨17761, 1153, 8353⟩, ⟨17827, 5, 73⟩, ⟨17909, 3, 3⟩]

private theorem lastPage05_checked : lastPage05.all checkFlankRow = true := by decide +kernel

private def lastPage06 : List ChainRow :=
  [⟨17911, 3, 3⟩, ⟨17981, 3, 3⟩, ⟨17989, 3, 3⟩, ⟨18061, 3, 3⟩, ⟨18119, 3, 3⟩, ⟨18143, 3, 3⟩,
   ⟨18169, 433, 5⟩, ⟨18211, 37, 73⟩, ⟨18371, 47, 7⟩]

private theorem lastPage06_checked : lastPage06.all checkFlankRow = true := by decide +kernel

private def lastPage07 : List ChainRow :=
  [⟨18433, 3870721, 67⟩, ⟨18457, 433, 443⟩, ⟨18521, 241, 163⟩, ⟨18661, 3, 3⟩, ⟨18691, 28571,
   73⟩, ⟨18773, 3, 3⟩, ⟨19009, 331777, 5⟩, ⟨19069, 3, 3⟩, ⟨19141, 3, 3⟩]

private theorem lastPage07_checked : lastPage07.all checkFlankRow = true := by decide +kernel

private def lastPage08 : List ChainRow :=
  [⟨19259, 797, 7⟩, ⟨19373, 3, 3⟩, ⟨19381, 3, 3⟩, ⟨19391, 3, 3⟩, ⟨19403, 191, 7⟩, ⟨19423, 3, 3⟩,
   ⟨19457, 14241793, 463⟩, ⟨19507, 5, 73⟩, ⟨19571, 37, 7⟩]

private theorem lastPage08_checked : lastPage08.all checkFlankRow = true := by decide +kernel

private def lastPage09 : List ChainRow :=
  [⟨19583, 3, 3⟩, ⟨19709, 3, 3⟩, ⟨19753, 433, 67⟩, ⟨19763, 971, 7⟩, ⟨19793, 97, 311⟩, ⟨19819,
   67, 2593⟩, ⟨19861, 3, 3⟩, ⟨19891, 619279, 271⟩, ⟨19919, 3, 3⟩]

private theorem lastPage09_checked : lastPage09.all checkFlankRow = true := by decide +kernel

private def lastPage10 : List ChainRow :=
  [⟨19961, 241, 157⟩]

private theorem lastPage10_checked : lastPage10.all checkFlankRow = true := by decide +kernel

def lowWindowFlankRows : List ChainRow :=
  firstPage00 ++
  firstPage01 ++
  firstPage02 ++
  firstPage03 ++
  firstPage04 ++
  firstPage05 ++
  firstPage06 ++
  firstPage07 ++
  lastPage00 ++
  lastPage01 ++
  lastPage02 ++
  lastPage03 ++
  lastPage04 ++
  lastPage05 ++
  lastPage06 ++
  lastPage07 ++
  lastPage08 ++
  lastPage09 ++
  lastPage10

private theorem low_window_flank_rows_checked : lowWindowFlankRows.all checkFlankRow = true := by
  simp only [lowWindowFlankRows, List.all_append,
    firstPage00_checked, firstPage01_checked, firstPage02_checked, firstPage03_checked,
    firstPage04_checked, firstPage05_checked, firstPage06_checked, firstPage07_checked,
    lastPage00_checked, lastPage01_checked, lastPage02_checked, lastPage03_checked,
    lastPage04_checked, lastPage05_checked, lastPage06_checked, lastPage07_checked,
    lastPage08_checked, lastPage09_checked, lastPage10_checked, Bool.and_self]

theorem low_window_flank_row_obstruction {row : ChainRow} (hr : row ∈ lowWindowFlankRows)
    (sign : Bool) : BlockObstruction (sophieSingletonChainBlock sign row.index) := by
  have hCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp low_window_flank_rows_checked row hr)
  cases sign
  · exact flank_obstruction_of_check hCheck.1
  · exact flank_obstruction_of_check hCheck.2

#print axioms low_window_flank_row_obstruction

end OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction
