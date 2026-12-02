import Erdos1052Z11NineSophieSingletonChainBlockData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeElevenMiddleRows

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (sophieSingletonChainBlock ChainRow)
open private blockCheck from Erdos1052Z11NineSophieSingletonChainBlockData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 20000

def middleSophieFermatKeys : List (ℕ × Bool) :=
  [(5939, false), (6163, false), (7219, false), (7499, false), (8929, false), (9473, false)]

def middleSophieBlockCheck (u : ℕ) (sign : Bool) (d : ℕ) : Bool :=
  if d = 0 then decide ((u, sign) ∈ middleSophieFermatKeys)
  else blockCheck (sophieSingletonChainBlock sign u) d

private def rowCheck (row : ChainRow) : Bool :=
  middleSophieBlockCheck row.index false row.negativeDivisor &&
    middleSophieBlockCheck row.index true row.positiveDivisor

private def middlePage00 : List ChainRow :=
  [⟨5147, 5, 7⟩, ⟨5227, 5, 73⟩, ⟨5323, 37, 73⟩, ⟨5419, 54409, 6967⟩, ⟨5801, 241, 2557⟩, ⟨5827, 5,
   73⟩, ⟨5939, 0, 7⟩, ⟨6011, 59, 7⟩, ⟨6067, 5, 262657⟩, ⟨6163, 0, 73⟩, ⟨6299, 53927, 7⟩, ⟨6323, 37,
   7⟩, ⟨6529, 17047297, 5⟩]

private theorem middlePage00_checked : middlePage00.all rowCheck = true := by decide +kernel

private def middlePage01 : List ChainRow :=
  [⟨6553, 39313, 67⟩, ⟨6563, 87679, 7⟩, ⟨6569, 241, 5⟩, ⟨6619, 37, 73⟩, ⟨6689, 193, 5⟩, ⟨6691, 37,
   73⟩, ⟨6907, 5, 73⟩, ⟨6961, 577, 157⟩, ⟨7211, 367, 7⟩, ⟨7219, 0, 262657⟩, ⟨7243, 191, 73⟩, ⟨7321,
   433, 122753⟩, ⟨7433, 241, 21673⟩]

private theorem middlePage01_checked : middlePage01.all rowCheck = true := by decide +kernel

private def middlePage02 : List ChainRow :=
  [⟨7499, 0, 7⟩, ⟨7529, 241, 5⟩, ⟨7561, 1297, 424559⟩, ⟨7691, 37, 7⟩, ⟨7699, 37, 73⟩, ⟨7817, 241,
   443⟩, ⟨7873, 3457, 67⟩, ⟨8089, 433, 5⟩, ⟨8171, 881, 7⟩, ⟨8377, 433, 379⟩, ⟨8707, 5, 73⟩, ⟨8803,
   47, 2593⟩, ⟨8923, 37, 73⟩]

private theorem middlePage02_checked : middlePage02.all rowCheck = true := by decide +kernel

private def middlePage03 : List ChainRow :=
  [⟨8929, 0, 5⟩, ⟨9041, 97, 157⟩, ⟨9049, 433, 5⟩, ⟨9227, 5, 7⟩, ⟨9337, 433, 6271⟩, ⟨9403, 59, 73⟩,
   ⟨9419, 37, 7⟩, ⟨9473, 0, 23⟩, ⟨9497, 241, 532141⟩, ⟨9539, 47, 7⟩, ⟨9697, 1153, 899387⟩, ⟨9769,
   433, 5⟩, ⟨9817, 433, 23⟩]

private theorem middlePage03_checked : middlePage03.all rowCheck = true := by decide +kernel

def middleSophieRows : List ChainRow :=
  middlePage00 ++ middlePage01 ++ middlePage02 ++ middlePage03

def middleSophieIndices : List ℕ := middleSophieRows.map ChainRow.index

private theorem rows_checked : middleSophieRows.all rowCheck = true := by
  simp only [middleSophieRows, List.all_append, middlePage00_checked, middlePage01_checked, middlePage02_checked, middlePage03_checked,
    Bool.and_self]

theorem middle_sophie_row_check {row : ChainRow} (hRow : row ∈ middleSophieRows) (sign : Bool) :
    middleSophieBlockCheck row.index sign (if sign then row.positiveDivisor else row.negativeDivisor) =
      true := by
  have hCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows_checked row hRow)
  cases sign
  · exact hCheck.1
  · exact hCheck.2

#print axioms middle_sophie_row_check

end OMA.Erdos1052Z11NineThreeElevenMiddleRows
