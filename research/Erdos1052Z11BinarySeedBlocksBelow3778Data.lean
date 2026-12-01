import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data

open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 20000

def BinarySeedBlockCheck (s : ℕ) : Prop :=
  let A := plusBlock s
  let D := minusBlock s
  A * D = (2 ^ (2 * s) + 1) / 5 ∧
    (3 < A ∧ FermatCheck A 3 (s + 2)) ∧ (3 < D ∧ FermatCheck D 3 (s + 2))

private instance (s : ℕ) : Decidable (BinarySeedBlockCheck s) := by
  unfold BinarySeedBlockCheck FermatCheck
  infer_instance

end OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data
