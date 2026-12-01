namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option exponentiation.threshold 6000

def nearFourPairLinkIndices : List (Nat × Nat) := [(2,2657),(2,2659),(11,449),(11,457)]
def nearLinkFloor : Nat := 58922351164924629223
def nearLinkCap : Nat := 10 ^ 45 + 1
def nearLinkLowCap : Nat := nearLinkCap / 2 + 1
def nearLinkRCap : Nat := nearLinkLowCap / 2 ^ 50
def nearLinkXCap : Nat := nearLinkCap / (2 * nearLinkFloor)
def nearLinkEarlierFloor : Nat := 25364273089539473407

structure NearLinkRow where
  base : Nat
  index : Nat
  inverseSlots : Nat
  bucketSlots : Nat
  packedMultipliers : Nat

private def bitsAt (word width i : Nat) : Nat := (word >>> (width * i)) % (2 ^ width)

def NearLinkRow.inverse (row : NearLinkRow) (r : Nat) : Nat := bitsAt row.inverseSlots 12 (r % row.index)

def NearLinkRow.bucket (row : NearLinkRow) (r : Nat) : List Nat :=
  let slot := bitsAt row.bucketSlots 16 r
  (List.range (slot % 16)).map (fun i => bitsAt row.packedMultipliers 84 (slot / 16 + i))

/-- A residue bucket contains every multiplier with that inverse residue. -/
def NearLinkRow.coversMultiplier (row : NearLinkRow) (c : Nat) : Bool :=
  if c % row.index = 0 then true else
    let i := row.inverse c
    decide (i < row.index ∧ (c * i) % row.index = 1 % row.index) && (row.bucket i).contains c

/-- The complete arithmetic check for one possible predecessor. -/
def NearLinkRow.checkPredecessor (row : NearLinkRow) (r : Nat) : Bool :=
  (row.bucket (r % row.index)).all fun c =>
    let x := 2 * r * c - 1
    if x < nearLinkCap then decide ((1 + row.base ^ (2 * row.index)) % x ≠ 0) else true

/-- Check all predecessor weights that can fit for this odd part. -/
def nearLinkCheckOddPart (rows : List NearLinkRow) (d : Nat) : Bool :=
  (List.range' 50 ((nearLinkLowCap / d).log2 + 1 - 50)).all fun a =>
    let r := 2 ^ a * d - 1
    if nearLinkFloor ≤ r then rows.all (fun row => row.checkPredecessor r) else true

/-- The odd parts are ordered, so a branch uses a single comparison. -/
inductive NearLinkParts where
  | leaf (values : List Nat)
  | branch (cut : Nat) (left right : NearLinkParts)

def NearLinkParts.contains (d : Nat) : NearLinkParts → Bool
  | .leaf values => values.contains d
  | .branch cut left right => if d < cut then left.contains d else right.contains d

def NearLinkParts.check (test : Nat → Bool) : NearLinkParts → Bool
  | .leaf values => values.all test
  | .branch _ left right => left.check test && right.check test

/-- All power-of-eleven multiples within the bound satisfy `test`. -/
def nearLinkCheckPowers (cap jMax : Nat) (test : Nat → Bool) (M : Nat) : Bool :=
  (List.range (jMax + 1)).all fun j =>
    let d := 11 ^ j * M
    if d ≤ cap then test d else true

end OMA.Erdos1052Z11NearFourPairLinkChecks
