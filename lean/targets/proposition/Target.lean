import Mathlib

abbrev LewisWon43Cell (n : ℕ) := Fin n × Fin n

def LewisWon43SameAcross {n : ℕ} (W : Finset (LewisWon43Cell n))
    (c d : LewisWon43Cell n) : Prop :=
  c.1 = d.1 ∧ ∀ j : Fin n, min c.2 d.2 ≤ j → j ≤ max c.2 d.2 → (c.1, j) ∈ W

def LewisWon43SameDown {n : ℕ} (W : Finset (LewisWon43Cell n))
    (c d : LewisWon43Cell n) : Prop :=
  c.2 = d.2 ∧ ∀ i : Fin n, min c.1 d.1 ≤ i → i ≤ max c.1 d.1 → (i, c.2) ∈ W

/-- Each maximal horizontal and vertical white run contains exactly one rook. -/
def LewisWon43IsComplete {n : ℕ} (W R : Finset (LewisWon43Cell n)) : Prop :=
  R ⊆ W ∧
  ∀ c ∈ W,
    (∃! d : LewisWon43Cell n, d ∈ R ∧ LewisWon43SameAcross W c d) ∧
    (∃! d : LewisWon43Cell n, d ∈ R ∧ LewisWon43SameDown W c d)

/-- The numerator obtained by counting successful boards in the uniform sample space. -/
noncomputable def LewisWon43AdmittingCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (LewisWon43Cell n)).powerset.filter
    (fun W => ∃ R : Finset (LewisWon43Cell n), LewisWon43IsComplete W R)).card

abbrev LewisWon43Mask (n : ℕ) := Finset (Fin n)

/-- Last row's white columns and the family of possible occupied vertical-run masks. -/
abbrev LewisWon43State (n : ℕ) := LewisWon43Mask n × Finset (LewisWon43Mask n)

def LewisWon43AllMasks (n : ℕ) : Finset (LewisWon43Mask n) :=
  (Finset.univ : LewisWon43Mask n).powerset

def LewisWon43Interval {n : ℕ} (c d : Fin n) : LewisWon43Mask n :=
  Finset.univ.filter fun j => min c d ≤ j ∧ j ≤ max c d

/-- Choose one rook from each horizontal white run of the new row. -/
def LewisWon43RowChoices {n : ℕ} (W : LewisWon43Mask n) : Finset (LewisWon43Mask n) :=
  W.powerset.filter fun R =>
    (W.filter fun c => (R.filter fun d => LewisWon43Interval c d ⊆ W).card = 1) = W

/-- A vertical run that ends must be occupied. A continuing run cannot take a second rook. -/
def LewisWon43AppendRow {n : ℕ} (state : LewisWon43State n) (W : LewisWon43Mask n) :
    LewisWon43State n :=
  let (U, family) := state
  (W, (family.filter fun S => (U \ W) ⊆ S).biUnion fun S =>
    ((LewisWon43RowChoices W).filter fun R => R ∩ S = ∅).image fun R => (S ∩ W) ∪ R)

/-- Add counts of row prefixes reaching the same state and discard empty families. -/
def LewisWon43Advance {n : ℕ} (previous : Finset (LewisWon43State n × ℕ)) :
    Finset (LewisWon43State n × ℕ) :=
  let successors := previous.biUnion fun entry => (LewisWon43AllMasks n).image (LewisWon43AppendRow entry.1)
  (successors.filter fun state => state.2 ≠ ∅).image fun state =>
    (state, previous.sum fun entry =>
      if LewisWon43AppendRow entry.1 state.1 = state then entry.2 else 0)

def LewisWon43PrefixCounts (n : ℕ) : ℕ → Finset (LewisWon43State n × ℕ)
  | 0 => {((∅, {∅}), 1)}
  | k + 1 => LewisWon43Advance (LewisWon43PrefixCounts n k)

/-- At the bottom boundary, every still-open vertical run must be occupied. -/
def LewisWon43RecurrenceCount (n : ℕ) : ℕ :=
  ((LewisWon43PrefixCounts n n).filter fun entry => entry.1.1 ∈ entry.1.2).sum Prod.snd

/-- Lewis–Won Question 4.3, first part, for the uniform distribution on all square grids. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    (LewisWon43AdmittingCount n : ℚ) / (2 : ℚ) ^ (n * n) =
    (LewisWon43RecurrenceCount n : ℚ) / (2 : ℚ) ^ (n * n)
