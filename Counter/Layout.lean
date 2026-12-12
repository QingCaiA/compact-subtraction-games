import Counter.Game

/-! A finite certificate for a row of the subtraction game. -/
namespace Counter

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def q : Nat := 192
def offset : Nat := 120
def base : List Nat :=
  [1,2,6,7,8,9,15,23,28,33,37,42,50,51,63,71,73,75,79,82,87,
   104,110,117,118,119,130,133,137,141,169,186,191]
def anchors : List Nat := [0,3,13,16,30,47,57,83,96,127]

def startCol : Nat := 27
def invCol : Nat := 35
def echoCol : Nat := 43
def restCol : Nat := 115
def negCol : Nat := 61
def passCol : Nat := 69
def zeroCol : Nat := 173
def carryCol : Nat := 179
def bitCol : Nat := 181
def extra (n : Nat) := q*n-offset
def moves (n : Nat) := extra n :: base
def period (n : Nat) := q*n*2^n

theorem base_spec : base.Nodup ∧ base.length = 33 ∧ 191 ∈ base ∧
    ∀ s ∈ base, 0 < s ∧ s ≤ 191 := by decide +kernel

theorem move_spec {n : Nat} (hn : 2 ≤ n) :
    (moves n).Nodup ∧ (moves n).length = 34 ∧ extra n ∈ moves n ∧
      ∀ s ∈ moves n, 0 < s ∧ s ≤ extra n := by
  obtain ⟨nd,len,_,bnd⟩ := base_spec
  have h : 191 < extra n := by unfold extra q offset; omega
  refine ⟨List.nodup_cons.mpr ⟨fun e => Nat.not_le_of_gt h (bnd _ e).2, nd⟩,
    by rw [moves,List.length_cons,len], List.mem_cons_self, ?_⟩
  intro s hs
  rcases List.mem_cons.mp hs with rfl|hs
  · omega
  · exact ⟨(bnd _ hs).1, Nat.le_trans (bnd _ hs).2 (Nat.le_of_lt h)⟩

theorem positive {n : Nat} (hn : 2 ≤ n) : ∀ s ∈ moves n, 0 < s :=
  fun s hs => ((move_spec hn).2.2.2 s hs).1

/-- p is the pulse, r the complement of the next pulse, x the old bit,
    c the effective carry input. All remaining columns outside the anchors win. -/
def showRow (p r x c : Bool) (i : Nat) : Bool :=
  if i == startCol || i == echoCol then p
  else if i == invCol then !p
  else if i == restCol then r
  else if i == negCol then !x
  else if i == passCol then x && !c
  else if i == zeroCol then !x && !c
  else if i == carryCol then x && c
  else if i == bitCol then xor x c
  else anchors.contains i

def live (i : Nat) : Bool :=
  ([startCol,invCol,echoCol,restCol,negCol,passCol,zeroCol,carryCol,bitCol] ++
    anchors).contains i

theorem row_spec (p r x c : Bool) :
    showRow p r x c startCol = p ∧ showRow p r x c echoCol = p ∧
    showRow p r x c restCol = r ∧ showRow p r x c bitCol = xor x c ∧
    showRow p r x c carryCol = (x && c) ∧
    (∀ i ∈ anchors, showRow p r x c i = true) ∧
    (∀ i ∈ List.range q, showRow p r x c i = true → live i = true) := by
  have cert : ∀ a b d e : Bool, ∀ i ∈ List.range q,
      showRow a b d e i = true → live i = true := by decide +kernel
  exact ⟨rfl,rfl,rfl,rfl,rfl,by revert p r x c; decide +kernel,cert p r x c⟩

/-- Bounds on a delayed row. In the previous row only the look-ahead signal
    and carry need to be known. In each long-delay row only one bit is needed. -/
def prev (upper active p y : Bool) (j : Nat) : Bool :=
  active && (if j == restCol then !p else if j == carryCol then y
    else if upper then live j else anchors.contains j)

def distant (upper : Bool) (port : Nat) (value : Bool) (j : Nat) : Bool :=
  if j == port then value else upper && live j

def shortInput (p r x y active upper : Bool) (i s : Nat) : Bool :=
  if s ≤ i then showRow p r x (p || y) (i-s)
  else prev upper active p y (q+i-s)

def longInput (r x upper : Bool) (i : Nat) : Bool :=
  if i+offset < q then distant upper bitCol x (i+offset)
  else distant upper echoCol (!r) (i+offset-q)

def blocked (p r x y active upper : Bool) (i : Nat) : Bool :=
  longInput r x upper i || base.any (shortInput p r x y active upper i)

/-- The lower and upper tests agree. Inactive means the very first row. -/
theorem table (p r x y active upper : Bool)
    (sp : p = true → r = true)
    (init : active = false → p = true ∧ r = true ∧ x = false ∧ y = false)
    (i : Nat) (hi : i < q) :
    blocked p r x y active upper i = !showRow p r x (p || y) i := by
  have cert : ∀ p r x y active upper : Bool,
      (p = true → r = true) →
      (active = false → p = true ∧ r = true ∧ x = false ∧ y = false) →
      ∀ i ∈ List.range q,
        blocked p r x y active upper i = !showRow p r x (p || y) i := by
    decide +kernel
  exact cert p r x y active upper sp init i (List.mem_range.mpr hi)

theorem rigid (i : Nat) (hi : i < q)
    (h : ∀ a ∈ anchors, live ((i+a)%q) = true) : i = 0 := by
  have cert : ∀ i ∈ List.range q, (∀ a ∈ anchors, live ((i+a)%q) = true) → i = 0 :=
    by decide +kernel
  exact cert i (List.mem_range.mpr hi) h

end Counter
