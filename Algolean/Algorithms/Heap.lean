import Mathlib.Order.Defs.LinearOrder
import Algolean.QueryModel
/-!
  An implementation of heaps.
-/

structure heapState (α β : Type) where
  list : List (α × β)
  position : α → Option ℕ

variable {α β : Type} [LinearOrder β] [DecidableEq α]

inductive Strategy
| max
| min

def heapCompare (s : Strategy) (x y : β) : Bool :=
  match s with
  | .max => y ≤ x
  | .min => x ≤ y

@[simp, grind =]
lemma heapCompare_refl {s : Strategy} {x : β} :
    heapCompare s x x = true := by
  simp [heapCompare]
  cases s <;> rfl

@[simp, grind =]
lemma heapCompare_min {x y : β} :
    heapCompare .min x y = (x ≤ y) := by simp [heapCompare]

@[simp, grind =]
lemma heapCompare_max {x y : β} :
    heapCompare .max x y = (y ≤ x) := by simp [heapCompare]

abbrev parent (i : ℕ) := (i - 1) / 2

lemma parent_lt_of_lt {i n : ℕ} (hi : i < n) : parent i < n := by
  unfold parent
  refine (Nat.div_lt_iff_lt_mul (by decide)).mpr (by grind)

lemma parent_lt_self_of_ne_zero {i : ℕ} (hi : i ≠ 0) : parent i < i := by
  simp [parent]
  grind

def isHeapAt (l : List (α × β)) (i : ℕ) (hi : i < l.length) (s : Strategy) : Bool :=
  heapCompare s (l[parent i]'(parent_lt_of_lt hi)).2 l[i].2

def isHeap (l : List (α × β)) (s : Strategy) := ∀ (i : ℕ) (hi : i < l.length), isHeapAt l i hi s

def positionMapCorrect (heap : heapState α β) : Prop :=
  ∀ a n, heap.position a = some n ↔ ∃ (h : n < heap.list.length), heap.list[n].1 = a

@[simp, grind =]
lemma positionMap_getElem {heap : heapState α β} (h : positionMapCorrect heap) {i : ℕ}
  (hi : i < heap.list.length) :
    heap.position heap.list[i].1 = some i := by
  simp only [positionMapCorrect] at h
  specialize h heap.list[i].1 i
  simp [h, hi]

lemma nodup_fst_of_positionMapCorrect {heap : heapState α β} (h : positionMapCorrect heap)
  {i j : ℕ} (hi : i < heap.list.length) (hj : j < heap.list.length) :
    heap.list[i].1 = heap.list[j].1 ↔ i = j := by
  have h' := h
  constructor
  · intro hij
    simp only [positionMapCorrect] at h
    specialize h heap.list[i].1 j
    simp [h', hj] at h
    rw [h, hij]
  · intro hij
    simp [hij]


lemma nodup_of_positionMapCorrect {heap : heapState α β} (h : positionMapCorrect heap) :
    List.Nodup heap.list := by
  simp only [positionMapCorrect] at h
  simp only [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj hij
  have h₁ := h heap.list[i].1 j
  have h₂ := h heap.list[j].1 i
  simp [hj, hij, hi] at h₁ h₂
  grind

def heapWF (heap : heapState α β) (s : Strategy) := isHeap heap.list s ∧ positionMapCorrect heap

private def swapTarget (l : List (α × β)) (s : Strategy) (i : ℕ) (hi : i < l.length) : ℕ :=
  let child1 := 2*i+1
  let child2 := 2*i+2
  if h₁ : child1 < l.length then
    if h₂ : child2 < l.length then
      if heapCompare s l[child1].2 l[child2].2 then
        if heapCompare s l[i].2 l[child1].2 then
          i
        else
          child1
      else
        if heapCompare s l[i].2 l[child2].2 then
          i
        else
          child2
    else
      if heapCompare s l[i].2 l[child1].2 then
        i
      else
        child1
  else
    i

lemma swapTarget_semantics (l : List (α × β)) (s : Strategy) (i j : ℕ) (hi : i < l.length) :
  j = swapTarget l s i hi → ∃ (h : j < l.length), (j = i ∨ j = 2*i+1 ∨ j=2*i+2) ∧
    heapCompare s l[j].2 l[i].2 ∧
      ∀ (h₁ : 2*i+1 < l.length), heapCompare s l[j].2 l[2*i+1].2 ∧
        ∀ (h₁ : 2*i+2 < l.length), heapCompare s l[j].2 l[2*i+2].2 := by
  cases s with
  | min =>
    simp only [swapTarget, heapCompare, decide_eq_true_eq, exists_and_left]
    split_ifs
    · grind
    · grind
    · grind
    · grind
    · intro hj
      simp [hj]
      use hi
      grind
    · intro hj
      simp [hj]
      grind
    · grind
  | max =>
    simp only [swapTarget, heapCompare, decide_eq_true_eq, exists_and_left]
    split_ifs
    · grind
    · grind
    · grind
    · grind
    · intro hj
      simp [hj]
      use hi
      grind
    · intro hj
      simp [hj]
      grind
    · grind

def heapSwap (state : heapState α β)
  (i j : ℕ) (hi : i < state.list.length) (hj : j < state.list.length) :
    heapState α β :=
  match state with
  | ⟨l, pos⟩ =>
  ⟨l.swap i j, fun x => if x = l[i].1 then pos l[j].1 else if x = l[j].1 then pos l[i].1 else pos x⟩

@[simp, grind =]
lemma list_heapSwap {state : heapState α β} {i j : ℕ} (hi : i < state.list.length)
  (hj : j < state.list.length) :
    (heapSwap state i j hi hj).list = state.list.swap i j := rfl

@[simp]
lemma positionMapCorrect_heapSwap_of_positionMapCorrect {state : heapState α β}
  {i j : ℕ} (hi : i < state.list.length) (hj : j < state.list.length) (h : positionMapCorrect state):
    positionMapCorrect (heapSwap state i j hi hj) := by
  simp only [positionMapCorrect, heapSwap, positionMap_getElem h hj, positionMap_getElem h hi,
    List.getElem_swap, List.length_swap]
  intro a n
  split_ifs
  all_goals grind [nodup_fst_of_positionMapCorrect, positionMapCorrect]

def heapifyUp (state : heapState α β) (s : Strategy) (i : ℕ) (hi : i < state.list.length) :
    heapState α β :=
  if i = 0
  then state
  else
    let (eq := hl) l := state.list
    have hp : (parent i) < l.length := parent_lt_of_lt hi
    if heapCompare s l[parent i].2 l[i].2
    then state
    else heapifyUp (heapSwap state i (parent i) hi hp) s (parent i) (by simp[hp, ← hl])
termination_by i
decreasing_by
  (expose_names; exact parent_lt_self_of_ne_zero h)

@[simp, grind =]
lemma length_heapifyUp {state : heapState α β} {s : Strategy} {i : ℕ} (hi : i < state.list.length) :
    (heapifyUp state s i hi).list.length = state.list.length := by
  induction i using Nat.strongRecOn generalizing state with
  | ind i ih =>
    unfold heapifyUp
    by_cases hi' : i = 0
    · simp [hi']
    · simp [hi']
      split
      · rfl
      · simp [ih, parent_lt_self_of_ne_zero hi']

lemma isHeapAt_heapifyUp {state : heapState α β} {s : Strategy} {i : ℕ} (hi : i < state.list.length) :
    isHeapAt (heapifyUp state s i hi).list i (by simp[hi]) s ∧
    ∀ (j : ℕ) (hj : j < state.list.length), isHeapAt state.list j hj s →
      isHeapAt (heapifyUp state s i hi).list j (by simp[hj]) s := by
  induction i using Nat.strongRecOn generalizing state with
  | ind i ih =>
    by_cases hi' : i = 0
    · simp [hi', heapifyUp, isHeapAt]
    · unfold heapifyUp
      simp [hi']
      split
      · rename_i h
        simp [isHeapAt, h]
      · sorry



def heapifyDown (l : List (α × β)) (s : Strategy) (i : ℕ) (hi : i < l.length) : List (α × β) :=
  let (eq := hj) j := swapTarget l s i hi
  if i = j
  then l
  else
    heapifyDown (l.swap i j) s j (by apply swapTarget_semantics at hj; grind[swapTarget_semantics])
termination_by l.length - i
decreasing_by
  apply swapTarget_semantics at hj
  grind

def insert (l : List (α × β)) (s : Strategy) (a : α) (b : β) : List (α × β) :=
  heapifyUp (l.concat (a,b)) s l.length (by simp)

def peek (l : List (α × β)) : Option (α × β) := l[0]?

def get (l : List (α × β)) (s : Strategy) : Option (α × β) × List (α × β) :=
  let top := peek l
  if hl: 1 < l.length
  then
    ⟨top, heapifyDown (l.swap 0 (l.length - 1)|>.eraseIdx (l.length - 1)) s 0 (by grind)⟩
  else
    ⟨top, []⟩

def update (l : List (α × β)) (s : Strategy) (i : ℕ) (hi : i < l.length) (b : β) : List (α × β) :=
  if heapCompare s l[i].2 b
  then heapifyDown (l.modify i (fun _ => (l[i].1, b))) s i (by simp[hi])
  else heapifyUp (l.modify i (fun _ => (l[i].1, b))) s i (by simp[hi])
