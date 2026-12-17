def loadAt (mutation repair : Nat → Nat) (initial : Nat) : Nat → Nat
  | 0 => initial
  | t + 1 => loadAt mutation repair initial t + mutation t - repair t

def fitness (capacity load : Nat) : Nat := capacity - load

theorem exactRepairPreservesLoad
    (mutation repair : Nat → Nat) (initial : Nat)
    (h : ∀ t, repair t = mutation t) :
    ∀ t, loadAt mutation repair initial t = initial := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp [loadAt, ih, h t]

theorem exactRepairPreservesSelectionOrder
    (capacity a b t : Nat) (ma ra mb rb : Nat → Nat)
    (ha : ∀ k, ra k = ma k) (hb : ∀ k, rb k = mb k) :
    (fitness capacity (loadAt ma ra a t) ≤
       fitness capacity (loadAt mb rb b t)) ↔
    fitness capacity a ≤ fitness capacity b := by
  rw [exactRepairPreservesLoad ma ra a ha t,
      exactRepairPreservesLoad mb rb b hb t]