module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

@[expose] public section

universe uV uC

/-- Proper colouring such that every open neighbourhood sees exactly two colours. -/
def IsTwoHomColouring {V : Type uV} {α : Type uC} (G : SimpleGraph V) (c : V → α) : Prop :=
  (∀ u w : V, G.Adj u w → c u ≠ c w) ∧
  ∀ v : V, ∃ p q : α, p ≠ q ∧ c '' G.neighborSet v = {p, q}

/-- Inner diamond edges on roles a=0, x=1, y=2, b=3. -/
def rdInner (r s : Fin 4) : Bool :=
  match r.val, s.val with
  | 0, 1 => true | 0, 2 => true | 1, 2 => true | 1, 3 => true | 2, 3 => true
  | _, _ => false

def rdRel (n : ℕ) (u v : Fin n × Fin 4) : Prop :=
  (u.1 = v.1 ∧ rdInner u.2 v.2 = true) ∨
  (u.2 = 3 ∧ v.2 = 0 ∧ v.1.val = (u.1.val + 1) % n)

/-- `R_n`: ring of `n` diamonds. -/
def ringD (n : ℕ) : SimpleGraph (Fin n × Fin 4) := SimpleGraph.fromRel (rdRel n)

instance rdRelDec (n : ℕ) (u v : Fin n × Fin 4) : Decidable (rdRel n u v) :=
  inferInstanceAs (Decidable ((u.1 = v.1 ∧ rdInner u.2 v.2 = true) ∨
    (u.2 = 3 ∧ v.2 = 0 ∧ v.1.val = (u.1.val + 1) % n)))

instance ringDDecAdj (n : ℕ) (u v : Fin n × Fin 4) : Decidable ((ringD n).Adj u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ (rdRel n u v ∨ rdRel n v u)))

def rdNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def rdPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by
    have := i.isLt
    split <;> omega⟩

def rdOff (r : Fin 4) : Fin 3 :=
  match r.val with
  | 1 => 1 | 2 => 2 | _ => 0

def rdP (t : Fin 3) (r : Fin 4) : Fin 3 :=
  match r.val with
  | 1 => t | 2 => t | _ => t + 1

def rdQ (t : Fin 3) (r : Fin 4) : Fin 3 :=
  match r.val with
  | 1 => t + 2 | 2 => t + 1 | _ => t + 2

def rdW1 (r : Fin 4) : Fin 4 :=
  match r.val with
  | 1 => 0 | 2 => 0 | _ => 1

def rdW2 (r : Fin 4) : Fin 4 :=
  match r.val with
  | 2 => 1 | _ => 2

set_option maxRecDepth 8000 in

/-- Colouring of a diamond from its tip colour `t i`: a,b ↦ t, x ↦ t+1, y ↦ t+2. -/
def rdCol {n : ℕ} (t : Fin n → Fin 3) (u : Fin n × Fin 4) : Fin 3 := t u.1 + rdOff u.2

/-- Proper 3-colouring of the tip cycle: alternate 0/1, last tip gets 2 when `n` is odd. -/
def rdTip (n : ℕ) (i : Fin n) : Fin 3 :=
  if i.val + 1 = n then (if n % 2 = 1 then 2 else 1) else (if i.val % 2 = 0 then 0 else 1)

/-- **Record on the family:** for `n ≥ 1`, `R_n` is 2-homogeneously 3-colourable iff `n ≥ 2`. -/
theorem ringD_twoHom_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ c : Fin n × Fin 4 → Fin 3, IsTwoHomColouring (ringD n) c) ↔ 2 ≤ n := by
  sorry

/-- **Matboy core, bundled — quantified over the whole family `R_n`.** -/
theorem matboy_core :
    (∀ (α : Type) (c : Fin 4 → α), ¬ IsTwoHomColouring (⊤ : SimpleGraph (Fin 4)) c) ∧
    (∀ (α : Type) (c : Fin 1 × Fin 4 → α), ¬ IsTwoHomColouring (ringD 1) c) ∧
    (∀ u v : Fin 1 × Fin 4, u ≠ v → (ringD 1).Adj u v) ∧
    (∀ n : ℕ, ∀ v : Fin n × Fin 4, ∃ a b d : Fin n × Fin 4,
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      (ringD n).Adj v a ∧ (ringD n).Adj v b ∧ (ringD n).Adj v d ∧
      ∀ u : Fin n × Fin 4, (ringD n).Adj v u → u = a ∨ u = b ∨ u = d) ∧
    (∀ n : ℕ, ∀ (α : Type) (c : Fin n × Fin 4 → α), IsTwoHomColouring (ringD n) c →
      ∀ i : Fin n, c (i, 0) = c (i, 3)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ c : Fin n × Fin 4 → Fin 2, ¬ IsTwoHomColouring (ringD n) c) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((∃ c : Fin n × Fin 4 → Fin 3, IsTwoHomColouring (ringD n) c) ↔ 2 ≤ n)) := by
  sorry
