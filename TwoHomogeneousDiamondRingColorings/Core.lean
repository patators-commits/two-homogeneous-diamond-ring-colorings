module

public import TwoHomogeneousDiamondRingColorings.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

@[expose] public section

universe uV uC

/-- Every neighbour of `v` gets one of the two neighbourhood colours. -/
theorem colour_mem_pair {V : Type uV} {α : Type uC} (G : SimpleGraph V) (c : V → α)
    {v w : V} {p q : α} (himg : c '' G.neighborSet v = {p, q}) (hw : G.Adj v w) :
    c w = p ∨ c w = q := by
  have h : c w ∈ c '' G.neighborSet v := by
    first
    | exact ⟨w, hw, rfl⟩
    | exact Set.mem_image_of_mem c hw
  rw [himg] at h
  first
  | exact h
  | simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
  | simpa using h

/-- Sufficient condition for the neighbourhood image to be exactly `{p, q}`. -/
theorem image_eq_pair {V : Type uV} {α : Type uC} (G : SimpleGraph V) (c : V → α)
    {v u₁ u₂ : V} {p q : α} (hall : ∀ u : V, G.Adj v u → c u = p ∨ c u = q)
    (h₁ : G.Adj v u₁) (e₁ : c u₁ = p) (h₂ : G.Adj v u₂) (e₂ : c u₂ = q) :
    c '' G.neighborSet v = {p, q} := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h : c u = p ∨ c u = q := hall u hu
    first
    | exact h
    | simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
  · intro hz
    have hz' : z = p ∨ z = q := by
      first
      | exact hz
      | simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
    rcases hz' with rfl | rfl
    · exact ⟨u₁, h₁, e₁⟩
    · exact ⟨u₂, h₂, e₂⟩

/-- **Diamond lemma.** -/
theorem diamond_lemma {V : Type uV} {α : Type uC} (G : SimpleGraph V) (c : V → α)
    (hc : IsTwoHomColouring G c) {a x y b : V}
    (hxa : G.Adj x a) (hxy : G.Adj x y) (hxb : G.Adj x b)
    (hya : G.Adj y a) (hyb : G.Adj y b) : c a = c b := by
  obtain ⟨p, q, _, himg⟩ := hc.2 x
  have nay : c a ≠ c y := hc.1 a y hya.symm
  have nby : c b ≠ c y := hc.1 b y hyb.symm
  rcases colour_mem_pair G c himg hxa with h1 | h1 <;>
    rcases colour_mem_pair G c himg hxy with h2 | h2 <;>
    rcases colour_mem_pair G c himg hxb with h3 | h3 <;>
    (first
      | exact h1.trans h3.symm
      | exact absurd (h1.trans h2.symm) nay
      | exact absurd (h3.trans h2.symm) nby)

/-- **K4 obstruction.** -/
theorem no_twoHom_of_K4 {V : Type uV} {α : Type uC} (G : SimpleGraph V) (c : V → α)
    (hc : IsTwoHomColouring G c) {v a b d : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvd : G.Adj v d)
    (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d) : False := by
  obtain ⟨p, q, _, himg⟩ := hc.2 v
  have nab : c a ≠ c b := hc.1 a b hab
  have nad : c a ≠ c d := hc.1 a d had
  have nbd : c b ≠ c d := hc.1 b d hbd
  rcases colour_mem_pair G c himg hva with h1 | h1 <;>
    rcases colour_mem_pair G c himg hvb with h2 | h2 <;>
    rcases colour_mem_pair G c himg hvd with h3 | h3 <;>
    (first
      | exact nab (h1.trans h2.symm)
      | exact nad (h1.trans h3.symm)
      | exact nbd (h2.trans h3.symm))

theorem top_adj_of_ne {V : Type uV} {a b : V} (h : a ≠ b) :
    (⊤ : SimpleGraph V).Adj a b := by
  first
  | exact (SimpleGraph.top_adj a b).mpr h
  | exact h
  | simpa using h

/-- **K4 = C4#0 is an exception for every colour type.** -/
theorem K4_no_twoHom {α : Type uC} (c : Fin 4 → α) :
    ¬ IsTwoHomColouring (⊤ : SimpleGraph (Fin 4)) c := fun hc =>
  no_twoHom_of_K4 (⊤ : SimpleGraph (Fin 4)) c hc
    (top_adj_of_ne (by decide : (0 : Fin 4) ≠ 1))
    (top_adj_of_ne (by decide : (0 : Fin 4) ≠ 2))
    (top_adj_of_ne (by decide : (0 : Fin 4) ≠ 3))
    (top_adj_of_ne (by decide : (1 : Fin 4) ≠ 2))
    (top_adj_of_ne (by decide : (1 : Fin 4) ≠ 3))
    (top_adj_of_ne (by decide : (2 : Fin 4) ≠ 3))

/-! ## The family `R_n` -/

theorem ringD_adj {n : ℕ} {u v : Fin n × Fin 4} :
    (ringD n).Adj u v ↔ u ≠ v ∧ (rdRel n u v ∨ rdRel n v u) := by
  first
  | exact Iff.rfl
  | exact SimpleGraph.fromRel_adj _ _ _
  | exact SimpleGraph.fromRel_adj _ _

theorem ringD_adj_inner {n : ℕ} (i : Fin n) {r s : Fin 4} (hrs : r ≠ s)
    (h : rdInner r s = true ∨ rdInner s r = true) : (ringD n).Adj (i, r) (i, s) := by
  refine ringD_adj.mpr ⟨fun e => hrs (congrArg Prod.snd e), ?_⟩
  unfold rdRel
  rcases h with h | h
  · exact Or.inl (Or.inl ⟨rfl, h⟩)
  · exact Or.inr (Or.inl ⟨rfl, h⟩)

theorem rdPrev_val {n : ℕ} (i : Fin n) :
    (rdPrev i).val = if i.val = 0 then n - 1 else i.val - 1 := rfl

theorem rdPrev_succ {n : ℕ} (i : Fin n) : i.val = ((rdPrev i).val + 1) % n := by
  have hi := i.isLt
  rw [rdPrev_val]
  split_ifs with h
  · have e : n - 1 + 1 = n := by omega
    rw [e, Nat.mod_self]
    exact h
  · have e : i.val - 1 + 1 = i.val := by omega
    rw [e, Nat.mod_eq_of_lt hi]

theorem rdPrev_of_succ {n : ℕ} {i j : Fin n} (h : i.val = (j.val + 1) % n) :
    j = rdPrev i := by
  apply Fin.ext
  rw [rdPrev_val]
  have hj := j.isLt
  rcases Nat.lt_or_ge (j.val + 1) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    split_ifs with h0 <;> omega
  · have he : j.val + 1 = n := by omega
    rw [he, Nat.mod_self] at h
    split_ifs with h0 <;> omega

theorem ringD_adj_next {n : ℕ} (i : Fin n) : (ringD n).Adj (i, 3) (rdNext i, 0) := by
  refine ringD_adj.mpr ⟨fun e => (by decide : (3 : Fin 4) ≠ 0) (congrArg Prod.snd e), ?_⟩
  unfold rdRel
  exact Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)

theorem ringD_adj_prev {n : ℕ} (i : Fin n) : (ringD n).Adj (i, 0) (rdPrev i, 3) := by
  refine ringD_adj.mpr ⟨fun e => (by decide : (0 : Fin 4) ≠ 3) (congrArg Prod.snd e), ?_⟩
  unfold rdRel
  exact Or.inr (Or.inr ⟨rfl, rfl, rdPrev_succ i⟩)

/-! ### Role tables (finite, checked by `decide`) -/

theorem rd_ne_off : ∀ (t : Fin 3) (r s : Fin 4),
    (rdInner r s = true ∨ rdInner s r = true) → t + rdOff r ≠ t + rdOff s := by
  decide

set_option maxRecDepth 8000 in

theorem rd_link_facts : ∀ a b : Fin 3, a ≠ b →
    (b + rdOff 0 = rdP a 3 ∨ b + rdOff 0 = rdQ a 3) ∧
    (b + rdOff 3 = rdP a 0 ∨ b + rdOff 3 = rdQ a 0) ∧
    a + rdOff 3 ≠ b + rdOff 0 := by
  decide

set_option maxRecDepth 8000 in

theorem rd_pair_facts : ∀ (t : Fin 3) (r : Fin 4),
    rdP t r ≠ rdQ t r ∧
    r ≠ rdW1 r ∧ (rdInner r (rdW1 r) = true ∨ rdInner (rdW1 r) r = true) ∧
      t + rdOff (rdW1 r) = rdP t r ∧
    r ≠ rdW2 r ∧ (rdInner r (rdW2 r) = true ∨ rdInner (rdW2 r) r = true) ∧
      t + rdOff (rdW2 r) = rdQ t r ∧
    (∀ s : Fin 4, (rdInner r s = true ∨ rdInner s r = true) →
      t + rdOff s = rdP t r ∨ t + rdOff s = rdQ t r) := by
  decide

set_option maxRecDepth 8000 in

theorem rd_role_facts : ∀ r : Fin 4,
    rdW1 r ≠ rdW2 r ∧ r ≠ rdW1 r ∧ r ≠ rdW2 r ∧
    (rdInner r (rdW1 r) = true ∨ rdInner (rdW1 r) r = true) ∧
    (rdInner r (rdW2 r) = true ∨ rdInner (rdW2 r) r = true) ∧
    ∀ s : Fin 4, (rdInner r s = true ∨ rdInner s r = true) →
      s = rdW1 r ∨ s = rdW2 r ∨ ((r = 1 ∨ r = 2) ∧ s = 3) := by
  decide

theorem rd_fin2_no_three : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b ≠ d → False := by
  decide

/-! ### Every `R_n` is cubic -/

theorem ringD_cubic_at {n : ℕ} (i : Fin n) (r : Fin 4) (d : Fin n × Fin 4)
    (hd : (ringD n).Adj (i, r) d) (hd1 : (i, rdW1 r) ≠ d) (hd2 : (i, rdW2 r) ≠ d)
    (hI : r = 1 ∨ r = 2 → d = (i, 3)) (hF : r = 3 → d = (rdNext i, 0))
    (hB : r = 0 → d = (rdPrev i, 3)) :
    ∃ a b e : Fin n × Fin 4, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧
      (ringD n).Adj (i, r) a ∧ (ringD n).Adj (i, r) b ∧ (ringD n).Adj (i, r) e ∧
      ∀ u : Fin n × Fin 4, (ringD n).Adj (i, r) u → u = a ∨ u = b ∨ u = e := by
  obtain ⟨hw12, hr1, hr2, hi1, hi2, hall⟩ := rd_role_facts r
  refine ⟨(i, rdW1 r), (i, rdW2 r), d, fun e => hw12 (congrArg Prod.snd e), hd1, hd2,
    ringD_adj_inner i hr1 hi1, ringD_adj_inner i hr2 hi2, hd, ?_⟩
  rintro ⟨j, s⟩ hu
  rcases (ringD_adj.mp hu).2 with (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
  · have ej : j = i := (show i = j from h1).symm
    rw [ej]
    rcases hall s (Or.inl h2) with e | e | ⟨hr, e⟩
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact Or.inr (Or.inl rfl)
    · rw [e]; exact Or.inr (Or.inr (hI hr).symm)
  · have er : r = 3 := h1
    have es : s = 0 := h2
    have ej : j = rdNext i := Fin.ext h3
    refine Or.inr (Or.inr ?_)
    rw [hF er, es, ej]
  · have ej : j = i := h1
    rw [ej]
    rcases hall s (Or.inr h2) with e | e | ⟨hr, e⟩
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact Or.inr (Or.inl rfl)
    · rw [e]; exact Or.inr (Or.inr (hI hr).symm)
  · have es : s = 3 := h1
    have er : r = 0 := h2
    have e3 : i.val = (j.val + 1) % n := h3
    refine Or.inr (Or.inr ?_)
    rw [hB er, es, rdPrev_of_succ e3]

theorem ringD_cubic {n : ℕ} : ∀ v : Fin n × Fin 4, ∃ a b d : Fin n × Fin 4,
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ (ringD n).Adj v a ∧ (ringD n).Adj v b ∧ (ringD n).Adj v d ∧
    ∀ u : Fin n × Fin 4, (ringD n).Adj v u → u = a ∨ u = b ∨ u = d := by
  rintro ⟨i, r⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by revert r; decide
  rcases hr with rfl | rfl | rfl | rfl
  · exact ringD_cubic_at i 0 (rdPrev i, 3) (ringD_adj_prev i)
      (fun e => (by decide : rdW1 (0 : Fin 4) ≠ 3) (congrArg Prod.snd e))
      (fun e => (by decide : rdW2 (0 : Fin 4) ≠ 3) (congrArg Prod.snd e))
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => rfl)
  · exact ringD_cubic_at i 1 (i, 3) (ringD_adj_inner i (by decide) (by decide))
      (fun e => (by decide : rdW1 (1 : Fin 4) ≠ 3) (congrArg Prod.snd e))
      (fun e => (by decide : rdW2 (1 : Fin 4) ≠ 3) (congrArg Prod.snd e))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  · exact ringD_cubic_at i 2 (i, 3) (ringD_adj_inner i (by decide) (by decide))
      (fun e => (by decide : rdW1 (2 : Fin 4) ≠ 3) (congrArg Prod.snd e))
      (fun e => (by decide : rdW2 (2 : Fin 4) ≠ 3) (congrArg Prod.snd e))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  · exact ringD_cubic_at i 3 (rdNext i, 0) (ringD_adj_next i)
      (fun e => (by decide : rdW1 (3 : Fin 4) ≠ 0) (congrArg Prod.snd e))
      (fun e => (by decide : rdW2 (3 : Fin 4) ≠ 0) (congrArg Prod.snd e))
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))

/-! ### Necessary conditions on the whole family -/

/-- Diamond lemma on every member of the family, any colour type. -/
theorem ringD_tips {n : ℕ} {α : Type uC} (c : Fin n × Fin 4 → α)
    (hc : IsTwoHomColouring (ringD n) c) (i : Fin n) : c (i, 0) = c (i, 3) := by
  have hxa : (ringD n).Adj (i, 1) (i, 0) := ringD_adj_inner i (by decide) (by decide)
  have hxy : (ringD n).Adj (i, 1) (i, 2) := ringD_adj_inner i (by decide) (by decide)
  have hxb : (ringD n).Adj (i, 1) (i, 3) := ringD_adj_inner i (by decide) (by decide)
  have hya : (ringD n).Adj (i, 2) (i, 0) := ringD_adj_inner i (by decide) (by decide)
  have hyb : (ringD n).Adj (i, 2) (i, 3) := ringD_adj_inner i (by decide) (by decide)
  exact diamond_lemma (ringD n) c hc hxa hxy hxb hya hyb

/-- Two colours never suffice on any `R_n`, `n ≥ 1` (each diamond holds a triangle). -/
theorem ringD_needs_three {n : ℕ} (hn : 1 ≤ n) (c : Fin n × Fin 4 → Fin 2) :
    ¬ IsTwoHomColouring (ringD n) c := by
  intro hc
  have i : Fin n := ⟨0, by omega⟩
  have hax : (ringD n).Adj (i, 0) (i, 1) := ringD_adj_inner i (by decide) (by decide)
  have hay : (ringD n).Adj (i, 0) (i, 2) := ringD_adj_inner i (by decide) (by decide)
  have hxy : (ringD n).Adj (i, 1) (i, 2) := ringD_adj_inner i (by decide) (by decide)
  exact rd_fin2_no_three _ _ _ (hc.1 _ _ hax) (hc.1 _ _ hay) (hc.1 _ _ hxy)

/-! ### `R_1 = K4 = C4#0` -/

theorem ringD1_link : (ringD 1).Adj (0, 0) (0, 3) := by
  refine ringD_adj.mpr ⟨by decide, ?_⟩
  unfold rdRel
  exact Or.inr (Or.inr ⟨rfl, rfl, by decide⟩)

theorem ringD1_K4 :
    (ringD 1).Adj (0, 1) (0, 0) ∧ (ringD 1).Adj (0, 1) (0, 2) ∧ (ringD 1).Adj (0, 1) (0, 3) ∧
    (ringD 1).Adj (0, 0) (0, 2) ∧ (ringD 1).Adj (0, 0) (0, 3) ∧ (ringD 1).Adj (0, 2) (0, 3) :=
  ⟨ringD_adj_inner _ (by decide) (by decide), ringD_adj_inner _ (by decide) (by decide),
   ringD_adj_inner _ (by decide) (by decide), ringD_adj_inner _ (by decide) (by decide),
   ringD1_link, ringD_adj_inner _ (by decide) (by decide)⟩

set_option maxRecDepth 8000 in

/-- `R_1` is the complete graph on its 4 vertices, i.e. K4 = C4#0. -/
theorem ringD1_complete : ∀ u v : Fin 1 × Fin 4, u ≠ v → (ringD 1).Adj u v := by
  rintro ⟨i, r⟩ ⟨j, s⟩
  have hi : i = 0 := by
    first
    | exact Subsingleton.elim i 0
    | exact Fin.fin_one_eq_zero i
  have hj : j = 0 := by
    first
    | exact Subsingleton.elim j 0
    | exact Fin.fin_one_eq_zero j
  subst hi
  subst hj
  revert r s
  decide

theorem ringD_one_no_twoHom {α : Type uC} (c : Fin 1 × Fin 4 → α) :
    ¬ IsTwoHomColouring (ringD 1) c := by
  intro hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ringD1_K4
  exact no_twoHom_of_K4 (ringD 1) c hc h1 h2 h3 h4 h5 h6

/-! ### Sufficiency: explicit 3-colouring for every `n ≥ 2` -/

theorem ringD_proper {n : ℕ} (t : Fin n → Fin 3)
    (ht : ∀ i j : Fin n, j.val = (i.val + 1) % n → t i ≠ t j) :
    ∀ u w : Fin n × Fin 4, (ringD n).Adj u w → rdCol t u ≠ rdCol t w := by
  rintro ⟨i, r⟩ ⟨j, s⟩ huw
  show t i + rdOff r ≠ t j + rdOff s
  rcases (ringD_adj.mp huw).2 with (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
  · have ej : j = i := (show i = j from h1).symm
    rw [ej]
    exact rd_ne_off (t i) r s (Or.inl h2)
  · have er : r = 3 := h1
    have es : s = 0 := h2
    rw [er, es]
    exact (rd_link_facts (t i) (t j) (ht i j h3)).2.2
  · have ej : j = i := h1
    rw [ej]
    exact rd_ne_off (t i) r s (Or.inr h2)
  · have es : s = 3 := h1
    have er : r = 0 := h2
    rw [er, es]
    exact (rd_link_facts (t j) (t i) (ht j i h3)).2.2.symm

theorem ringD_nbhd {n : ℕ} (t : Fin n → Fin 3)
    (ht : ∀ i j : Fin n, j.val = (i.val + 1) % n → t i ≠ t j) (i : Fin n) (r : Fin 4) :
    ∀ u : Fin n × Fin 4, (ringD n).Adj (i, r) u →
      rdCol t u = rdP (t i) r ∨ rdCol t u = rdQ (t i) r := by
  obtain ⟨-, -, -, -, -, -, -, hall⟩ := rd_pair_facts (t i) r
  rintro ⟨j, s⟩ hu
  show t j + rdOff s = rdP (t i) r ∨ t j + rdOff s = rdQ (t i) r
  rcases (ringD_adj.mp hu).2 with (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
  · have ej : j = i := (show i = j from h1).symm
    rw [ej]
    exact hall s (Or.inl h2)
  · have er : r = 3 := h1
    have es : s = 0 := h2
    have e3 : j.val = (i.val + 1) % n := h3
    rw [er, es]
    exact (rd_link_facts (t i) (t j) (ht i j e3)).1
  · have ej : j = i := h1
    rw [ej]
    exact hall s (Or.inr h2)
  · have es : s = 3 := h1
    have er : r = 0 := h2
    have e3 : i.val = (j.val + 1) % n := h3
    rw [es, er]
    exact (rd_link_facts (t i) (t j) (ht j i e3).symm).2.1

/-- Any proper colouring `t` of the tip cycle `C_n` lifts to a 2-hom 3-colouring of `R_n`. -/
theorem ringD_twoHom_of {n : ℕ} (t : Fin n → Fin 3)
    (ht : ∀ i j : Fin n, j.val = (i.val + 1) % n → t i ≠ t j) :
    IsTwoHomColouring (ringD n) (rdCol t) := by
  refine ⟨ringD_proper t ht, ?_⟩
  rintro ⟨i, r⟩
  obtain ⟨hpq, hr1, hi1, he1, hr2, hi2, he2, -⟩ := rd_pair_facts (t i) r
  refine ⟨rdP (t i) r, rdQ (t i) r, hpq, ?_⟩
  exact image_eq_pair (ringD n) (rdCol t) (ringD_nbhd t ht i r)
    (ringD_adj_inner i hr1 hi1) he1 (ringD_adj_inner i hr2 hi2) he2

theorem rdTip_proper {n : ℕ} (hn : 2 ≤ n) :
    ∀ i j : Fin n, j.val = (i.val + 1) % n → rdTip n i ≠ rdTip n j := by
  intro i j hj
  have hi := i.isLt
  have hjl := j.isLt
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h] at hj
    unfold rdTip
    split_ifs <;> first | decide | (exfalso; omega)
  · have he : i.val + 1 = n := by omega
    rw [he, Nat.mod_self] at hj
    unfold rdTip
    split_ifs <;> first | decide | (exfalso; omega)

/-- **Record on the family:** for `n ≥ 1`, `R_n` is 2-homogeneously 3-colourable iff `n ≥ 2`. -/
theorem ringD_twoHom_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ c : Fin n × Fin 4 → Fin 3, IsTwoHomColouring (ringD n) c) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨c, hc⟩
    by_contra h
    obtain rfl : n = 1 := by omega
    exact ringD_one_no_twoHom c hc
  · intro h2
    exact ⟨rdCol (rdTip n), ringD_twoHom_of (rdTip n) (rdTip_proper h2)⟩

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
      ((∃ c : Fin n × Fin 4 → Fin 3, IsTwoHomColouring (ringD n) c) ↔ 2 ≤ n)) :=
  ⟨fun _ c => K4_no_twoHom c,
   fun _ c => ringD_one_no_twoHom c,
   ringD1_complete,
   fun _ => ringD_cubic,
   fun _ _ c hc i => ringD_tips c hc i,
   fun _ hn c => ringD_needs_three hn c,
   fun _ hn => ringD_twoHom_iff hn⟩
