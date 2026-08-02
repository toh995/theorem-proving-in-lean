variable (p q r : Prop)

-- commutativity of ∧ and ∨
example : p ∧ q ↔ q ∧ p := 
  Iff.intro
    (fun (hpq : p ∧ q) =>
      have hp : p := hpq.left
      have hq : q := hpq.right
      show q ∧ p from ⟨hq, hp⟩
    )
    (fun (hqp : q ∧ p) =>
      have hq : q := hqp.left
      have hp : p := hqp.right
      show p ∧ q from ⟨hp, hq⟩
    )

example : p ∨ q ↔ q ∨ p :=
  Iff.intro
    (fun (hpq : p ∨ q) =>
      hpq.elim
        (fun (hp : p) => show q ∨ p from Or.inr hp)
        (fun (hq : q) => show q ∨ p from Or.inl hq)
    )
    (fun (hqp : q ∨ p) =>
      hqp.elim
        (fun (hq : q) => show p ∨ q from Or.inr hq)
        (fun (hp : p) => show p ∨ q from Or.inl hp)
    )

-- associativity of ∧ and ∨
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  Iff.intro
    (fun (h : (p ∧ q) ∧ r) =>
      have hpq : p ∧ q := h.left
      have hp : p := hpq.left
      have hq : q := hpq.right
      have hr : r := h.right
      show p ∧ (q ∧ r) from ⟨hp, ⟨hq, hr⟩⟩ 
    )
    (fun (h : p ∧ (q ∧ r)) =>
      have hp : p := h.left
      have hqr : q ∧ r := h.right
      have hq : q := hqr.left
      have hr : r := hqr.right
      show (p ∧ q) ∧ r from ⟨⟨hp, hq⟩, hr⟩
    )

example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) :=
  Iff.intro
    (fun (h : (p ∨ q) ∨ r) =>
      h.elim
        (fun (hpq : p ∨ q) => 
          hpq.elim
            (fun (hp : p) => Or.inl hp)
            (fun (hq : q) => Or.inr (Or.inl hq))
        )
        (fun (hr : r) => Or.inr (Or.inr hr))
    )
    (fun (h : p ∨ (q ∨ r)) =>
      h.elim
        (fun (hp : p) => Or.inl (Or.inl hp))
        (fun (hqr : q ∨ r) =>
          hqr.elim
            (fun (hq : q) => Or.inl (Or.inr hq))
            (fun (hr : r) => Or.inr hr)
        )
    )

-- distributivity
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  Iff.intro
    (fun (h : p ∧ (q ∨ r)) =>
      have hp : p := h.left
      have hqr : q ∨ r := h.right
      hqr.elim
        (fun (hq : q) => Or.inl ⟨hp, hq⟩)
        (fun (hr : r) => Or.inr ⟨hp, hr⟩)
    )
    (fun (h : (p ∧ q) ∨ (p ∧ r)) =>
      h.elim
        (fun (hpq : p ∧ q) =>
          have hp : p := hpq.left
          have hq : q := hpq.right
          show p ∧ (q ∨ r) from ⟨hp, Or.inl hq⟩
        )
        (fun (hpr : p ∧ r) =>
          have hp : p := hpr.left
          have hr : r := hpr.right
          show p ∧ (q ∨ r) from ⟨hp, Or.inr hr⟩
        )
    )
  
example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  Iff.intro
    (fun (h : p ∨ (q ∧ r)) =>
      h.elim
        (fun (hp : p) => ⟨Or.inl hp, Or.inl hp⟩)
        (fun (hqr : q ∧ r) =>
          have hq : q := hqr.left
          have hr : r := hqr.right
          ⟨Or.inr hq, Or.inr hr⟩
        )
    )
    (fun (h : (p ∨ q) ∧ (p ∨ r)) =>
      have hpq : p ∨ q := h.left
      hpq.elim
        (fun (hp : p) => Or.inl hp)
        (fun (hq : q) =>
          have hpr : p ∨ r := h.right
          hpr.elim
            (fun (hp : p) => Or.inl hp)
            (fun (hr : r) => Or.inr ⟨hq, hr⟩)
        )
    )

-- other properties
example : (p → (q → r)) ↔ (p ∧ q → r) :=
  Iff.intro
    (fun (h : p → (q → r)) =>
      fun (hpq : p ∧ q) =>
        have hp : p := hpq.left
        have hq : q := hpq.right
        show r from h hp hq
    )
    (fun (h : p ∧ q → r) =>
      fun (hp : p) (hq : q) =>
        show r from h ⟨hp, hq⟩
    )
  
example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) :=
  Iff.intro
    (fun (h : (p ∨ q) → r) =>
      And.intro
        (fun (hp : p) => h (Or.inl hp))
        (fun (hq : q) => h (Or.inr hq))
    )
    (fun (h : (p → r) ∧ (q → r)) =>
      fun (hpq : p ∨ q) =>
        hpq.elim
          (fun (hp : p) => h.left hp)
          (fun (hq : q) => h.right hq)
    )
  
example : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  Iff.intro
    (fun (h : ¬(p ∨ q)) =>
      And.intro
        (fun (hp : p) => h (Or.inl hp))
        (fun (hq : q) => h (Or.inr hq))
    )
    (fun (h : ¬p ∧ ¬q) =>
      fun (hpq : p ∨ q) =>
        hpq.elim
          (fun (hp : p) => h.left hp)
          (fun (hq : q) => h.right hq)
    )
  
example : ¬p ∨ ¬q → ¬(p ∧ q) :=
  fun (h : ¬p ∨ ¬q) =>
    h.elim
      (fun (hnp : ¬p) =>
        fun (hpq : p ∧ q) => hnp hpq.left
      )
      (fun (hnq : ¬q) =>
        fun (hpq : p ∧ q) => hnq hpq.right
      )
  
example : ¬(p ∧ ¬p) :=
  fun (h : p ∧ ¬p) =>
    have hp : p := h.left
    have hnp : ¬p := h.right
    show False from hnp hp
  
example : p ∧ ¬q → ¬(p → q) :=
  fun (h : p ∧ ¬q) =>
    have hp : p := h.left
    have hnq : ¬q := h.right
    fun (hpq : p → q) =>
      have hq : q := hpq hp
      show False from hnq hq
  
example : ¬p → (p → q) :=
  fun (hnp : ¬p) =>
    fun (hp : p) =>
      have f : False := hnp hp
      f.elim
  
example : (¬p ∨ q) → (p → q) :=
  fun (h : ¬p ∨ q) =>
    h.elim
      (fun (hnp : ¬p) =>
        fun (hp : p) => False.elim (hnp hp)
      )
      (fun (hq : q) =>
        fun (_ : p) => hq
      )
  
example : p ∨ False ↔ p :=
  Iff.intro
    (fun (h : p ∨ False) =>
      h.elim
        (fun (hp : p) => hp)
        (fun (f : False) => f.elim)
    )
    (fun (hp : p) => Or.inl hp)
  
example : p ∧ False ↔ False :=
  Iff.intro
    (fun (h : p ∧ False) => h.right)
    (fun (f : False) => f.elim)
  
example : (p → q) → (¬q → ¬p) :=
  fun (hpq : p → q) =>
    fun (hnq : ¬q) =>
      fun (hp : p) =>
        have hq : q := hpq hp
        absurd hq hnq 

example : ¬(p ↔ ¬p) :=
  fun (h : p ↔ ¬p) =>
    have hnp : ¬p := fun (hp : p) => absurd hp (h.mp hp)
    have hp : p := h.mpr hnp
    absurd hp hnp

-- Classical Logic
open Classical

variable (p q r : Prop)

example : (p → q ∨ r) → ((p → q) ∨ (p → r)) :=
  fun (h : p → q ∨ r) =>
    Or.elim (em q)
      (fun (hq : q) => 
        suffices hpq : p → q from Or.inl hpq
        fun (_ : p) => hq
      )
      (fun (hnq : ¬q) =>
        suffices hpr : p → r from Or.inr hpr
        fun (hp : p) =>
          Or.elim (h hp)
            (fun (hq : q) => absurd hq hnq)
            (fun (hr : r) => hr)
      )
  
example : ¬(p ∧ q) → ¬p ∨ ¬q :=
  fun (h : ¬(p ∧ q)) =>
    Or.elim (em p)
      (fun (hp : p) =>
        suffices hnq : ¬q from Or.inr hnq
        Or.elim (em q)
          (fun (hq : q) =>
            False.elim (h ⟨hp, hq⟩)
          )
          (fun (hnq : ¬q) => hnq)
      )
      (fun (hnp : ¬p) => Or.inl hnp)
  
example : ¬(p → q) → p ∧ ¬q :=
  fun (hnpq : ¬(p → q)) =>
    Or.elim (em p)
      (fun (hp : p) =>
        Or.elim (em q)
          (fun (hq : q) =>
            have hpq : p → q := fun (_ : p) => hq
            absurd hpq hnpq
          )
          (fun (hnq : ¬q) => ⟨hp, hnq⟩)
      )
      (fun (hnp : ¬p) =>
        have hpq : p → q := fun (hp : p) => absurd hp hnp
        absurd hpq hnpq
      )

example : (p → q) → (¬p ∨ q) :=
  fun (hpq : p → q) =>
    Or.elim (em p)
      (fun (hp : p) =>
        have hq : q := hpq hp
        Or.inr hq
      )
      (fun (hnp : ¬p) => Or.inl hnp)
  
example : (¬q → ¬p) → (p → q) :=
  fun (hcontra : ¬q → ¬p) =>
    Or.elim (em q)
      (fun (hq : q) => fun (_ : p) => hq)
      (fun (hnq : ¬q) =>
        fun (hp : p) => absurd hp (hcontra hnq)
      )

example : p ∨ ¬p := em p

example : (((p → q) → p) → p) :=
  fun (h : (p → q) → p) =>
    byContradiction
      (fun (hnp : ¬p) =>
        have hpq : p → q := fun (hp : p) => absurd hp hnp
        have hp : p := h hpq
        absurd hp hnp
      )
