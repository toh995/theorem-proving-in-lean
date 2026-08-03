section Exercise02
  example (p q r : Prop) (hp : p)
          : (p ∨ q ∨ r) ∧ (q ∨ p ∨ r) ∧ (q ∨ r ∨ p) := by
    repeat (first | apply And.intro | apply Or.inl; assumption | apply Or.inr | assumption)
end Exercise02

section Ch03Exercises
  section
    variable (p q r : Prop)

    -- commutativity of ∧ and ∨
    example : p ∧ q ↔ q ∧ p := by
      constructor
      case mp =>
        intro ⟨hp, hq⟩
        exact ⟨hq, hp⟩
      case mpr =>
        intro ⟨hq, hp⟩
        exact ⟨hp, hq⟩

    example : p ∨ q ↔ q ∨ p := by
      constructor
      case mp =>
        intro
        | Or.inl hp => exact Or.inr hp
        | Or.inr hq => exact Or.inl hq
      case mpr =>
        intro
        | Or.inl hq => exact Or.inr hq
        | Or.inr hp => exact Or.inl hp

    -- associativity of ∧ and ∨
    example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) := by
      constructor
      case mp =>
        intro ⟨⟨hp, hq⟩, hr⟩
        exact ⟨hp, ⟨hq, hr⟩⟩
      case mpr =>
        intro ⟨hp, ⟨hq, hr⟩⟩
        exact ⟨⟨hp, hq⟩, hr⟩

    example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) := by
      constructor
      case mp =>
        intro
        | Or.inl (Or.inl hp) => exact Or.inl hp
        | Or.inl (Or.inr hq) => exact Or.inr (Or.inl hq)
        | Or.inr hr => exact Or.inr (Or.inr hr)
      case mpr =>
        intro
        | Or.inl hp => exact Or.inl (Or.inl hp)
        | Or.inr (Or.inl hq) => exact Or.inl (Or.inr hq)
        | Or.inr (Or.inr hr) => exact Or.inr hr

    -- distributivity
    example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
      constructor
      case mp =>
        intro
        | ⟨hp, Or.inl hq⟩ => exact Or.inl ⟨hp, hq⟩
        | ⟨hp, Or.inr hr⟩ => exact Or.inr ⟨hp, hr⟩
      case mpr =>
        intro
        | Or.inl ⟨hp, hq⟩ => exact ⟨hp, Or.inl hq⟩
        | Or.inr ⟨hp, hr⟩ => exact ⟨hp, Or.inr hr⟩

    example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
      constructor
      case mp =>
        intro
        | Or.inl hp => exact ⟨Or.inl hp, Or.inl hp⟩
        | Or.inr ⟨hq, hr⟩ => exact ⟨Or.inr hq, Or.inr hr⟩
      case mpr =>
        intro
        | ⟨Or.inl hp, _⟩ => exact Or.inl hp
        | ⟨_, Or.inl hp⟩ => exact Or.inl hp
        | ⟨Or.inr hq, Or.inr hr⟩ => exact Or.inr ⟨hq, hr⟩

    -- other properties
    example : (p → (q → r)) ↔ (p ∧ q → r) := by
      constructor
      case mp =>
        intro h
        intro ⟨hp, hq⟩
        apply h <;> assumption
      case mpr =>
        intro h
        intro hp hq
        exact h ⟨hp, hq⟩

    example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) := by
      constructor
      case mp =>
        intro h
        constructor
        . intro hp
          apply h; exact Or.inl hp
        . intro hq
          apply h; exact Or.inr hq
      case mpr =>
        intro ⟨hpr, hqr⟩
        intro
        | Or.inl hp => exact hpr hp
        | Or.inr hq => exact hqr hq

    example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := by
      constructor
      case mp =>
        intro h
        constructor
        . intro hp; apply h; simp [*]
        . intro hq; apply h; simp [*]
      case mpr =>
        intro ⟨hnp, hnq⟩
        intro
        | Or.inl hp => contradiction
        | Or.inr hq => contradiction

    example : ¬p ∨ ¬q → ¬(p ∧ q) := by
      intro h
      intro ⟨hp, hq⟩
      cases h <;> contradiction

    example : ¬(p ∧ ¬p) := by
      intro ⟨hp, hnp⟩
      contradiction

    example : p ∧ ¬q → ¬(p → q) := by
      intro ⟨hp, hnq⟩
      intro hpq
      have : q := hpq hp
      contradiction

    example : ¬p → (p → q) := by
      intro hnp hp
      contradiction

    example : (¬p ∨ q) → (p → q) := by
      intro h
      intro hp
      cases h
      . contradiction
      . assumption

    example : p ∨ False ↔ p := by
      constructor
      case mp =>
        intro h
        cases h
        . assumption
        . contradiction
      case mpr =>
        intro hp; simp [*]

    example : p ∧ False ↔ False := by
      constructor
      . intro ⟨_, h⟩; contradiction
      . intro h; contradiction

    example : (p → q) → (¬q → ¬p) := by
      intro hpq
      intro hnq
      intro hp
      have : q := hpq hp
      contradiction
  end

  section
    open Classical

    variable (p q r : Prop)

    example : (p → q ∨ r) → ((p → q) ∨ (p → r)) := by
      intro h
      cases (em q)
      . simp [*]
      . apply Or.inr
        intro hp
        cases (h hp)
        . contradiction
        . assumption

    example : ¬(p ∧ q) → ¬p ∨ ¬q := by
      intro h
      cases (em p)
      . cases (em q)
        . have : p ∧ q := by simp [*]
          contradiction
        . simp [*]
      . simp [*]

    example : ¬(p → q) → p ∧ ¬q := by
      intro h
      cases (em p) <;> cases (em q)
      any_goals simp [*]
      all_goals (
        have : p → q := by simp [*]
        contradiction
      )

    example : (p → q) → (¬p ∨ q) := by
      intro hpq; cases (em p) <;> simp [*]

    example : (¬q → ¬p) → (p → q) := by
      intro hcontra hp
      cases (em q) with
      | inl _ => assumption
      | inr hnq =>
        have := hcontra hnq
        contradiction

    example : p ∨ ¬p := by exact em p

    example : (((p → q) → p) → p) := by
      intro h
      cases (em p)
      . assumption
      . have : p → q := by simp [*]
        simp [*]
  end
end Ch03Exercises

section Ch04Exercises
  section Exercise01
    variable (α : Type) (p q : α → Prop)

    example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) := by
      constructor
      case mp =>
        intro h
        constructor
          <;> intro x
          <;> have : p x ∧ q x := h x
          <;> simp [*]
      case mpr =>
        intro ⟨hp, hq⟩
        intro x
        have : p x := hp x
        have : q x := hq x
        simp [*]

    example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) := by
      intro hpq hp
      intro x
      exact hpq x (hp x)

    example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x := by
      intro h
      intro x
      cases h <;> simp [*]
  end Exercise01

  section Exercise02
    variable (α : Type) (p q : α → Prop)
    variable (r : Prop)

    section
    set_option linter.unusedVariables false
    example : α → ((∀ x : α, r) ↔ r) := by
      intro x
      constructor
      . intro h; exact h x
      . intro hr; intro x; assumption
    end

    section
    open Classical
    example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r := by
      constructor
      . intro h
        cases (em r)
        . simp [*]
        . apply Or.inl
          intro x
          cases (h x)
          . assumption
          . contradiction
      . intro h
        cases h with
        | inl h => intro x; have := h x; simp [*]
        | inr _ => intro x; simp [*]
    end

    example : (∀ x, r → p x) ↔ (r → ∀ x, p x) := by
      constructor
      case mp =>
        intro h hr x
        have := h x
        simp [*]
      case mpr =>
        intro h x hr
        simp [*]
  end Exercise02

  section Exercise03
    variable (men : Type) (barber : men)
    variable (shaves : men → men → Prop)

    example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False := by
      have hnshaves : ¬shaves barber barber := by
        intro hshaves
        have hnshaves := (h barber).mp hshaves
        contradiction
      have hshaves : shaves barber barber := by
        exact (h barber).mpr hnshaves
      contradiction
  end Exercise03

  section Exercise05
    open Classical

    variable (α : Type) (p q : α → Prop)
    variable (r : Prop)

    section
    set_option linter.unusedVariables false
    example : (∃ x : α, r) → r := by
      intro ⟨x, hr⟩; exact hr

    example (a : α) : r → (∃ x : α, r) := by
      intro hr; exists a
    end

    example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r := by
      constructor
      case mp =>
        intro ⟨x, h⟩
        constructor
        . exists x; simp [*]
        . simp [*]
      case mpr =>
        intro ⟨⟨x, hpx⟩, hr⟩
        exists x

    example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := by
      constructor
      case mp =>
        intro ⟨x, h⟩
        cases h
        . apply Or.inl; exists x
        . apply Or.inr; exists x
      case mpr =>
        intro
        | Or.inl ⟨x, hpx⟩ => exists x; simp [*]
        | Or.inr ⟨x, hqx⟩ => exists x; simp [*]

    example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := by
      constructor
      case mp =>
        intro hp
        intro ⟨x, hnp⟩
        have := hp x
        contradiction
      case mpr =>
        intro h
        intro x
        cases (em (p x))
        . assumption
        . have : ∃ x, ¬ p x := by exists x
          contradiction

    example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := by
      constructor
      case mp =>
        intro ⟨x, hpx⟩
        intro h
        have := h x
        contradiction
      case mpr =>
        intro h
        cases (em (∃ x, p x))
        . assumption
        . have : ∀ (x : α), ¬p x := by
            intro x
            cases (em (p x))
            . have : ∃ x, p x := by exists x
              contradiction
            . assumption
          contradiction

    example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := by
      constructor
      case mp =>
        intro h x hnpx
        have : ∃ x, p x := by exists x
        contradiction
      case mpr =>
        intro h
        intro ⟨x, hpx⟩
        have := h x
        contradiction

    example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := by
      constructor
      case mp =>
        intro h
        cases (em (∃ x, ¬ p x))
        . assumption
        . have : ∀ x, p x := by
            intro x
            cases (em (p x))
            . assumption
            . have : ∃ x, ¬p x := by exists x
              contradiction
          contradiction
      case mpr =>
        intro ⟨x, hnpx⟩
        intro h
        have := h x
        contradiction

    example : (∀ x, p x → r) ↔ (∃ x, p x) → r := by
      constructor
      case mp =>
        intro h
        intro ⟨x, hpx⟩
        have := h x
        simp [*]
      case mpr =>
        intro h x hpx
        have := h ⟨x, hpx⟩
        assumption

    example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := by
      constructor
      case mp =>
        intro ⟨x, h1⟩
        intro h2
        have := h2 x
        simp [*]
      case mpr =>
        intro h
        cases (em (∀ x, p x))
        . exists a; simp [*]
        . cases (em (∃ x, p x → r))
          . assumption
          . have : ∀ x, p x := by
              intro x
              cases (em (p x))
              . assumption
              . have : ∃ x, p x → r := by
                  exists x; intro hpx; contradiction
                contradiction
            contradiction

    example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := by
      constructor
      case mp =>
        intro ⟨x, h⟩ hr
        exists x
        simp [*]
      case mpr =>
        intro h
        cases (em r) with
        | inl hr =>
          match h hr with
          | ⟨x, hpx⟩ => exists x; simp [*]
        | inr _ =>
          exists a
          intro hr
          contradiction
  end Exercise05
end Ch04Exercises
