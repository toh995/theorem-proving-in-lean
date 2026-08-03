section Exercise01
  variable (α : Type) (p q : α → Prop)

  example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
    Iff.intro
      (fun (h : ∀ x, p x ∧ q x) =>
        And.intro
          (fun x => (h x).left)
          (fun x => (h x).right)
      )
      (fun (h : (∀ x, p x) ∧ (∀ x, q x)) =>
        fun x => ⟨h.left x, h.right x⟩
      )
    
  example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) :=
    fun (hpq : ∀ x, p x → q x) (hp : ∀ x, p x) =>
      fun x => (hpq x) (hp x)

  example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x :=
    fun (h : (∀ x, p x) ∨ (∀ x, q x)) =>
      fun x =>
        Or.elim h
          (fun (hp : ∀ x, p x) => Or.inl (hp x))
          (fun (hq : ∀ x, q x) => Or.inr (hq x))
end Exercise01

section Exercise02
  variable (α : Type) (p q : α → Prop)
  variable (r : Prop)

  section
  set_option linter.unusedVariables false
  example : α → ((∀ x : α, r) ↔ r) :=
    fun (x : α) =>
      Iff.intro
        (fun (h : ∀ x : α, r) => h x)
        (fun (hr : r) => fun x => hr)
  end
  
  section
  open Classical
  example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r :=
    Iff.intro
      (fun (h : ∀ x, p x ∨ r) =>
        Or.elim (em r)
          (fun (hr : r) => Or.inr hr)
          (fun (hnr : ¬r) =>
            suffices hxp : ∀ x, p x from Or.inl hxp
            fun x =>
              Or.elim (h x)
                (fun (hp : p x) => hp)
                (fun (hr : r) => absurd hr hnr)
          )
      )
      (fun (h : (∀ x, p x) ∨ r) =>
        fun x =>
          Or.elim h
            (fun (hp : ∀ x, p x) => Or.inl (hp x))
            (fun (hr : r) => Or.inr hr)
      )
  end
  
  example : (∀ x, r → p x) ↔ (r → ∀ x, p x) :=
    Iff.intro
      (fun (h : ∀ x, r → p x) =>
        fun (hr : r) =>
          fun x =>
            (h x) hr
      )
      (fun (h : r → ∀ x, p x) =>
        fun x =>
          fun (hr : r) => (h hr) x
      )
end Exercise02

section Exercise03
  variable (men : Type) (barber : men)
  variable (shaves : men → men → Prop)

  example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False :=
    have hcontra : shaves barber barber ↔ ¬shaves barber barber := h barber
    have hnshaves : ¬shaves barber barber :=
      fun (hshaves : shaves barber barber) => absurd hshaves (hcontra.mp hshaves)
    have hshaves : shaves barber barber := hcontra.mpr hnshaves
    absurd hshaves hnshaves
end Exercise03

section Exercise04
  def even (n : Nat) : Prop := ∃ (k : Nat), n = 2*k

  def prime (n : Nat) : Prop :=
    ∀ (a b : Nat),
    a * b = n →
    (a = n ∧ b = 1) ∨ (a = 1 ∧ b = n)

  def infinitely_many_primes : Prop :=
    ∀ n, prime n → ∃ m, prime m ∧ m > n

  def Fermat_prime (n : Nat) : Prop :=
    prime n ∧ (∃ k, k > 0 ∧ n = 2^k + 1)

  def infinitely_many_Fermat_primes : Prop :=
    ∀ n, Fermat_prime n → ∃ m, Fermat_prime m ∧ m > n

  def goldbach_conjecture : Prop :=
    ∀ n, (even n ∧ n > 2) → (∃ a b, n = a + b ∧ prime a ∧ prime b)
    
  def Goldbach's_weak_conjecture : Prop :=
    ∀ n, (¬even n ∧ n > 5) → (∃ a b c, n = a + b + c ∧ prime a ∧ prime b ∧ prime c)

  def Fermat's_last_theorem : Prop :=
    ¬(∃ a b c n, a^n + b^n = c^n ∧ a > 0 ∧ b > 0 ∧ c > 0 ∧ n > 2)
end Exercise04

section Exercise05
  open Classical
  set_option linter.unusedVariables false

  variable (α : Type) (p q : α → Prop)
  variable (r : Prop)

  example : (∃ x : α, r) → r :=
    fun ⟨_, hr⟩ => hr
  
  example (a : α) : r → (∃ x : α, r) :=
    fun (hr : r) => ⟨a, hr⟩
  
  example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r :=
    Iff.intro
      (fun ⟨x, hpx, hr⟩ => ⟨⟨x, hpx⟩, hr⟩)
      (fun ⟨⟨x, hpx⟩, hr⟩ => ⟨x, hpx, hr⟩)
  
  example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
    Iff.intro
      (fun ⟨x, hpqx⟩ =>
        Or.elim hpqx
          (fun (hpx : p x) => Or.inl ⟨x, hpx⟩)
          (fun (hqx : q x) => Or.inr ⟨x, hqx⟩)
      )
      (fun (h : (∃ x, p x) ∨ (∃ x, q x)) =>
        Or.elim h
          (fun ⟨x, hpx⟩ => ⟨x, Or.inl hpx⟩)
          (fun ⟨x, hqx⟩ => ⟨x, Or.inr hqx⟩)
      )

  example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) :=
    Iff.intro
      (fun (h1 : ∀ x, p x) =>
        fun (h2 : ∃ x, ¬ p x) =>
          let ⟨x, hnpx⟩ := h2
          absurd (h1 x) hnpx
      )
      (fun (h : ¬ (∃ x, ¬ p x)) =>
        fun x =>
          byContradiction
            (fun (hnpx : ¬ p x) =>
              have : ∃ x, ¬ p x := ⟨x, hnpx⟩
              absurd this h
            )
      )
  
  example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) :=
    Iff.intro
      (fun ⟨x, hpx⟩ =>
        fun (h : ∀ x, ¬ p x) =>
          absurd hpx (h x)
      )
      (fun (h1 : ¬ (∀ x, ¬ p x)) =>
        byContradiction
          (fun (h2 : ¬ (∃ x, p x)) =>
            suffices h3 : ∀ x, ¬ p x from absurd h3 h1
            fun x =>
              Or.elim (em (p x))
                (fun (hpx : p x) =>
                  have : ∃ x, p x := ⟨x, hpx⟩
                  absurd this h2
                )
                (fun (hnpx : ¬ p x) => hnpx)
          )
      )
  
  example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) :=
    Iff.intro
      (fun (h : ¬ ∃ x, p x) =>
        fun x =>
          fun (hpx : p x) =>
            have : ∃ x, p x := ⟨x, hpx⟩
            absurd this h
      )
      (fun (h1 : ∀ x, ¬ p x) =>
        fun (h2 : ∃ x, p x) =>
          let ⟨x, hpx⟩ := h2
          absurd hpx (h1 x)
      )
  
  example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) :=
    Iff.intro
      (fun (h1 : ¬ ∀ x, p x) =>
        byContradiction
          (fun (h2 : ¬(∃ x, ¬ p x)) =>
            suffices h3 : ∀ x, p x from absurd h3 h1
            fun x =>
              Or.elim (em (p x))
                (fun (hpx : p x) => hpx)
                (fun (hnpx : ¬ p x) =>
                  have : ∃ x, ¬ p x := ⟨x, hnpx⟩
                  absurd this h2
                )
          )
      )
      (fun (h1 : ∃ x, ¬ p x) =>
        let ⟨x, hnpx⟩ := h1
        fun (h2 : ∀ x, p x) =>
          absurd (h2 x) hnpx
      )

  example : (∀ x, p x → r) ↔ (∃ x, p x) → r :=
    Iff.intro
      (fun (h1 : ∀ x, p x → r) =>
        fun (h2 : ∃ x, p x) =>
          let ⟨x, hpx⟩ := h2
          h1 x hpx
      )
      (fun (h : (∃ x, p x) → r) =>
        fun x (hpx : p x) =>
          h ⟨x, hpx⟩
      )
  
  example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r :=
    Iff.intro
      (fun (h1 : ∃ x, p x → r) =>
        let ⟨x, h⟩ := h1
        fun (h2 : (∀ x, p x)) =>
          h (h2 x)
      )
      (fun (h1 : (∀ x, p x) → r) =>
        byCases
          (fun (h2 : ∀ x, p x) =>
            suffices h3 : p a → r from ⟨a, h3⟩
            fun (_ : p a) => h1 h2
          )
          (fun (h2 : ¬(∀ x, p x)) =>
            byContradiction
              (fun (h3 : ¬(∃ x, p x → r)) =>
                suffices h4 : ∀ x, p x from absurd h4 h2
                fun x =>
                  byContradiction
                    (fun (hnpx : ¬p x) =>
                      have : p x → r := fun (hpx : p x) => absurd hpx hnpx
                      have : ∃ x, p x → r := ⟨x, this⟩
                      absurd this h3
                    )
              )
          )
      )
  
  example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) :=
    Iff.intro
      (fun ⟨x, h⟩ =>
        fun (hr : r) =>
          ⟨x, h hr⟩
      )
      (fun (h : r → ∃ x, p x) =>
        Or.elim (em r)
          (fun (hr : r) =>
            let ⟨x, hpx⟩ := h hr
            ⟨x, fun (_ : r) => hpx⟩
          )
          (fun (hnr : ¬r) =>
            ⟨a, fun (hr : r) => absurd hr hnr⟩
          )
      )
end Exercise05
