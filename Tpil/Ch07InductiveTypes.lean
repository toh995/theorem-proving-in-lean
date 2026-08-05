namespace Section01
  def and (b₁ b₂: Bool) : Bool :=
    match b₁ with
    | true => b₂
    | false => false

  def or (b₁ b₂ : Bool) : Bool :=
    match b₁ with
    | true => true
    | false => b₂

  def not (b : Bool) : Bool :=
    match b with
    | true => false
    | false => true

  example : ∀ (b : Bool), not (not b) = b := by
    intro b; cases b <;> rfl

  example : ∀ (b : Bool), or b (not b) = true := by
    intro b; cases b <;> rfl

  example : ∀ (b₁ b₂ : Bool), not (or b₁ b₂) = and (not b₁) (not b₂) := by
    intro b₁ b₂
    cases b₁ <;> rfl

  example : ∀ (b₁ b₂ : Bool), not (and b₁ b₂) = or (not b₁) (not b₂) := by
    intro b₁ b₂
    cases b₁ <;> rfl
end Section01

section Section02
  def composePartial (g : β → Option γ) (f : α → Option β) (a : α) : Option γ :=
    match f a with
    | none => none
    | some b => g b

  example :
    ∀ (a : α) (b : β) (c : γ) (f : α → Option β) (g : β → Option γ),
    f a = some b →
    g b = some c →
    composePartial g f a = some c := by
      intro a b c f g
      intro h1 h2
      simp [composePartial]
      rw [h1]
      simp
      rw [h2]
      
  example :
    ∀ (a : α) (b : β) (f : α → Option β) (g : β → Option γ),
    f a = some b →
    g b = none →
    composePartial g f a = none := by
      intro a b f g
      intro h1 h2
      simp [composePartial]
      rw [h1]
      simp
      rw [h2]
      
  example :
    ∀ (a : α) (f : α → Option β) (g : β → Option γ),
    f a = none →
    composePartial g f a = none := by
      intro a f g
      intro h1
      simp [composePartial]
      rw [h1]

  example : Inhabited Bool := Inhabited.mk true
  
  example : Inhabited Nat := Inhabited.mk 0

  example : Inhabited α → Inhabited β → Inhabited (α × β) :=
    fun (Inhabited.mk a) (Inhabited.mk b) =>
      Inhabited.mk (a, b)

  example : Inhabited β → Inhabited (α → β) :=
    fun (Inhabited.mk b) =>
      Inhabited.mk (fun (_ : α) => b)
end Section02

section Section05
  namespace Hidden
  inductive List (α : Type u) where
  | nil  : List α
  | cons : α → List α → List α
  namespace List
  def append (as bs : List α) : List α :=
   match as with
   | nil       => bs
   | cons a as => cons a (append as bs)
  theorem nil_append (as : List α) : append nil as = as :=
   rfl
  theorem cons_append (a : α) (as bs : List α)
                      : append (cons a as) bs = cons a (append as bs) :=
   rfl
  theorem append_nil (as : List α) :
      append as nil = as :=
    List.recOn (motive := fun l => append l nil = l) as
      (show append nil nil = nil from rfl)
      (fun (a : α) (as : List α) (ih : append as nil = as) => by
        show append (cons a as) nil = cons a as
        simp [append, ih]
      )

  theorem append_assoc (as bs cs : List α) :
      append (append as bs) cs = append as (append bs cs) :=
    List.recOn
      (motive := fun as => append (append as bs) cs = append as (append bs cs))
      as
      rfl
      (fun a as ih => by simp [append, ih])

  def length : {α : Type u} → List α → Nat :=
    fun l =>
      match l with
      | nil => 0
      | cons _ l' => 1 + length l'

  example : length (append as bs) = length as + length bs :=
    List.recOn
      (motive := fun as => length (append as bs) = length as + length bs)
      as
      (by simp [append, length])
      (fun a as ih => by
        simp [append, length, ih, Nat.add_assoc]
      )
  end List
  end Hidden
end Section05

section Section07
  namespace Hidden
  variable {α β : Type u} {a b c : α}

  theorem trans (h₁ : Eq a b) (h₂ : Eq b c) : Eq a c := by
    cases h₁; cases h₂; rfl

  theorem congr (f : α → β) (h : Eq a b) : Eq (f a) (f b) := by
    cases h; rfl
  end Hidden
end Section07

namespace Exercise01
  def mult (n m : Nat) : Nat :=
    match n with
    | 0 => 0
    | Nat.succ n' => m + mult n' m

  def pred (n : Nat) : Nat :=
    match n with
    | 0 => 0
    | Nat.succ n' => n'

  def sub (n m : Nat) : Nat :=
    match m with
    | 0 => n
    | Nat.succ m' => pred (sub n m') 

  def exp (base e : Nat) : Nat :=
    match e with
    | 0 => 1
    | Nat.succ e' => mult base (exp base e')

  -- multiplication: helpers, then the main goal
  theorem mult_zero (n : Nat) : mult n 0 = 0 := by
    induction n <;> simp [mult]
    assumption

  theorem mult_succ (n m : Nat) : mult n (Nat.succ m) = n + mult n m := by
    induction n with
    | zero => simp [mult]
    | succ n' ih => simp [mult, ih]; omega

  theorem mult_comm (n m : Nat) : mult n m = mult m n := by
    revert m
    induction n with
    | zero => intro m; simp [mult, mult_zero]
    | succ n' ihn =>
        intro m
        simp [mult, ihn]
        induction m with
        | zero => simp [mult]
        | succ m' ihm => simp [mult]; rw [← ihm]; omega

  theorem mult_distributive (a b c : Nat) : mult (a + b) c = mult a c + mult b c := by
    revert b c
    induction a with
    | zero => simp [mult, Nat.zero_add]
    | succ a' ih =>
        intro b c
        have : a' + 1 + b = (a' + b) + 1 := by omega
        rw [this]
        simp [mult, ih, Nat.add_assoc]

  theorem mult_assoc (a b c : Nat) : mult (mult a b) c = mult a (mult b c) := by
    induction a with
    | zero => simp [mult]
    | succ a' ih =>
        simp [mult]
        rw [← ih, mult_distributive]
    
  -- predecessor
  theorem succ_pred (n : Nat) (h : n ≠ 0) : Nat.succ (pred n) = n := by
    cases n <;> simp [pred] <;> contradiction

  -- subtraction: helper, then the main goal
  theorem succ_sub_succ (n m : Nat) : sub (Nat.succ n) (Nat.succ m) = sub n m := by
    induction m with
    | zero => simp [sub, pred]
    | succ m' ihn =>
        simp [sub]
        rw [← ihn]
        simp [sub]

  theorem sub_self (n : Nat) : sub n n = 0 := by
    induction n with
    | zero => simp [sub]
    | succ n' ih => simp [succ_sub_succ, ih]

  -- exponentiation
  theorem exp_add (b m n : Nat) : exp b (m + n) = mult (exp b m) (exp b n) := by
    induction m with
    | zero => simp [exp, mult]
    | succ m' ih =>
        simp [exp]
        rw [mult_assoc, ← ih]
        have : m' + 1 + n = (m' + n) + 1 := by omega
        rw [this]
        simp [exp]
end Exercise01

namespace Exercise02
  def length (xs : List α) : Nat :=
    match xs with
    | List.nil => 0
    | List.cons _ xs' => length xs' + 1

  def reverse (xs : List α) : List α :=
    match xs with
    | [] => []
    | (x :: xs') => reverse xs' ++ [x]

  theorem length_app (xs ys : List α) : length (xs ++ ys) = length xs + length ys := by
    induction xs with
    | nil => simp [length]
    | cons x xs' ih => simp [length]; rw [ih]; omega

  example (xs : List α) : length (reverse xs) = length xs := by
    induction xs with
    | nil => simp [reverse]
    | cons x xs' ih =>
      simp [reverse]
      rw [length_app, ih]
      simp [length]

  theorem reverse_with_tail (y : α) (xs : List α) : reverse (xs ++ [y]) = y :: reverse xs := by
    induction xs with
    | nil => simp [reverse]
    | cons x xs' ih => simp [reverse, ih]

  example (xs : List α) : reverse (reverse xs) = xs := by
    induction xs with
    | nil => simp [reverse]
    | cons x xs' ih =>
        simp [reverse]
        rw [reverse_with_tail, ih]
end Exercise02

section Exercise03
  inductive Term where
    | const (n : Nat)
    | var (n : Nat)
    | plus (s t : Term) 
    | times (s t : Term)

  def eval (assign : Nat → Nat) (t : Term) : Nat :=
    match t with
    | Term.const n => n
    | Term.var n => assign n
    | Term.plus s t => eval assign s + eval assign t
    | Term.times s t => eval assign s * eval assign t
end Exercise03

namespace Exercise04
  inductive Formula where
    | true
    | false
    | not (f : Formula)
    | and (f₁ f₂ : Formula)
    | or (f₁ f₂ : Formula)
    | var (n : Nat)

  def eval (assign : Nat → Bool) (f : Formula) : Bool :=
    match f with
    | Formula.true => true
    | Formula.false => false
    | Formula.not f' => not (eval assign f')
    | Formula.and f₁ f₂ => and (eval assign f₁) (eval assign f₂)
    | Formula.or f₁ f₂ => or (eval assign f₁) (eval assign f₂)
    | Formula.var n => assign n

  def size (f : Formula) : Nat :=
    match f with
    | Formula.true => 1
    | Formula.false => 1
    | Formula.not f' => size f' + 1
    | Formula.and f₁ f₂ => size f₁ + size f₂ + 1
    | Formula.or f₁ f₂ => size f₁ + size f₂ + 1
    | Formula.var _ => 1

  def substitute (assign : Nat → Formula) (f : Formula) : Formula :=
    match f with
    | Formula.true => Formula.true
    | Formula.false => Formula.false
    | Formula.not f' => Formula.not (substitute assign f')
    | Formula.and f₁ f₂ => Formula.and (substitute assign f₁) (substitute assign f₂)
    | Formula.or f₁ f₂ => Formula.or (substitute assign f₁) (substitute assign f₂)
    | Formula.var n => assign n
end Exercise04
