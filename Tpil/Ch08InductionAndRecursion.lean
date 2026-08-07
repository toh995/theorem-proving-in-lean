namespace Exercise01
  def add (n : Nat) : Nat → Nat
    | 0 => n
    | m + 1 => Nat.succ (add n m)

  def mult (n : Nat) : Nat → Nat
    | 0 => 0
    | m + 1 => add n (mult n m)

  def exp (base : Nat) : Nat → Nat
    | 0 => 1
    | e + 1 => mult base (exp base e)

  theorem zero_add : ∀ n : Nat, add 0 n = n
    | 0 => rfl
    | n' + 1 => congrArg Nat.succ (zero_add n')

  theorem succ_add : ∀ n m : Nat, add (Nat.succ n) m = Nat.succ (add n m)
    | _, 0 => rfl
    | n, m' + 1 => congrArg Nat.succ (succ_add n m')

  theorem add_comm : ∀ n m : Nat, add n m = add m n
    | n, 0 => by simp [add, zero_add]
    | n, m'+1 => by simp [add, succ_add, add_comm n m']

  theorem add_assoc : ∀ (a b c : Nat), add (add a b) c = add a (add b c)
    | a, b, 0 => by simp [add]
    | a, b, c'+1 => by simp [add, add_assoc]

  theorem zero_mult : ∀ n : Nat, mult 0 n = 0
    | 0 => by simp [mult]
    | n'+1 => by simp [mult, zero_add, zero_mult]

  theorem succ_mult : ∀ n m : Nat, mult (Nat.succ n) m = add (mult n m) m
    | n, 0 => by simp [mult, add]
    | n, (m'+1) => by simp [mult, add, succ_add, succ_mult, add_comm, ←add_assoc]

  theorem mult_comm : ∀ n m : Nat, mult n m = mult m n
    | n, 0 => by simp [mult, zero_mult]
    | n, (m'+1) => by simp [mult, succ_mult, add_comm, mult_comm n m']

  theorem mult_add : ∀ (a b c : Nat), mult a (add b c) = add (mult a b) (mult a c)
    | a, b, 0 => by simp [add, mult]
    | a, b, (c'+1) => by simp [add, mult, mult_add, ←add_assoc, add_comm]

  theorem mult_assoc : ∀ (a b c : Nat), mult (mult a b) c = mult a (mult b c)
    | a, b, 0 => by simp [mult]
    | a, b, (c'+1) => by simp [mult, mult_add, mult_assoc]

  theorem exp_add : ∀ base n m : Nat, exp base (add n m) = mult (exp base n) (exp base m)
    | base, n, 0 => by simp [add, exp, mult]
    | base, n, (m'+1) => by simp [add, exp, exp_add, ← mult_assoc, mult_comm base]
end Exercise01

namespace Exercise02
  def reverse : List α → List α
    | [] => []
    | x :: xs => reverse xs ++ [x]

  theorem reverse_append : ∀ (xs : List α) (y : α), reverse (xs ++ [y]) = y :: reverse xs
    | [], y => by simp [reverse]
    | (x :: xs), y => by simp [reverse, reverse_append]

  theorem reverse_reverse : ∀ (xs : List α), reverse (reverse xs) = xs
    | [] => by simp [reverse]
    | x :: xs => by simp [reverse, reverse_append, reverse_reverse]
end Exercise02

-- Skipped Exercise 3 on purpose - it drills Lean internals too much

section Exercise04
  inductive Vect (α : Type u) : Nat → Type u
    | nil  : Vect α 0
    | cons : α → Vect α n → Vect α (n + 1)

  def append : Vect α n → Vect α m → Vect α (n + m)
    | .nil, ys => by
        rw [Nat.zero_add]
        exact ys
    | .cons x xs, ys => by
        rw [Nat.succ_add]
        exact (Vect.cons x (append xs ys))
end Exercise04

section Exercise05
  inductive Expr where
    | const : Nat → Expr
    | var : Nat → Expr
    | plus : Expr → Expr → Expr
    | times : Expr → Expr → Expr
    deriving Repr

  open Expr
  def sampleExpr : Expr :=
    plus (times (var 0) (const 7)) (times (const 2) (var 1))

  def eval (v : Nat → Nat) : Expr → Nat
    | const n     => n
    | var n       => v n
    | plus e₁ e₂  => eval v e₁ + eval v e₂
    | times e₁ e₂ => eval v e₁ * eval v e₂

  def sampleVal : Nat → Nat
    | 0 => 5
    | 1 => 6
    | _ => 0

  -- Try it out. You should get 47 here.
  example : eval sampleVal sampleExpr = 47 := rfl

  def simpConst : Expr → Expr
    | plus (const n₁) (const n₂)  => const (n₁ + n₂)
    | times (const n₁) (const n₂) => const (n₁ * n₂)
    | e                           => e

  def fuse : Expr → Expr
    | plus e₁ e₂ => simpConst (plus (fuse e₁) (fuse e₂))
    | times e₁ e₂ => simpConst (times (fuse e₁) (fuse e₂))
    | e => e

  theorem simpConst_eq (v : Nat → Nat)
          : ∀ e : Expr, eval v (simpConst e) = eval v e := by
    intro e
    fun_cases simpConst <;> simp [eval]

  theorem fuse_eq (v : Nat → Nat)
          : ∀ e : Expr, eval v (fuse e) = eval v e := by
    intro e
    fun_induction fuse <;> simp [simpConst_eq, eval, *]
end Exercise05
