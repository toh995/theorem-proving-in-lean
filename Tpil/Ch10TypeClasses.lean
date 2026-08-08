section Section01
  instance [Inhabited α] : Inhabited (List α) where
    default := [default]

  instance [Inhabited α] : Inhabited (α ⊕ β) where
    default := Sum.inl default

  instance [Inhabited β] : Inhabited (α ⊕ β) where
    default := Sum.inr default
end Section01

namespace Ex
namespace Ex
class HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMul : α → β → γ

export HMul (hMul)

instance : HMul Nat Nat Nat where
  hMul := Nat.mul

instance : HMul Nat (Array Nat) (Array Nat) where
  hMul a bs := bs.map (fun b => hMul a b)

#eval hMul 4 3#eval hMul 4 #[2, 3, 4]end Ex

