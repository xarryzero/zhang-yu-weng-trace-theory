import ZYWAlgebraPoly
namespace BMV55.Radix
open ZYWAlgebra

def Fits : (n : Nat) → (Nat → Nat) → Poly n → Prop
| 0,_,_ => True
| n+1,w,p => p.length ≤ w 0 ∧ ∀ x ∈ p, Fits n (fun i => w (i+1)) x

def Bounded : (n : Nat) → Nat → Poly n → Prop
| 0,m,p => Int.natAbs p ≤ m
| n+1,m,p => ∀ x ∈ p, Bounded n m x

end BMV55.Radix
