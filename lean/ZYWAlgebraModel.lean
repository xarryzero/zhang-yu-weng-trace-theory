import ZYWAlgebraPoly
import ZYWWords
namespace BMV55.ZYWAlgebra
abbrev P := Poly 7
structure V (α : Type) where
  l : α
  m : α
  r : α
def sh (i : Nat) (p : P) : P := shift 7 i p
def plus (p q : P) : P := add 7 p q
def times (i : Int) (p : P) : P := scale 7 i p

/-- Coordinate order is u, a0, a1, a2, b0, b1, b2. -/
def diagAct (i : Nat) (x : V P) : V P :=
  ⟨sh i x.l, plus (sh i x.m) (sh (i+1) x.m),
   plus (sh i x.r) (plus (sh (i+1) x.r) (sh (i+2) x.r))⟩
/-- Conjugate the cleared Householder operator by diag(t,1,1). -/
def houseAct (x : V P) : V P :=
  let n (p : P) := plus (sh 0 p) (times 4 p)
  let common := times (-2) (plus (sh 0 x.l) (plus (times 2 x.l) (plus x.m x.r)))
  ⟨plus (n x.l) common,plus (n x.m) common,plus (n x.r) common⟩
def run (w : List Bool) (x : V P) : V P :=
  w.foldr (fun h z => if h then diagAct 1 z else houseAct (diagAct 4 (houseAct z))) x
def traceP (w : List Bool) : P :=
  let o := c 7 1
  let e := z 7
  plus (run w ⟨o,e,e⟩).l (plus (run w ⟨e,o,e⟩).m (run w ⟨e,e,o⟩).r)
def alternating := Necklace.expand [1,1,1,1,1]
def defect (i : Fin 26) := plus (traceP (Necklace.expand (Necklace.representative i))) (times (-1) (traceP alternating))
def bump (is : List Nat) : P := is.foldr sh (c 7 1)
def minor : P :=
  plus (bump (List.replicate 8 0 ++ List.replicate 5 2 ++ List.replicate 5 5))
  (plus (bump (List.replicate 5 2 ++ List.replicate 5 6))
  (plus (bump (List.replicate 5 3 ++ List.replicate 5 5))
  (bump (List.replicate 5 3 ++ List.replicate 5 6))))
def strictDefect (i : Fin 26) := plus (defect i) (times (-1) minor)
end BMV55.ZYWAlgebra
