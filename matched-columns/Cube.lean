import Std

/-! Finite cube inequality for matched partitions.
Vertices 0,...,7 are named a,...,h. Bits 1, 2, 4 encode the pairs
12, 13, 23. The proof uses native_decide for the exhaustive Boolean test.
It verifies only the finite inequality, not the asymptotic argument. -/
namespace Cube

inductive Color | A | B | C deriving DecidableEq
open Color
abbrev V := Color × Color × Color
def colors : List Color := [A, B, C]
def allV : List V := colors.flatMap fun i =>
  colors.flatMap fun j => colors.map fun k => (i,j,k)

theorem mem (v : V) : v ∈ allV := by
  rcases v with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp [allV, colors]

def weight : Color → Color → Color → Color → Int
  | B, C, A, A => -2
  | B, C, B, A => 2
  | B, C, C, A => -1
  | C, A, C, _ => 1
  | C, B, A, A => -2
  | C, B, A, B => 2
  | C, B, C, B => 1
  | C, B, C, C => 1
  | _, _, _, _ => 0

def oriented (p q : V) : Option Int :=
  let (a,b,u) := p
  let (c,d,v) := q
  if a != b then none
  else if c == a && d != a then some (weight a d u v)
  else if d == a && c != a then some (weight a c u v)
  else none

def edge (p q : V) : Option Int :=
  if p.1 == C && p.2.1 == C && q.1 == C && q.2.1 == C then some 0
  else if p.1 == p.2.1 then oriented p q else oriented q p

def e12 := edge
def e13 (p q : V) := edge (p.1,p.2.2,p.2.1) (q.1,q.2.2,q.2.1)
def e23 (p q : V) := edge (p.2.1,p.2.2,p.1) (q.2.1,q.2.2,q.1)

def step (v : Option Int) (k : Int → Bool) : Bool :=
  match v with
  | none => true
  | some w => k w

theorem useEdge {v : Option Int} {k : Int → Bool} {w : Int}
    (h : step v k = true) (hv : v = some w) : k w = true := by
  simpa [step,hv] using h

theorem useVertex {f : V → Bool} (h : allV.all f = true) (v : V) :
    f v = true :=
  List.all_eq_true.mp h v (mem v)

def test : Bool :=
  allV.all fun a =>
  allV.all fun b =>
  step (e12 a b) fun w1 =>
  allV.all fun c =>
  step (e13 a c) fun w2 =>
  allV.all fun d =>
  step (e12 c d) fun w3 =>
  step (e13 b d) fun w4 =>
  allV.all fun e =>
  step (e23 a e) fun w5 =>
  allV.all fun f =>
  step (e12 e f) fun w6 =>
  step (e23 b f) fun w7 =>
  allV.all fun g =>
  step (e13 e g) fun w8 =>
  step (e23 c g) fun w9 =>
  allV.all fun h =>
  step (e12 g h) fun w10 =>
  step (e13 f h) fun w11 =>
  step (e23 d h) fun w12 =>
  decide (0 ≤ w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 + w9 + w10 + w11 + w12)

theorem checked : test = true := by native_decide

theorem nonnegative (a b c d e f g h : V)
    (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : Int)
    (h1 : e12 a b = some w1)
    (h2 : e13 a c = some w2)
    (h3 : e12 c d = some w3)
    (h4 : e13 b d = some w4)
    (h5 : e23 a e = some w5)
    (h6 : e12 e f = some w6)
    (h7 : e23 b f = some w7)
    (h8 : e13 e g = some w8)
    (h9 : e23 c g = some w9)
    (h10 : e12 g h = some w10)
    (h11 : e13 f h = some w11)
    (h12 : e23 d h = some w12) :
    0 ≤ w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 + w9 + w10 + w11 + w12 := by
  have t := checked
  unfold test at t
  have t := useVertex t a
  have t := useVertex t b
  have t := useEdge t h1
  have t := useVertex t c
  have t := useEdge t h2
  have t := useVertex t d
  have t := useEdge t h3
  have t := useEdge t h4
  have t := useVertex t e
  have t := useEdge t h5
  have t := useVertex t f
  have t := useEdge t h6
  have t := useEdge t h7
  have t := useVertex t g
  have t := useEdge t h8
  have t := useEdge t h9
  have t := useVertex t h
  have t := useEdge t h10
  have t := useEdge t h11
  have t := useEdge t h12
  exact of_decide_eq_true t

#print axioms nonnegative
end Cube
