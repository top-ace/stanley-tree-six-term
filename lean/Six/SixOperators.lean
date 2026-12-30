module
public import Std
@[expose] public section
/- Standalone algebra check. No project imports. -/
namespace Harvest
open Lean.Grind
variable {A : Type} [CommRing A]
variable {h : A → A}

def B (h : A → A) (a b : A) : A := h a * h (h b) - h b * h (h a)

structure Six (h : A → A) : Prop where
  add : ∀ a b, h (a + b) = h a + h b
  sub : ∀ a b, h (a - b) = h a - h b
  law : ∀ a b, h (a * h b) = h a * h b + h (h (a*b)) - b * h (h a)

theorem skew (H : Six h) (a b : A) :
    h (b * h a - a * h b) = b * h (h a) - a * h (h b) := by
  rw [H.sub, H.law, H.law]
  have e : b*a = a*b := by grind
  grind

theorem twice (H : Six h) (a b : A) : 2 * B h a b = 0 := by
  have e := congrArg h (skew H a b)
  rw [H.sub, H.sub, H.sub, H.law b (h a), H.law a (h b)] at e
  unfold B
  grind

/- Lemma 2.2. These identities are in the quotient by BOTH families. -/
theorem raise (H : Six h) (zeroB : ∀ a b, B h a b = 0) (a b : A) :
    h (a * h (h b)) = h (h (a * h b)) := by
  rw [H.law a (h b)]
  have e := zeroB a b
  unfold B at e
  grind

noncomputable def iter (h : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => h (iter h n x)

theorem extract (H : Six h) (zeroB : ∀ a b, B h a b = 0) (a b : A) (j : Nat) :
    h (iter h j (a * h b)) =
    h (iter h j a) * h b + h (h (iter h j (a*b))) - b*h (h (iter h j a)) := by
  induction j with
  | zero => exact H.law a b
  | succ j ih =>
    simp only [iter, ih, H.sub, H.add]
    rw [H.law (h (iter h j a)) b]
    have e := raise H zeroB b (iter h j a)
    have f : h (iter h j a)*b = b*h (iter h j a) := by grind
    grind

/- The closure map for the rooted cut polynomial has values in its
   coefficient ring. Only its additivity and C(x*C(y)) law are needed. -/
def delta (C : A → A) (x : A) := C x - C 1 * x

structure Closure (C : A → A) : Prop where
  add : ∀ a b, C (a+b) = C a + C b
  sub : ∀ a b, C (a-b) = C a - C b
  scalar : ∀ a b, C (a * C b) = C a * C b

theorem closedZero {C : A → A} (cl : Closure C) (a : A) : C (delta C a) = 0 := by
  unfold delta
  rw [cl.sub]
  have e := cl.scalar 1 a
  have f := cl.scalar a 1
  have u : 1 * C a = C a := by grind
  have v : C 1*a = a*C 1 := by grind
  grind

theorem evaluation {C : A → A} (cl : Closure C) : Six (delta C) := by
  constructor
  · intro a b
    unfold delta
    rw [cl.add]
    grind
  · intro a b
    unfold delta
    rw [cl.sub]
    grind
  · intro a b
    have z := closedZero cl (a*b)
    have w := closedZero cl a
    have e : a * delta C b = a*C b - (a*b)*C 1 := by
      unfold delta
      grind
    have f := congrArg C e
    rw [cl.sub, cl.scalar, cl.scalar] at f
    unfold delta at *
    grind

/- Section 3 uses only H, with no zeroB hypothesis. -/
section Binary
variable [IsCharP A 2]

def Q (h : A → A) (a b : A) : A := h (a*b) + a*h b + b*h a

theorem balanced (H : Six h) (a b : A) :
    h (Q h a b) = Q h a (h b) := by
  unfold Q
  rw [H.add, H.add, H.law a b, H.law b a]
  have e : b*a = a*b := by grind
  grind

theorem qSym (h : A → A) (a b : A) : Q h a b = Q h b a := by
  have e : b*a = a*b := by grind
  unfold Q
  grind

theorem balL (H : Six h) (a b : A) : Q h (h a) b = h (Q h a b) := by
  rw [qSym, ← balanced H, qSym h b a]

theorem qAdd (H : Six h) (a b c : A) :
    Q h a (b+c) = Q h a b + Q h a c := by
  have e : a*(b+c) = a*b + a*c := by grind
  unfold Q
  rw [e, H.add, H.add]
  grind

theorem leib (h : A → A) (a b : A) :
    h (a*b) = a*h b + b*h a + Q h a b := by
  unfold Q
  grind

theorem qProd (h : A → A) (a b c : A) :
    Q h (a*b) c = Q h a (b*c) + a * Q h b c + Q h a b * c := by
  have e : a*b*c = a*(b*c) := by grind
  unfold Q
  grind

theorem comm (H : Six h) (a b c : A) :
    h (Q h a b * c) + Q h a b * h c =
    Q h a (h b * c) + h a * Q h b c := by
  have e := congrArg h (qProd h a b c)
  rw [H.add, H.add, balanced H (a*b), qProd, balanced H a,
      leib h b c, qAdd H, qAdd H, leib h a (Q h b c), balanced H b] at e
  have eq : c * h b = h b * c := by grind
  grind

theorem second (H : Six h) (a c : A) :
    h (h (a*c)) + a*h (h c) = h (h a*c) + h a*h c := by
  have e := balL H a c
  unfold Q at e
  rw [H.add, H.add, H.law a c, H.law c a] at e
  have eq : c*a = a*c := by grind
  grind

theorem transfer (H : Six h) (a b c : A) :
    h (h a) * Q h b c = h a * h (Q h b c) := by
  have e := congrArg h (comm H a b c)
  rw [H.add, H.add, balanced H a, leib h (h b) c, qAdd H, qAdd H,
      leib h (h a) (Q h b c), balL H b c, balL H a (Q h b c)] at e
  have f := comm H a b (h c)
  have g := comm H a (h b) c
  rw [← balanced H a b, balL H b c] at g
  have z := second H (Q h a b) c
  have y := balanced H b c
  have u := balanced H a (Q h b c)
  have v : c * h (h b) = h (h b) * c := by grind
  grind

theorem h2prod (H : Six h) (a b : A) :
    h (h (a*b)) = a*h (h b) + b*h (h a) + h (Q h a b) := by
  have e := second H a b
  have f := balL H a b
  unfold Q at *
  grind

theorem biderivation (H : Six h) (a b c : A) :
    B h (a*b) c = a*B h b c + b*B h a c := by
  have t := transfer H c a b
  have e := leib h a b
  have f := h2prod H a b
  unfold B
  grind

theorem bOnQ (H : Six h) (a b c : A) : B h (Q h a b) c = 0 := by
  have e := transfer H c (h a) b
  rw [balL H] at e
  unfold B
  grind

theorem qTimesB (H : Six h) (a b c d : A) :
    Q h a b * B h c d = 0 := by
  have e := transfer H c a b
  have f := transfer H d a b
  unfold B
  grind

theorem qCommon (H : Six h) (a b c : A) :
    Q h c (h a * h (h b)) = h (Q h (h (h b)) a * c) +
        Q h (h (h b)) a * h c + c * Q h (h a) (h (h b)) := by
  have e := qProd h c (h a) (h (h b))
  rw [qSym h (c*h a)] at e
  have f := comm H (h (h b)) a c
  have g := transfer H (h b) a c
  have t : c * h a = h a * c := by grind
  have z := qSym h c (h a)
  have y := balL H a c
  grind

theorem qOnB (H : Six h) (a b c : A) : Q h c (B h a b) = 0 := by
  have eq : B h a b = h a * h (h b) + h b * h (h a) := by
    unfold B
    grind
  rw [eq, qAdd H, qCommon H, qCommon H b a c]
  have e : Q h (h (h b)) a = Q h (h (h a)) b := by
    rw [balL H, balL H, balL H (h a), balL H a, qSym h b a]
  have f : Q h (h a) (h (h b)) = Q h (h b) (h (h a)) := by
    rw [balL H a, ← balanced H, ← balanced H, balL H b,
        ← balanced H, ← balanced H, qSym h a b]
  grind

theorem hOnB (H : Six h) (a b : A) :
    h (B h a b) = B h (h a) b + B h a (h b) := by
  have q : Q h (h a) (h (h b)) = Q h (h b) (h (h a)) := by
    rw [balL H a, ← balanced H, ← balanced H, balL H b,
        ← balanced H, ← balanced H, qSym h a b]
  unfold B
  rw [H.sub, leib h (h a), leib h (h b)]
  grind

theorem hOnIdealGenerator (H : Six h) (a b c : A) :
    h (c * B h a b) = h c * B h a b + c * (B h (h a) b + B h a (h b)) := by
  rw [leib h c, qOnB H, hOnB H]
  grind

theorem cyclic (H : Six h) {Z : Type} [Add Z] (τ : A → Z)
    (cancel : ∀ x y z : Z, x + z = y + z → x = y)
    (add : ∀ a b, τ (a+b) = τ a + τ b)
    (adj : ∀ a b, τ (h a * b) = τ (a * h b)) (a b c : A) :
    τ (c * B h a b) = τ (a * B h c b) := by
  have plus : h (c*h a + a*h c) = c*h (h a) + a*h (h c) := by
    have e := skew H a c
    have z : c*h a - a*h c = c*h a + a*h c := by grind
    rw [z] at e
    grind
  have tr := adj (c*h a + a*h c) (h b)
  rw [plus] at tr
  have eq : c * B h a b + (c*h (h a) + a*h (h c)) * h b =
            a * B h c b + (c*h a + a*h c) * h (h b) := by
    unfold B
    grind
  have e := congrArg τ eq
  rw [add, add, tr] at e
  exact cancel _ _ _ e

/- Proposition 3.6. The two families of lifts in the polynomial section.
   Agreement of D and h is used on the displayed coordinates only. -/
structure Der (D : A → A) : Prop where
  add : ∀ a b, D (a+b) = D a + D b
  prod : ∀ a b, D (a*b) = D a * b + a * D b

def Matches (h D : A → A) (a : A) : Prop := D a = h a ∧ D (h a) = h (h a)

theorem liftOdd {D : A → A} (d : Der D) (g a b : A)
    (ea : Matches h D a) (eb : Matches h D b) :
    D (g*g * (h a * h b)) = g*g * B h a b := by
  simp only [B, d.prod, ea.2, eb.2]
  grind

theorem liftPair {D : A → A} (d : Der D) (g s a b : A)
    (es : Matches h D s) (ea : Matches h D a) (eb : Matches h D b) :
    D (g*g * (s*h a*h b + h s*h a*b)) =
      g*g * (s * B h a b + b * B h s a) := by
  simp only [B, d.prod, d.add, es.1, es.2, ea.2, eb.1, eb.2]
  grind

structure Forget {Z : Type} [Add Z] [Zero Z] (h : A → A) (τ : A → Z) : Prop where
  zero : τ 0 = 0
  char : ∀ x : Z, x + x = 0
  cancel : ∀ x y z : Z, x+z = y+z → x = y
  add : ∀ a b, τ (a+b) = τ a + τ b
  adj : ∀ a b, τ (h a * b) = τ (a * h b)

variable {Z : Type} [Add Z] [Zero Z] {τ : A → Z}

theorem forgetSquare (H : Six h) (t : Forget h τ) (g a b : A) :
    τ (g*g * B h a b) = 0 := by
  rw [cyclic H τ t.cancel t.add t.adj a b (g*g), biderivation H]
  have e : a*(g*B h g b + g*B h g b) = 0 := by grind
  rw [e, t.zero]

theorem forgetPair (H : Six h) (t : Forget h τ) (g s a b : A) :
    τ (g*g * (s * B h a b + b * B h s a)) = 0 := by
  have e : g*g * (s * B h a b + b * B h s a) =
      g*g*s * B h b a + g*g*b * B h s a := by
    unfold B
    grind
  rw [e, t.add, cyclic H τ t.cancel t.add t.adj b a (g*g*s),
      biderivation H, biderivation H g g a]
  have r : b*(g*g*B h s a + s*(g*B h g a + g*B h g a)) = g*g*b * B h s a := by grind
  rw [r, t.char]

end Binary
end Harvest
