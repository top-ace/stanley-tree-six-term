module
public import Std
@[expose] public section
/- A certificate in the free algebra before imposing any six-term relation.
   The target of tau is only an additive group. -/
namespace Harvest.Integral
open Lean.Grind
variable {A Z : Type} [CommRing A] [AddCommGroup Z]

def ob (h : A → A) (a b : A) := h a * h (h b) - h b * h (h a)
def law (h : A → A) (a b : A) :=
  h (a * h b) - h a * h b - h (h (a*b)) + b * h (h a)
def six (h : A → A) (τ : A → Z) (a b c : A) := τ (c*law h a b)

theorem twiceFree (h : A → A) (sub : ∀ a b, h (a-b) = h a - h b) (a b : A) :
    2 * ob h a b = law h b (h a) - law h a (h b) + h (law h b a - law h a b) := by
  have e : law h b a - law h a b =
      (h (b*h a) - h (a*h b)) - (b*h (h a)-a*h (h b)) := by
    unfold law
    have p : b*a=a*b := by grind
    grind
  rw [e, sub, sub, sub]
  unfold ob law
  grind

theorem twiceForgotten (h : A → A) (sub : ∀ a b, h (a-b) = h a - h b)
    (τ : A → Z) (add : ∀ a b, τ (a+b) = τ a + τ b)
    (minus : ∀ a b, τ (a-b) = τ a - τ b)
    (adj : ∀ a b, τ (a*h b) = τ (h a*b)) (a b c : A) :
    τ (c*ob h a b) + τ (c*ob h a b) =
      (six h τ b (h a) c - six h τ a (h b) c) +
      (six h τ b a (h c) - six h τ a b (h c)) := by
  have e : c*ob h a b + c*ob h a b = c*(2*ob h a b) := by grind
  have dist (u v w : A) : u * (v+w) = u*v + u*w := by grind
  have distSub (u v w : A) : u * (v-w) = u*v - u*w := by grind
  unfold six
  rw [← add, e, twiceFree h sub, dist, add, adj, distSub, distSub, minus, minus]

end Harvest.Integral
