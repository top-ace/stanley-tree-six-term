module
public import Std

@[expose] public section
/- Coefficient proof for the semigroup lemma in Section 3.
   No tree library and no external imports.

   In the ring F₂[s,x,xt,...], a coefficient f a b c belongs to s^a x^b t^c.
   A UInt-sized encoding would obscure the boundary b = 0, so all indices
   are Nat. Bool is the coefficient set, with addition by xor.
-/
namespace Harvest.Parity

abbrev Table := Nat → Nat → Nat → Bool

def Admissible (f : Table) : Prop :=
  ∀ a c, f a 0 (c+1) = false

def fromS (f : Table) (a b c : Nat) : Bool :=
  if a % 2 = 0 ∧ 0 < b then f (a+1) (b-1) c else false

def fromX (f : Table) (a b c : Nat) : Bool :=
  if b % 2 = 1 ∧ 0 < c then f a b (c-1) else false

/-- Coefficients of x ∂/∂s + xt ∂/∂x. -/
def diff (f : Table) : Table :=
  fun a b c => xor (fromS f a b c) (fromX f a b c)

theorem diffAdmissible (f : Table) : Admissible (diff f) := by
  intro a c
  simp [diff, fromS, fromX]

def Closed (f : Table) : Prop := ∀ a b c, diff f a b c = false

theorem closed_iff (f : Table) :
    Closed f ↔ ∀ a b c, fromS f a b c = fromX f a b c := by
  have aux : ∀ x y : Bool, xor x y = false ↔ x = y := by decide
  simp only [Closed, diff, aux]

/-- The mixed pairs have exponents (a+1,b,c+1) and (a,b+1,c).
    At b = 0 the first would be inadmissible. -/
structure Normal (f : Table) : Prop where
  oddOdd : ∀ a b c, a % 2 = 1 → b % 2 = 1 → f a b c = false
  noLast : ∀ a b, a % 2 = 1 → b % 2 = 0 → f a b 0 = false
  noFirst : ∀ a c, a % 2 = 0 → f a 1 c = false
  pair : ∀ a b c, a % 2 = 0 → b % 2 = 0 → 2 ≤ b →
    f (a+1) b (c+1) = f a (b+1) c

theorem classify {f : Table} (hf : Admissible f) :
    Closed f ↔ Normal f := by
  rw [closed_iff]
  constructor
  · intro h
    constructor
    · intro a b c ha hb
      have e := h (a-1) (b+1) c
      have p : (a-1) % 2 = 0 := by omega
      have q : (b+1) % 2 ≠ 1 := by omega
      have r : a-1+1 = a := by omega
      simpa [fromS, fromX, p, q, r] using e
    · intro a b ha _
      have e := h (a-1) (b+1) 0
      have p : (a-1) % 2 = 0 := by omega
      have r : a-1+1 = a := by omega
      simpa [fromS, fromX, p, r] using e
    · intro a c ha
      have e := h a 1 (c+1)
      simpa [fromS, fromX, ha, hf (a+1) c] using e.symm
    · intro a b c ha hb _
      have e := h a (b+1) (c+1)
      have p : (b+1) % 2 = 1 := by omega
      simpa [fromS, fromX, ha, p] using e
  · intro h a b c
    unfold fromS fromX
    by_cases ha : a % 2 = 0
    · cases b with
      | zero => simp
      | succ b =>
        by_cases hb : b % 2 = 0
        · have p : (b+1) % 2 = 1 := by omega
          cases c with
          | zero =>
            have e := h.noLast (a+1) b (by omega) hb
            simp [ha,e]
          | succ c =>
            by_cases z : b = 0
            · subst b
              simp [ha,hf (a+1) c,h.noFirst a c ha]
            · have e := h.pair a b c ha hb (by omega)
              simp [ha,p,e]
        · have p : (b+1) % 2 ≠ 1 := by omega
          have e := h.oddOdd (a+1) b c (by omega) (by omega)
          simp [ha,p,e]
    · by_cases hb : b % 2 = 1
      · have e := h.oddOdd a b (c-1) (by omega) hb
        simp [ha,e]
      · simp [ha,hb]

/-- Two tables are equal if their coefficients at the independent
    representatives agree. The second family is indexed using the term
    with odd s-degree. -/
theorem representatives {f g : Table} (af : Admissible f) (ag : Admissible g)
    (cf : Closed f) (cg : Closed g)
    (singles : ∀ a b c, a % 2 = 0 → b % 2 = 0 → (b = 0 → c = 0) →
       f a b c = g a b c)
    (pairs : ∀ a b c, a % 2 = 0 → b % 2 = 0 → 2 ≤ b →
       f (a+1) b (c+1) = g (a+1) b (c+1)) : f = g := by
  have F := (classify af).mp cf
  have G := (classify ag).mp cg
  funext a b c
  by_cases ha : a % 2 = 0
  · by_cases hb : b % 2 = 0
    · by_cases z : b = 0 → c = 0
      · exact singles a b c ha hb z
      · have p : b = 0 := by omega
        have q : c = c-1+1 := by omega
        rw [p,q,af,ag]
    · by_cases z : b = 1
      · rw [z,F.noFirst a c ha,G.noFirst a c ha]
      · have p : (b-1)%2 = 0 := by omega
        have q : 2 ≤ b-1 := by omega
        have r : b-1+1 = b := by omega
        have e := (F.pair a (b-1) c ha p q).symm.trans
          ((pairs a (b-1) c ha p q).trans (G.pair a (b-1) c ha p q))
        simpa [r] using e
  · have pa : a % 2 = 1 := by omega
    by_cases hb : b % 2 = 0
    · cases c with
      | zero => rw [F.noLast a b pa hb,G.noLast a b pa hb]
      | succ c =>
        by_cases z : b = 0
        · rw [z,af,ag]
        · have e := pairs (a-1) b c (by omega) hb (by omega)
          have p : a-1+1 = a := by omega
          simpa [p] using e
    · have pb : b % 2 = 1 := by omega
      rw [F.oddOdd a b c pa pb,G.oddOdd a b c pa pb]

/-- Fill each allowed singleton and both members of a mixed pair. -/
def fill (x y : Table) : Table := fun a b c =>
  if a % 2 = 0 then
    if b % 2 = 0 then
      if b = 0 ∧ c ≠ 0 then false else x a b c
    else if 3 ≤ b then y a (b-1) c else false
  else if b % 2 = 0 ∧ 2 ≤ b ∧ 1 ≤ c then y (a-1) b (c-1) else false

theorem fillAdmissible (x y : Table) : Admissible (fill x y) := by
  intro a c
  simp [fill]

theorem fillClosed (x y : Table) : Closed (fill x y) := by
  apply (classify (fillAdmissible x y)).mpr
  constructor
  · intro a b c ha hb
    simp [fill,ha,hb]
  · intro a b ha _
    simp [fill,ha]
  · intro a c ha
    simp [fill,ha]
  · intro a b c ha hb h
    have p : (a+1)%2 = 1 := by omega
    have q : (b+1)%2 = 1 := by omega
    have r : 3 ≤ b+1 := by omega
    simp [fill,p,q,ha,hb,h,r]

theorem fillSingle (x y : Table) (a b c : Nat)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (h : b = 0 → c = 0) :
    fill x y a b c = x a b c := by
  have p : ¬ (b = 0 ∧ c ≠ 0) := by omega
  simp only [fill,ha,hb,p,↓reduceIte]

theorem fillPair (x y : Table) (a b c : Nat)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (h : 2 ≤ b) :
    fill x y (a+1) b (c+1) = y a b c := by
  have p : (a+1)%2 = 1 := by omega
  simp [fill,p,hb,h]

theorem reconstruction {f : Table} (af : Admissible f) (cf : Closed f) :
    fill f (fun a b c => f (a+1) b (c+1)) = f := by
  apply representatives (fillAdmissible _ _) af (fillClosed _ _) cf
  · exact fillSingle _ _
  · exact fillPair _ _

/-- At a fixed weight all indices are automatically bounded by the weight.
    The representative of a pair with parameters (a,b,c) has weight a+2b+c+2. -/
def Degree (f : Table) (n : Nat) : Prop :=
  ∀ a b c, f a b c = true → a+2*b+c = n

theorem fillDegree (x y : Table) (n : Nat) (hx : Degree x n)
    (hy : ∀ a b c, y a b c = true → a+2*b+c+2 = n) :
    Degree (fill x y) n := by
  intro a b c h
  unfold fill at h
  split at h
  · split at h
    · split at h
      · contradiction
      · exact hx _ _ _ h
    · split at h
      · have e := hy _ _ _ h
        omega
      · contradiction
  · split at h
    · have e := hy _ _ _ h
      omega
    · contradiction

end Harvest.Parity
