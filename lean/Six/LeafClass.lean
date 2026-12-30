module
public import Six.Brooms

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree

def core (a : RTree) := tower (a.wt - tips a) (stick ^ tips a)

theorem core_pos {a : RTree} (ha : Pos a) : Pos (core a) :=
  tower_pos _ (pos_star (tips_pos ha))

theorem core_parent {x : RTree} (hx : Pos x) :
    core (parent x) = parent (core x) := by
  rw [core,wt_parent,order_eq,tips_parent,ite_eq_right ((pos_iff x).mp hx),
    show x.wt+1-tips x=x.wt-tips x+1 by have := tips_le x;omega, tower_succ]
  rfl

@[simp] theorem core_stick : core stick = stick := by simp [core]

variable {f : Tree → ℚ}

theorem agree_tower {a b : RTree} (h : Agrees f a b) (n : ℕ) :
    Agrees f (tower n a) (tower n b) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [tower_succ,tower_succ]; exact ih.parent

theorem gather_two (h : SlideInvariant f) {x y : RTree} (hx : Pos x) (hy : Pos y) (i j : ℕ) :
    Agrees f (tower i x * tower j y) (tower (i+j) (x*y)) := by
  rw [tower_add]
  refine (gather h i hx (tower j y)).trans (agree_tower ?_ i)
  rw [mul_comm, mul_comm x y]
  exact gather h j hy x

theorem core_mul (h : SlideInvariant f) {x y : RTree} (hx : Pos x) (hy : Pos y)
    (ax : Agrees f x (core x)) (ay : Agrees f y (core y)) :
    Agrees f (x*y) (core (x*y)) := by
  refine (agree_mul h hx (core_pos hx) ax y).trans ?_
  rw [mul_comm (core x)]
  refine (agree_mul h hy (core_pos hy) ay (core x)).trans ?_
  rw [mul_comm (core y)]
  unfold core
  rw [wt_mul,tips_mul,pow_add,show x.wt+y.wt-(tips x+tips y) =
    x.wt-tips x + (y.wt-tips y) by have := tips_le x; have := tips_le y;omega]
  exact gather_two h (pos_star (tips_pos hx)) (pos_star (tips_pos hy)) _ _

theorem core_agrees (h : SlideInvariant f) {x : RTree} (hx : Pos x) : Agrees f x (core x) := by
  induction x using branches_induction with
  | one => simp [Pos] at hx
  | step a b ia ib =>
    have e : Agrees f (parent b) (core (parent b)) := by
      by_cases hb : b = 1
      · subst b
        change Agrees f stick (core stick)
        rw [core_stick]; exact fun _ _ => rfl
      have hb' := (pos_iff b).mpr hb
      rw [core_parent hb']
      exact (ib hb').parent
    by_cases ha : a=1
    · subst a; rw [one_mul]; exact e
    exact core_mul h ((pos_iff a).mpr ha) (pos_parent b) (ia ((pos_iff a).mpr ha)) e

theorem to_broom (h : SlideInvariant f) {a b : RTree} (ha : Pos a) (hb : Pos b) :
    f (join a b) =
      f (broom ((join a b).order - leaves (join a b) - 1) (leaves (join a b)-2)) := by
  have xa := tips_le a
  have xb := tips_le b
  have pa := tips_pos ha
  have pb := tips_pos hb
  rw [join_order,join_leaves ha hb,core_agrees h ha _ hb,join_comm,
    core_agrees h hb _ (core_pos ha),core,core,
    join_tower, ← tower_add,join_comm]
  let q := b.wt-tips b+(a.wt-tips a)
  let z := tower q (stick^tips a)
  have hz : Pos z := tower_pos _ (pos_star pa)
  have eb : stick ^ tips b = stick * stick ^ (tips b-1) := by
    rw [← pow_succ',Nat.sub_add_cancel pb]
  change f (join z (stick^tips b)) = _
  rw [eb,← shift h hz pos_stick,
    gather h q (pos_star pa) _ _ pos_stick,← pow_add,join_tower]
  have em : a.wt+b.wt+2-(tips a+tips b)-1=q+1 := by unfold q;omega
  rw [broom,em,tower_succ,show tips a + tips b-2+1=tips a+(tips b-1) by omega]
  rfl

theorem wide_root (u : Tree) (hu : 3 ≤ u.order) :
    ∃ a, forgetT a = u ∧ 2 ≤ width a := by
  obtain ⟨a,rfl⟩ := forgetT_surj u
  induction a using branches_induction with
  | one => simp at hu
  | step a b _ _ =>
    by_cases e : a = 1
    · subst a
      have hb : b ≠ 1 := by intro h; subst b; simp at hu
      refine ⟨b*parent 1,(forgetT_join _ _).symm,?_⟩
      rw [width_mul,width_parent]
      have := (pos_width b).mp ((pos_iff b).mpr hb)
      omega
    exact ⟨_,rfl,by rw [width_mul,width_parent]; have := (pos_width a).mp ((pos_iff a).mpr e);omega⟩

theorem star_of_all {a : RTree} (h : ∀ b ∈ a.children, b = 1) : a = stick ^ width a := by
  suffices ∀ t : Multiset RTree, (∀ b ∈ t, b = 1) → node t = stick ^ t.card by
    simpa [width] using this a.children h
  intro t ht
  induction t using Multiset.induction_on with
  | empty => rw [Multiset.card_zero,pow_zero];rfl
  | cons a t ih =>
    have ha := ht a (Multiset.mem_cons_self ..)
    have e := ih (fun b hb => ht b (Multiset.mem_cons_of_mem hb))
    rw [node_cons,e,ha,Multiset.card_cons,pow_succ]; rfl

theorem wide_ends {a : RTree} (ha : 2 ≤ width a) :
    a = stick ^ width a ∨ ∃ x y, Pos x ∧ Pos y ∧ forgetT a = join x y := by
  by_cases e : ∀ b ∈ a.children, b=1
  · exact .inl (star_of_all e)
  push Not at e
  obtain ⟨y,hy,hne⟩ := e
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hy
  refine .inr ⟨node t,y,?_,(pos_iff _).mpr hne,?_⟩
  · rw [pos_width,width,children_node]
    rw [width,ht,Multiset.card_cons] at ha; omega
  rw [join,← node_cons,← ht,node_children]

theorem leaf_bounds {u : Tree} (hu : 3 ≤ u.order) :
    2 ≤ leaves u ∧ leaves u < u.order := by
  obtain ⟨a,rfl,ha⟩ := wide_root u hu
  rcases wide_ends ha with e | ⟨x,y,hx,hy,he⟩
  · have et := congrArg tips e
    rw [tips_star] at et
    rw [leaf_formula,ite_eq_right (by omega : width a ≠ 1),order_forgetT,order_eq]
    have := tips_le a; omega
  rw [he,join_order,join_leaves hx hy]
  have := tips_le x;have := tips_le y;have := tips_pos hx;have := tips_pos hy
  omega

theorem slide_value (h : SlideInvariant f) {u : Tree} (hu : 3 ≤ u.order) :
    f u = f (broom (u.order - leaves u - 1) (leaves u-2)) := by
  obtain ⟨a,rfl,ha⟩ := wide_root u hu
  rcases wide_ends ha with e | ⟨x,y,hx,hy,he⟩
  · rw [e,order_forgetT,order_eq,wt_star,leaf_formula,tips_star,width_star,
      ite_eq_right (by omega : width a ≠ 1),add_zero,
      show width a+1-width a-1=0 by omega,broom,tower_zero,
      ← pow_succ,show width a-2+1+1=width a by omega]
  rw [he]
  exact to_broom h hx hy

end Subtree
end Six
