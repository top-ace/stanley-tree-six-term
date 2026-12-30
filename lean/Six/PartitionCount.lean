module
public import Six.Weights

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! A small kernel-computable recurrence for the genuine partition numbers.
The bound b is the largest allowed part, not a list length. -/
namespace Count
abbrev Box (n b : ℕ) := {d : Parts n // ∀ i, b ≤ i → d.val i = 0}

theorem bounded {n : ℕ} (d : Parts n) (i : ℕ) (hi : n ≤ i) : d.val i = 0 := by
  by_contra h
  have e : i+1 ≤ mass d.val := Finsupp.le_weight_of_ne_zero' Nat.succ h
  rw [d.property] at e
  omega

def whole (n b : ℕ) (h : n ≤ b) : Box n b ≃ Parts n where
  toFun := Subtype.val
  invFun d := ⟨d,fun i hi => bounded d i (h.trans hi)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def noPart (n b : ℕ) : Box n b ≃ {d : Box n (b+1) // d.val.val b = 0} where
  toFun d := ⟨⟨d.val, fun i hi => d.property i (by omega)⟩,d.property b le_rfl⟩
  invFun d := ⟨d.val.val, fun i hi => by
    rcases hi.eq_or_lt with rfl|he
    · exact d.property
    exact d.val.property i he⟩
  left_inv _ := rfl
  right_inv _ := rfl

def addPart (n b : ℕ) :
    Box n (b+1) ≃ {d : Box (n+(b+1)) (b+1) // d.val.val b ≠ 0} where
  toFun d := ⟨⟨⟨d.val.val + unitExp b,by rw [map_add,mass_unit,d.val.property]⟩, fun i hi => by
    rw [Finsupp.add_apply,d.property i hi,Finsupp.single_eq_of_ne (by omega : i≠b),add_zero]⟩,by
    simp [unitExp]⟩
  invFun d := ⟨⟨d.val.val.val - unitExp b,by
    have e : mass (d.val.val.val - unitExp b) + (b+1) = mass d.val.val.val :=
      Finsupp.weight_sub_single_add (w := Nat.succ) d.property
    rw [d.val.val.property] at e
    omega⟩,fun i hi => by simp [d.val.property i hi]⟩
  left_inv d := by
    apply Subtype.ext
    apply Subtype.ext
    exact add_tsub_cancel_right _ _
  right_inv d := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero d.property))

theorem card_step (n b : ℕ) (h : b+1 ≤ n) :
    Nat.card (Box n (b+1)) = Nat.card (Box n b) + Nat.card (Box (n-(b+1)) (b+1)) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm] at hr
  subst n
  rw [Nat.add_sub_cancel]
  let e := (Equiv.sumCongr (noPart (r+(b+1)) b) (addPart r b)).trans
    (Equiv.sumCompl (fun d : Box (r+(b+1)) (b+1) => d.val.val b = 0))
  rw [← Nat.card_congr e,Nat.card_sum]

theorem card_empty (n : ℕ) : Nat.card (Box n 0) = if n = 0 then 1 else 0 := by
  have h (d : Box n 0) : d.val.val = 0 := by
    ext i
    exact d.property i (Nat.zero_le _)
  split
  · subst n
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun a b => Subtype.ext (Subtype.ext ((h a).trans (h b).symm))⟩,
      ⟨⟨⟨0,map_zero _⟩,fun _ _ => rfl⟩⟩⟩
  rename_i hn
  have : IsEmpty (Box n 0) := ⟨fun d => hn (by rw [← d.val.property,h d,map_zero])⟩
  simp

noncomputable def count : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => if n = 0 then 1 else 0
  | _+1, n, 0 => if n = 0 then 1 else 0
  | r+1, n, b+1 => count r n b + if b+1 ≤ n then count r (n-(b+1)) (b+1) else 0

theorem count_correct (r n b : ℕ) (hr : n+b ≤ r) :
    count r n b = Nat.card (Box n b) := by
  induction r generalizing n b with
  | zero =>
    have : b=0 := by omega
    subst b; rw [count,card_empty]
  | succ r ih =>
    cases b with
    | zero => rw [count,card_empty]
    | succ b =>
      rw [count,ih n b (by omega)]
      split
      · rename_i h
        rw [ih _ _ (by omega),card_step n b h]
      rw [add_zero,Nat.card_congr (whole n b (by omega)),
        Nat.card_congr (whole n (b+1) (by omega))]

theorem partition_count (n : ℕ) : partitionNo n = count (n+n) n n := by
  rw [count_correct _ _ _ le_rfl,Nat.card_congr (whole n n le_rfl),parts_card]

end Count
end Six
