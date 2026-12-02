import LocalRule
import WallData

namespace LeaperWall

instance decSmall (i j : Nat) : Decidable (small i j) := by
  unfold small
  infer_instance

instance decLarge (e : Bool) (i j : Nat) : Decidable (large e i j) := by
  unfold large
  infer_instance

def checkCell (tab : Nat → Nat → Nat) (dom : Nat → Nat → Prop)
    [∀ i j, Decidable (dom i j)] (i j : Nat) : Bool :=
  if dom i j then
    tab i j == mex ((if dom (i+1) j then [tab (i+1) j] else []) ++
      (if dom i (j+1) then [tab i (j+1)] else []) ++
      (if dom (i+1) (j+1) then [tab (i+1) (j+1)] else []))
  else true

def checkGrid (tab : Nat → Nat → Nat) (dom : Nat → Nat → Prop)
    [∀ i j, Decidable (dom i j)] : Bool :=
  (List.range 33).all fun i => (List.range 32).all (checkCell tab dom i)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem checkSmall : checkGrid smallTable small = true := by decide +kernel

def largeTable (e : Bool) : Nat → Nat → Nat :=
  if e then largeTableTrue else largeTableFalse

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem checkLarge (e : Bool) : checkGrid (largeTable e) (large e) = true := by
  cases e <;> decide +kernel

theorem check_spec (tab : Nat → Nat → Nat) (dom : Nat → Nat → Prop)
    [∀ i j, Decidable (dom i j)]
    (hc : checkGrid tab dom = true)
    (hbounded : ∀ i j, dom i j → i < 33 ∧ j < 32)
    (i j : Nat) (hd : dom i j) :
    tab i j = mex ((if dom (i+1) j then [tab (i+1) j] else []) ++
      (if dom i (j+1) then [tab i (j+1)] else []) ++
      (if dom (i+1) (j+1) then [tab (i+1) (j+1)] else [])) := by
  obtain ⟨hi,hj⟩ := hbounded i j hd
  have h := List.all_eq_true.mp
      (List.all_eq_true.mp hc i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  rw [checkCell, if_pos hd] at h
  exact beq_iff_eq.mp h

theorem small_bound (i j : Nat) (hd : small i j) : i < 33 ∧ j < 32 := by
  rcases hd with h | h <;> omega

theorem large_bound (e : Bool) (i j : Nat) (hd : large e i j) : i < 33 ∧ j < 32 := by
  rcases hd with h | h | h | h <;> omega

theorem smallValues :
    smallTable 0 0 = 3 ∧ smallTable 1 0 = 0 ∧ smallTable 0 1 = 2 ∧ smallTable 1 1 = 1 := by
  decide +kernel

theorem largeValue (e : Bool) : largeTable e 0 0 = 2 := by
  cases e <;> decide +kernel

/-- A sharp necessary wall cutoff for the m=15 parameter slice.
    It is not a refutation of an unspecified "away from the axes" claim. -/
theorem failure_at_p_minus_a_minus_one (a b : Nat) (ha : 0 < a)
    (hlo : 29*a ≤ b) (hhi : b ≤ 30*a) :
    let p := 30*a+b
    let r := 30*b+a
    let x := 30*b-28*a
    let y := p-a-1
    a+b ≤ y ∧ y < x ∧ x ≤ y+(r-p) ∧
      ¬ Leaper.ruleAt (grundy a b) a b p r x y := by
  dsimp only
  have hb : 0 < b := by omega
  let x := 30*b-28*a
  have hx : x = 30*b-28*a := rfl
  let y := 30*a+b-a-1
  have hy : y = 30*a+b-a-1 := rfl
  let p := 30*a+b
  have hp : p = 30*a+b := rfl
  let r := 30*b+a
  have hr : r = 30*b+a := rfl
  change a+b ≤ y ∧ y < x ∧ x ≤ y+(r-p) ∧
    ¬ Leaper.ruleAt (grundy a b) a b p r x y
  have hy' : y = b+29*a-1 := by omega
  have he (i j : Nat) : legal a b x y i j ↔ small i j := by
    rw [hx,hy']
    exact small_profile ha hlo i j
  have hs := table_correct ha hb smallTable small he (check_spec _ _ checkSmall small_bound)
  have v0 : grundy a b x y = 3 := by
    have h := hs 0 0 (show small 0 0 by exact Or.inl ⟨rfl, by decide⟩)
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, smallValues.1] using h
  have vu : grundy a b (x-a) (y-b) = 0 := by
    have h := hs 1 0 (show small 1 0 by exact Or.inr ⟨rfl, by decide⟩)
    simpa only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, smallValues.2.1] using h
  have vv : grundy a b (x-b) (y-a) = 2 := by
    have h := hs 0 1 (show small 0 1 by exact Or.inl ⟨rfl, by decide⟩)
    simpa only [Nat.one_mul, Nat.zero_mul, Nat.zero_add, smallValues.2.2.1] using h
  have vd : grundy a b (x-(a+b)) (y-(a+b)) = 1 := by
    have h := hs 1 1 (show small 1 1 by exact Or.inr ⟨rfl, by decide⟩)
    simpa only [Nat.one_mul, Nat.add_comm a b, smallValues.2.2.2] using h
  let e := decide (b < 30*a)
  have hl (i j : Nat) : legal a b (x+p) (y+r) i j ↔ large e i j := by
    rw [show x+p=31*b+2*a by omega,show y+r=31*b+30*a-1 by omega]
    exact large_profile ha hlo hhi i j
  have vT : grundy a b (x+p) (y+r) = 2 := by
    have h := table_correct ha hb (largeTable e) (large e) hl
      (check_spec _ _ (checkLarge e) (large_bound e)) 0 0
      (show large e 0 0 by exact Or.inl ⟨by decide,by decide⟩)
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, largeValue] using h
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [Leaper.ruleAt, v0,vu,vv,vd,vT]
  decide

/-- No fixed distance from the axes, independent of a,b, suffices in this slice. -/
theorem no_absolute_wall_cutoff (R : Nat) :
    ∃ a b x y : Nat, 4 ≤ a ∧ 29*a ≤ b ∧ b ≤ 30*a ∧
      R ≤ y ∧ a+b ≤ y ∧ y < x ∧ x ≤ y+(30*b+a-(30*a+b)) ∧
      ¬ Leaper.ruleAt (grundy a b) a b (30*a+b) (30*b+a) x y := by
  let a := R+4
  let b := 29*a
  have h := failure_at_p_minus_a_minus_one a b (by dsimp [a]; omega)
    (by dsimp [b]; omega) (by dsimp [b]; omega)
  dsimp only at h
  refine ⟨a,b,30*b-28*a,30*a+b-a-1,?_,?_,?_,?_,h⟩ <;>
    dsimp [a,b] <;> omega

#print axioms failure_at_p_minus_a_minus_one
#print axioms no_absolute_wall_cutoff
end LeaperWall
