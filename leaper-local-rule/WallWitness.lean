import Std

namespace LeaperWall

def mex (xs : List Nat) : Nat :=
  if !xs.contains 0 then 0 else if !xs.contains 1 then 1
  else if !xs.contains 2 then 2 else 3

theorem mex_spec (xs : List Nat) (hsize : xs.length ≤ 3) :
    mex xs ∉ xs ∧ ∀ n, n < mex xs → n ∈ xs := by
  by_cases h0 : xs.contains 0
  · by_cases h1 : xs.contains 1
    · by_cases h2 : xs.contains 2
      · have z := List.contains_iff_mem.mp h0
        have o := List.contains_iff_mem.mp h1
        have t := List.contains_iff_mem.mp h2
        have h : mex xs = 3 := by simp [mex, z, o, t]
        rw [h]
        constructor
        · intro bad
          rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | ⟨q,qs⟩⟩⟩⟩ <;>
            simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hsize z o t bad <;> omega
        · intro n hn
          rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl | rfl | rfl
          · exact z
          · exact o
          · exact t
      · have h : mex xs = 2 := by simp [mex, List.contains_iff_mem.mp h0, List.contains_iff_mem.mp h1, mt List.contains_iff_mem.mpr h2]
        rw [h]
        refine ⟨mt List.contains_iff_mem.mpr h2, ?_⟩
        intro n hn
        rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
        · exact List.contains_iff_mem.mp h0
        · exact List.contains_iff_mem.mp h1
    · have h : mex xs = 1 := by simp [mex, List.contains_iff_mem.mp h0, mt List.contains_iff_mem.mpr h1]
      rw [h]
      refine ⟨mt List.contains_iff_mem.mpr h1, ?_⟩
      intro n hn
      rw [show n=0 by omega]
      exact List.contains_iff_mem.mp h0
  · have h : mex xs = 0 := by simp [mex, mt List.contains_iff_mem.mpr h0]
    rw [h]
    exact ⟨mt List.contains_iff_mem.mpr h0, fun n hn => False.elim (by omega)⟩

/-- Sprague–Grundy recurrence for the three moves (a,b), (b,a), (a+b,a+b).
    Recursion is only on legal moves. Inputs used below always have a > 0. -/
def grundy (a b : Nat) (x y : Nat) : Nat :=
  if _ : a = 0 then 0 else
  mex (
    (if _ : a ≤ x ∧ b ≤ y then [grundy a b (x-a) (y-b)] else []) ++
    (if _ : b ≤ x ∧ a ≤ y then [grundy a b (x-b) (y-a)] else []) ++
    (if _ : a+b ≤ x ∧ a+b ≤ y then [grundy a b (x-(a+b)) (y-(a+b))] else []))
termination_by x+y
decreasing_by all_goals omega

/-- Both original-coordinate feasibility tests for accumulated moves. -/
def legal (a b x y i j : Nat) : Prop :=
  i*a+j*b ≤ x ∧ i*b+j*a ≤ y

/-- Rearrange a finite downset from southwest to northeast in its move lattice. -/
def small (i j : Nat) : Prop :=
  (i = 0 ∧ j ≤ 29) ∨ (i = 1 ∧ j ≤ 28)

def large (extra : Bool) (i j : Nat) : Prop :=
  (i ≤ 2 ∧ j ≤ 31) ∨ (3 ≤ i ∧ i ≤ 30 ∧ j ≤ 30) ∨
  (i = 31 ∧ j ≤ 29) ∨ (i = 32 ∧ j = 0 ∧ extra = true)

theorem small_profile {a b : Nat} (ha : 0 < a) (hb : 29*a ≤ b) (i j : Nat) :
    legal a b (30*b-28*a) (b+29*a-1) i j ↔ small i j := by
  constructor
  · rintro ⟨hx,hy⟩
    have hi : i < 2 := by
      apply Classical.byContradiction
      intro hnot
      have hi : 2 ≤ i := by omega
      have h := Nat.mul_le_mul_right b hi
      omega
    rcases (show i=0 ∨ i=1 by omega) with h | h <;> subst i
    · refine Or.inl ⟨rfl, ?_⟩
      apply Classical.byContradiction
      intro hnot
      have hj : 30 ≤ j := by omega
      have h := Nat.mul_le_mul_right b hj
      simp only [Nat.zero_mul, Nat.zero_add] at hx
      omega
    · refine Or.inr ⟨rfl, ?_⟩
      apply Classical.byContradiction
      intro hnot
      have hj : 29 ≤ j := by omega
      have h := Nat.mul_le_mul_right a hj
      simp only [Nat.one_mul] at hy
      omega
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · have h1 := Nat.mul_le_mul_right a h
      have h2 := Nat.mul_le_mul_right b h
      simp only [legal, Nat.zero_mul, Nat.zero_add]
      omega
    · have h1 := Nat.mul_le_mul_right a h
      have h2 := Nat.mul_le_mul_right b h
      simp only [legal, Nat.one_mul]
      omega

theorem large_profile {a b : Nat} (ha : 0 < a) (hb : 29*a ≤ b) (hb' : b ≤ 30*a)
    (i j : Nat) : legal a b (31*b+2*a) (31*b+30*a-1) i j ↔
      large (decide (b < 30*a)) i j := by
  constructor
  · rintro ⟨hx,hy⟩
    have hi : i ≤ 32 := by
      apply Classical.byContradiction
      intro hnot
      have hi : 33 ≤ i := by omega
      have h := Nat.mul_le_mul_right b hi
      omega
    by_cases h2 : i ≤ 2
    · refine Or.inl ⟨h2, ?_⟩
      apply Classical.byContradiction
      intro hnot
      have hj : 32 ≤ j := by omega
      have h := Nat.mul_le_mul_right b hj
      omega
    by_cases h30 : i ≤ 30
    · refine Or.inr (Or.inl ⟨by omega, h30, ?_⟩)
      apply Classical.byContradiction
      intro hnot
      have hj : 31 ≤ j := by omega
      have h := Nat.mul_le_mul_right b hj
      have h' := Nat.mul_le_mul_right a (show 3 ≤ i by omega)
      omega
    rcases (show i = 31 ∨ i = 32 by omega) with h | h <;> subst i
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      apply Classical.byContradiction
      intro hnot
      have hj : 30 ≤ j := by omega
      have h := Nat.mul_le_mul_right a hj
      omega
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_, decide_eq_true (by omega)⟩))
      apply Classical.byContradiction
      intro hnot
      have hj : 1 ≤ j := by omega
      have h := Nat.mul_le_mul_right a hj
      omega
  · rintro (⟨hi,hj⟩|⟨_,hi,hj⟩|⟨rfl,hj⟩|⟨rfl,rfl,h⟩)
    · have h1 := Nat.mul_le_mul_right a hi
      have h2 := Nat.mul_le_mul_right b hi
      have h3 := Nat.mul_le_mul_right a hj
      have h4 := Nat.mul_le_mul_right b hj
      unfold legal
      omega
    · have h1 := Nat.mul_le_mul_right a hi
      have h2 := Nat.mul_le_mul_right b hi
      have h3 := Nat.mul_le_mul_right a hj
      have h4 := Nat.mul_le_mul_right b hj
      unfold legal
      omega
    · have h1 := Nat.mul_le_mul_right a hj
      have h2 := Nat.mul_le_mul_right b hj
      unfold legal
      omega
    · have h' := of_decide_eq_true h
      simp only [legal, Nat.zero_mul, Nat.add_zero]
      omega

/-- A transition in the lattice is legal iff the associated board move is legal. -/
theorem accumStep {a b x y i j d e : Nat} (h : legal a b x y i j) :
    legal a b x y (i+d) (j+e) ↔
      d*a+e*b ≤ x-(i*a+j*b) ∧ d*b+e*a ≤ y-(i*b+j*a) := by
  unfold legal at *
  simp only [Nat.add_mul]
  omega

/-- A locally certified table agrees with Grundy on every feasible lattice state. -/
theorem table_correct {a b x y : Nat} (ha : 0 < a) (hb : 0 < b)
    (tab : Nat → Nat → Nat) (dom : Nat → Nat → Prop)
    [dec : ∀ i j, Decidable (dom i j)]
    (he : ∀ i j, legal a b x y i j ↔ dom i j)
    (hc : ∀ i j, dom i j → tab i j = mex (
      (if dom (i+1) j then [tab (i+1) j] else []) ++
      (if dom i (j+1) then [tab i (j+1)] else []) ++
      (if dom (i+1) (j+1) then [tab (i+1) (j+1)] else [])))
    (i j : Nat) (h : dom i j) :
    grundy a b (x-(i*a+j*b)) (y-(i*b+j*a)) = tab i j := by
  let size := fun i j => (x-(i*a+j*b))+(y-(i*b+j*a))
  have t : ∀ n i j, size i j = n → dom i j →
      grundy a b (x-(i*a+j*b)) (y-(i*b+j*a)) = tab i j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i j hn hd
      have hl := (he i j).mpr hd
      have hu := (accumStep (d:=1) (e:=0) hl).symm.trans (he (i+1) j)
      have hv := (accumStep (d:=0) (e:=1) hl).symm.trans (he i (j+1))
      have hs := (accumStep (d:=1) (e:=1) hl).symm.trans (he (i+1) (j+1))
      simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hu hv hs
      rw [show b+a = a+b by omega] at hs
      unfold size at hn
      rw [grundy.eq_def]
      simp only [dif_neg (by omega : a ≠ 0)]
      rw [hc i j hd]
      have sim (d e : Nat) (hne : d*a+e*b>0)
          (hv' : d*a+e*b ≤ x-(i*a+j*b) ∧ d*b+e*a ≤ y-(i*b+j*a)) :
          grundy a b (x-(i*a+j*b)-(d*a+e*b)) (y-(i*b+j*a)-(d*b+e*a)) =
            tab (i+d) (j+e) := by
        have hdom := (he _ _).mp ((accumStep hl).mpr hv')
        have hx' : x-(i*a+j*b)-(d*a+e*b) = x-((i+d)*a+(j+e)*b) := by
          simp only [Nat.add_mul]; omega
        have hy' : y-(i*b+j*a)-(d*b+e*a) = y-((i+d)*b+(j+e)*a) := by
          simp only [Nat.add_mul]; omega
        have hsm : size (i+d) (j+e) < n := by
          unfold size
          rw [←hx', ←hy']
          omega
        rw [hx', hy']
        exact ih _ hsm _ _ rfl hdom
      have huEq :
          (if h' : a ≤ x-(i*a+j*b) ∧ b ≤ y-(i*b+j*a) then
            [grundy a b (x-(i*a+j*b)-a) (y-(i*b+j*a)-b)] else []) =
          (if dom (i+1) j then [tab (i+1) j] else []) := by
        by_cases h' : a ≤ x-(i*a+j*b) ∧ b ≤ y-(i*b+j*a)
        · have hh := hu.mp h'
          have hh' : 1*a+0*b ≤ x-(i*a+j*b) ∧ 1*b+0*a ≤ y-(i*b+j*a) := by simpa using h'
          simp [h', hh, (by simpa using sim 1 0 (by simpa using ha) hh')]
        · simp [h', mt hu.mpr h']
      have hvEq :
          (if h' : b ≤ x-(i*a+j*b) ∧ a ≤ y-(i*b+j*a) then
            [grundy a b (x-(i*a+j*b)-b) (y-(i*b+j*a)-a)] else []) =
          (if dom i (j+1) then [tab i (j+1)] else []) := by
        by_cases h' : b ≤ x-(i*a+j*b) ∧ a ≤ y-(i*b+j*a)
        · have hh := hv.mp h'
          have hh' : 0*a+1*b ≤ x-(i*a+j*b) ∧ 0*b+1*a ≤ y-(i*b+j*a) := by simpa using h'
          simp [h', hh, (by simpa using sim 0 1 (by simp; omega) hh')]
        · simp [h', mt hv.mpr h']
      have hsEq :
          (if h' : a+b ≤ x-(i*a+j*b) ∧ a+b ≤ y-(i*b+j*a) then
            [grundy a b (x-(i*a+j*b)-(a+b)) (y-(i*b+j*a)-(a+b))] else []) =
          (if dom (i+1) (j+1) then [tab (i+1) (j+1)] else []) := by
        by_cases h' : a+b ≤ x-(i*a+j*b) ∧ a+b ≤ y-(i*b+j*a)
        · have hh := hs.mp h'
          have hh' : 1*a+1*b ≤ x-(i*a+j*b) ∧ 1*b+1*a ≤ y-(i*b+j*a) := by
            simpa [Nat.add_comm] using h'
          simp [h', hh, (by simpa [Nat.add_comm] using sim 1 1 (by simp; omega) hh')]
        · simp [h', mt hs.mpr h']
      rw [huEq, hvEq, hsEq]
  exact t _ i j rfl h

end LeaperWall
