import Std

/-!
# Exact convergence in an even-divisor family of i-Mark games

Lean 4.16.0, standard library only. A heap move subtracts one or divides
exactly by a member of D. A guess uses the true values at division followers
and propagates its own value along subtraction moves. Time zero is the seed.
-/
namespace IMark

private def ceilingOf : List Nat → Nat
  | [] => 0
  | a :: as => max a (ceilingOf as)

private theorem le_ceiling {a : Nat} {xs : List Nat} (h : a ∈ xs) :
    a ≤ ceilingOf xs := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | hb
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hb) (Nat.le_max_right _ _)

private def scan (xs : List Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 => if start ∈ xs then scan xs (start+1) fuel else start

/-- The least excluded natural number. -/
def mex (xs : List Nat) : Nat := scan xs 0 (ceilingOf xs + 1)

private theorem scan_spec (xs : List Nat) (i fuel : Nat)
    (h : ceilingOf xs < i + fuel) :
    i ≤ scan xs i fuel ∧ scan xs i fuel ∉ xs ∧
      ∀ j, i ≤ j → j < scan xs i fuel → j ∈ xs := by
  induction fuel generalizing i with
  | zero =>
    simp only [scan]
    exact ⟨Nat.le_refl _, fun hi => by have := le_ceiling hi; omega,
      fun j h₁ h₂ => by omega⟩
  | succ f ih =>
    simp only [scan]
    split <;> rename_i hi
    · obtain ⟨a,b,c⟩ := ih (i+1) (by omega)
      exact ⟨by omega,b,fun j hj hj' => by
        by_cases e : j = i
        · simpa [e] using hi
        · exact c j (by omega) hj'⟩
    · exact ⟨Nat.le_refl _, hi, fun j h₁ h₂ => by omega⟩

theorem mex_spec (xs : List Nat) :
    mex xs ∉ xs ∧ ∀ j, j < mex xs → j ∈ xs := by
  obtain ⟨_,a,b⟩ := scan_spec xs 0 (ceilingOf xs + 1) (by omega)
  exact ⟨a, fun j => b j (Nat.zero_le _)⟩

private theorem mex_eq {xs : List Nat} {v : Nat} (out : v ∉ xs)
    (below : ∀ j, j < v → j ∈ xs) : mex xs = v := by
  obtain ⟨a,b⟩ := mex_spec xs
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt (fun h => out (b _ h))
  · exact Nat.le_of_not_lt (fun h => a (below _ h))

private theorem mex_zero {xs : List Nat} : mex xs = 0 ↔ 0 ∉ xs := by
  constructor
  · intro h; simpa [h] using (mex_spec xs).1
  · intro h; exact mex_eq h (by omega)

/-- Only proper, exact division followers are returned. -/
def quotients (D : List Nat) (n : Nat) : List (Fin n) :=
  D.filterMap fun d =>
    if h : 1 < d ∧ d ∣ n ∧ n / d < n then some ⟨n / d, h.2.2⟩ else none

def grundy (D : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mex (grundy D n :: (quotients D (n+1)).map (fun q => grundy D q.val))
termination_by n => n
decreasing_by all_goals first | decreasing_trivial | exact Fin.isLt _

def divValues (D : List Nat) (n : Nat) : List Nat :=
  (quotients D n).map fun q => grundy D q.val

def step (D : List Nat) (n previous : Nat) : Nat :=
  mex (previous :: divValues D n)

theorem grundy_succ (D : List Nat) (n : Nat) :
    grundy D (n+1) = step D (n+1) (grundy D n) := by
  rw [grundy]; rfl

private theorem mem_div {D : List Nat} {n v : Nat} (hn : 0 < n) :
    v ∈ divValues D n ↔
    ∃ d ∈ D, 1 < d ∧ d ∣ n ∧ grundy D (n/d) = v := by
  simp only [divValues, List.mem_map, quotients, List.mem_filterMap]
  constructor
  · rintro ⟨q,⟨d,hd,h⟩,hv⟩
    split at h
    · rename_i hh; cases h; exact ⟨d,hd,hh.1,hh.2.1,hv⟩
    · contradiction
  · rintro ⟨d,hd,h1,h2,hv⟩
    have h3 := Nat.div_lt_self hn h1
    exact ⟨⟨n/d,h3⟩,⟨d,hd,by simp [h1,h2,h3]⟩,hv⟩

/-- Value after t updates, starting at heap n with guessed value seed. -/
def guess (D : List Nat) (n seed : Nat) : Nat → Nat
  | 0 => seed
  | t+1 => step D (n+t+1) (guess D n seed t)

private theorem persists {D : List Nat} {n x y t u : Nat}
    (h : guess D n x t = guess D n y t) (hu : t ≤ u) :
    guess D n x u = guess D n y u := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hu
  induction j with
  | zero => exact h
  | succ j ih =>
    change step D _ (guess D n x (t+j)) = step D _ (guess D n y (t+j))
    rw [ih (by omega)]

/-- Any positive even divisor is allowed, and 2 must be available. -/
structure EvenRules (D : List Nat) : Prop where
  two : 2 ∈ D
  valid : ∀ d ∈ D, 2 ≤ d ∧ 2 ∣ d

private theorem odd_step {D : List Nat} (h : EvenRules D) {n : Nat}
    (odd : n % 2 = 1) (x : Nat) :
    step D n x = (if x = 0 then 1 else 0) := by
  have empty : divValues D n = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨d,hd,_,dvd,_⟩ := (mem_div (by omega)).mp hv
    have := Nat.dvd_trans (h.valid d hd).2 dvd
    omega
  simp only [step, empty]
  split <;> rename_i hx
  · subst x; decide
  · apply mex_zero.mpr; simpa using Ne.symm hx

private theorem zero_forces {D : List Nat} {n x : Nat}
    (h : 0 ∈ divValues D n) : step D n x ≠ 0 := by
  intro e
  exact (mex_zero.mp e) (List.mem_cons_of_mem _ h)

private theorem start_data {D : List Nat} (h : EvenRules D) :
    grundy D 1 = 1 ∧ grundy D 2 = 0 ∧ grundy D 3 = 1 ∧
    grundy D 4 ≠ 0 ∧ grundy D 5 = 0 := by
  have g0 : grundy D 0 = 0 := by rw [grundy]
  have g1 : grundy D 1 = 1 := by
    rw [grundy_succ D 0, odd_step h (by decide), g0]; rfl
  have g2 : grundy D 2 = 0 := by
    rw [grundy_succ D 1]; apply mex_zero.mpr
    intro hv
    rcases List.mem_cons.mp hv with a | a
    · omega
    · obtain ⟨d,_,hd,hdiv,hv⟩ := (mem_div (by decide)).mp a
      have := Nat.le_of_dvd (by decide) hdiv
      have : d = 2 := by omega
      subst d; change grundy D 1 = 0 at hv; omega
  have g3 : grundy D 3 = 1 := by
    rw [grundy_succ D 2, odd_step h (by decide), g2]; rfl
  have g4 : grundy D 4 ≠ 0 := by
    rw [grundy_succ D 3]; apply zero_forces
    exact (mem_div (by decide)).mpr ⟨2,h.two,by decide,by decide,g2⟩
  have g5 : grundy D 5 = 0 := by
    rw [grundy_succ D 4, odd_step h (by decide), if_neg g4]
  exact ⟨g1,g2,g3,g4,g5⟩

private theorem odd_zero {D : List Nat} (h : EvenRules D) {n : Nat}
    (hn : 5 ≤ n) (ho : n % 2 = 1) : grundy D n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n = 5
    · subst n; exact (start_data h).2.2.2.2
    · obtain ⟨m,hm⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
      have hz := ih m (by omega) (by omega) (by omega)
      have hp : grundy D (m+1) ≠ 0 := by
        rw [grundy_succ]; intro eq
        exact (mex_zero.mp eq) (List.mem_cons.mpr (Or.inl hz.symm))
      rw [hm, grundy_succ D (m+1), odd_step h (by omega), if_neg hp]

private theorem reset {D : List Nat} (h : EvenRules D) {m n t : Nat}
    (pos : n < m) (even : m%2=0) (hz : 0 ∈ divValues D m)
    (limit : m+1 ≤ n+t) (x y : Nat) : guess D n x t = guess D n y t := by
  obtain ⟨s,hs⟩ : ∃ s, m = n+s+1 := ⟨m-n-1,by omega⟩
  apply persists (t := s+2) _ (by omega)
  have one (seed : Nat) : guess D n seed (s+2) = 0 := by
    change step D (n+s+1+1) (step D (n+s+1) (guess D n seed s)) = 0
    rw [←hs, odd_step h (by omega), if_neg (zero_forces hz)]
  rw [one, one]

private theorem late {D : List Nat} (h : EvenRules D) (n x y : Nat)
    (hn : 6 ≤ n) : guess D n x 5 = guess D n y 5 := by
  let m := 4*((n+2)/4)+2
  have bounds : n < m ∧ m ≤ n+4 ∧ 10 ≤ m ∧ (m/2)%2=1 := by dsimp [m]; omega
  apply reset h (m:=m) bounds.1 (by dsimp [m]; omega) _ (by omega)
  apply (mem_div (by omega)).mpr
  exact ⟨2,h.two,by decide,by dsimp [m]; omega,odd_zero h (by omega) bounds.2.2.2⟩

private theorem atFour {D : List Nat} (h : EvenRules D) :
    0 ∈ divValues D 4 :=
  (mem_div (by decide)).mpr ⟨2,h.two,by decide,by decide,(start_data h).2.1⟩

/-- The five-step conclusion is uniform in the number and size of the even divisors. -/
theorem five_of_four {D : List Nat} (h : EvenRules D) (four : 4 ∈ D)
    (n x y t : Nat) (ht : 5 ≤ t) : guess D n x t = guess D n y t := by
  by_cases a : n < 4
  · exact reset h a (by decide) (atFour h) (by omega) x y
  by_cases b : n < 6
  · have hz : 0 ∈ divValues D 8 :=
      (mem_div (by decide)).mpr ⟨4,four,by decide,by decide,(start_data h).2.1⟩
    exact reset h (by omega) (by decide) hz (by omega) x y
  exact persists (late h n x y (by omega)) ht

/-- Seven steps always suffice, even when 4 is unavailable. -/
theorem seven {D : List Nat} (h : EvenRules D) (n x y t : Nat)
    (ht : 7 ≤ t) : guess D n x t = guess D n y t := by
  by_cases a : n < 4
  · exact reset h a (by decide) (atFour h) (by omega) x y
  by_cases b : n < 6
  · have hz : 0 ∈ divValues D 10 :=
      (mem_div (by decide)).mpr ⟨2,h.two,by decide,by decide,(start_data h).2.2.2.2⟩
    exact reset h (by omega) (by decide) hz (by omega) x y
  exact persists (late h n x y (by omega)) (by omega)

private theorem even_positive {D : List Nat} (h : EvenRules D) {n : Nat}
    (hn : 6 ≤ n) (he : n % 2 = 0) : grundy D n ≠ 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  have hz : grundy D j = 0 := odd_zero h (by omega) (by omega)
  rw [grundy_succ]; intro bad
  exact (mex_zero.mp bad) (List.mem_cons.mpr (Or.inl hz.symm))

private theorem small_divisor {n d : Nat} (hn : n ≤ 10) (hp : 0 < n)
    (hd : 1 < d) (he : 2 ∣ d) (hv : d ∣ n) :
    (n = 6 → d = 2 ∨ d = 6) ∧
    (n = 8 → d = 2 ∨ d = 4 ∨ d = 8) ∧
    (n = 10 → d = 2 ∨ d = 10) := by
  have check : ∀ n d : Fin 11, 0 < n.val → 1 < d.val → 2 ∣ d.val → d.val ∣ n.val →
      (n.val = 6 → d.val = 2 ∨ d.val = 6) ∧
      (n.val = 8 → d.val = 2 ∨ d.val = 4 ∨ d.val = 8) ∧
      (n.val = 10 → d.val = 2 ∨ d.val = 10) := by decide
  have := Nat.le_of_dvd hp hv
  exact check ⟨n,by omega⟩ ⟨d,by omega⟩ hp hd he hv

private theorem atTen {D : List Nat} (h : EvenRules D) (v : Nat) :
    v ∈ divValues D 10 ↔ v = 0 ∨ (10 ∈ D ∧ v = 1) := by
  obtain ⟨g1,_,_,_,g5⟩ := start_data h
  constructor
  · intro hv
    obtain ⟨d,hd,hp,dvd,eq⟩ := (mem_div (by decide)).mp hv
    rcases (small_divisor (by decide) (by decide) hp (h.valid _ hd).2 dvd).2.2 rfl with rfl | rfl
    · left; exact eq.symm.trans g5
    · right; exact ⟨hd,eq.symm.trans g1⟩
  · rintro (rfl | ⟨hd,rfl⟩)
    · exact (mem_div (by decide)).mpr ⟨2,h.two,by decide,by decide,g5⟩
    · exact (mem_div (by decide)).mpr ⟨10,hd,by decide,by decide,g1⟩

private theorem ten_merges {D : List Nat} (h : EvenRules D) (ten : 10 ∈ D)
    (x : Nat) (hx : x ≤ 1) : step D 10 x = 2 := by
  apply mex_eq
  · simp only [List.mem_cons, atTen h]; omega
  · intro j hj
    apply List.mem_cons_of_mem
    exact (atTen h j).mpr (by rcases (show j=0 ∨ j=1 by omega) with a|a
                              · exact Or.inl a
                              · exact Or.inr ⟨ten,a⟩)

/-- Adding divisor 10 permits convergence one step earlier in the initial transient. -/
theorem six_of_ten {D : List Nat} (h : EvenRules D) (ten : 10 ∈ D)
    (n x y t : Nat) (ht : 6 ≤ t) : guess D n x t = guess D n y t := by
  by_cases a : n < 4
  · exact reset h a (by decide) (atFour h) (by omega) x y
  by_cases b : 6 ≤ n
  · exact persists (late h n x y b) (by omega)
  obtain ⟨s,hs⟩ : ∃ s, n+s+1=9 := ⟨8-n,by omega⟩
  apply persists (t:=s+2) _ (by omega)
  have endVal (z : Nat) : guess D n z (s+2) = 2 := by
    change step D (n+s+1+1) (step D (n+s+1) (guess D n z s)) = 2
    rw [hs]
    apply ten_merges h ten
    rw [odd_step h (by decide)]; split <;> decide
  rw [endVal,endVal]

/-- Number of distinct legal followers bounds the admissible seed at the
starting heap, as in the paper. Upper bounds above hold even for arbitrary seeds. -/
def legalSeed (D : List Nat) : Nat → Nat → Prop
  | 0, x => x = 0
  | n+1, x => x ≤ 1 + ((((quotients D (n+1)).map Fin.val).eraseDups).filter (· != n)).length

def Uniform (D : List Nat) (c : Nat) : Prop :=
  ∀ n x y, legalSeed D n x → legalSeed D n y →
    ∀ t, c ≤ t → guess D n x t = guess D n y t

def Sharp (D : List Nat) (c : Nat) : Prop :=
  Uniform D c ∧ ∀ b, b < c → ¬ Uniform D b

private theorem lower_of_witness {D : List Nat} {b n t : Nat} (hn : 0 < n)
    (hb : b ≤ t) (w : guess D n 0 t ≠ guess D n 1 t) : ¬ Uniform D b := by
  intro hyp
  cases n with
  | zero => omega
  | succ n => exact w (hyp _ 0 1 (by simp [legalSeed]) (by simp [legalSeed]) t hb)

private theorem no_zero_at_six_eight {D : List Nat} (h : EvenRules D) (no4 : 4 ∉ D) :
    0 ∉ divValues D 6 ∧ 0 ∉ divValues D 8 := by
  obtain ⟨g1,_,g3,g4,_⟩ := start_data h
  constructor
  · intro hz
    obtain ⟨d,hd,hp,dvd,eq⟩ := (mem_div (by decide)).mp hz
    rcases (small_divisor (by decide) (by decide) hp (h.valid _ hd).2 dvd).1 rfl with rfl | rfl
    · exact (by omega : grundy D 3 ≠ 0) eq
    · exact (by omega : grundy D 1 ≠ 0) eq
  · intro hz
    obtain ⟨d,hd,hp,dvd,eq⟩ := (mem_div (by decide)).mp hz
    rcases (small_divisor (by decide) (by decide) hp (h.valid _ hd).2 dvd).2.1 rfl with rfl | rfl | rfl
    · exact g4 eq
    · exact no4 hd
    · exact (by omega : grundy D 1 ≠ 0) eq

private theorem carry {D : List Nat} (h : EvenRules D) {m : Nat}
    (ho : (m+1)%2=1) (hz : 0 ∉ divValues D m) (x : Nat) (hx : x ≤ 1) :
    step D (m+1) (step D m x) = x := by
  rw [odd_step h ho]
  have eql : step D m x = 0 ↔ x ≠ 0 := by
    change mex _ = 0 ↔ _
    rw [mex_zero]; simp [hz,eq_comm]
  split <;> rename_i hh
  · have := eql.mp hh; omega
  · by_cases a : x=0
    · exact a.symm
    · exact False.elim (hh (eql.mpr a))

private theorem zero_only_distinguishes {D : List Nat} {m : Nat}
    (hz : ∀ v, v ∈ divValues D m ↔ v=0) : step D m 1 ≠ step D m 0 := by
  have a : step D m 1 = 2 := by
    apply mex_eq
    · simp [hz]
    · intro j hj; simp only [List.mem_cons,hz]; omega
  have b : step D m 0 = 1 := by
    apply mex_eq
    · simp [hz]
    · intro j hj; simp only [List.mem_cons,hz]; omega
  omega

private theorem at_nine_guesses {D : List Nat} (h : EvenRules D) (no4 : 4 ∉ D) :
    guess D 4 0 5 = 1 ∧ guess D 4 1 5 = 0 := by
  obtain ⟨s,e⟩ := no_zero_at_six_eight h no4
  have base (x : Nat) : guess D 4 x 5 =
      step D 9 (step D 8 (step D 7 (step D 6 (step D 5 x)))) := rfl
  have q (x : Nat) (hx : x ≤ 1) : step D 9 (step D 8 (step D 7 (step D 6 x))) = x := by
    rw [carry h (by decide) s x hx, carry h (by decide) e x hx]
  constructor
  · rw [base, odd_step h (show 5%2=1 by decide) 0, if_pos rfl]
    exact q 1 (by decide)
  · rw [base, odd_step h (show 5%2=1 by decide) 1, if_neg (by decide : (1:Nat) ≠ 0)]
    exact q 0 (by decide)

theorem sharp_six {D : List Nat} (h : EvenRules D) (no4 : 4 ∉ D) (ten : 10 ∈ D) :
    Sharp D 6 := by
  refine ⟨fun n x y _ _ t ht => six_of_ten h ten n x y t ht,?_⟩
  intro b hb
  obtain ⟨a,c⟩ := at_nine_guesses h no4
  exact lower_of_witness (n:=4) (t:=5) (by decide) (by omega) (by omega)

theorem sharp_seven {D : List Nat} (h : EvenRules D) (no4 : 4 ∉ D) (no10 : 10 ∉ D) :
    Sharp D 7 := by
  refine ⟨fun n x y _ _ t ht => seven h n x y t ht,?_⟩
  intro b hb
  obtain ⟨a,c⟩ := at_nine_guesses h no4
  apply lower_of_witness (n:=4) (t:=6) (by decide) (by omega)
  change step D 10 (guess D 4 0 5) ≠ step D 10 (guess D 4 1 5)
  rw [a,c]
  exact zero_only_distinguishes (fun v => by simp [atTen h,no10])

private theorem common_multiple (D : List Nat) (hp : ∀ d ∈ D, 0 < d) :
    ∃ l, 0 < l ∧ ∀ d ∈ D, d ∣ l := by
  induction D with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons a as ih =>
    obtain ⟨l,hl,hm⟩ := ih (fun d hd => hp d (List.mem_cons_of_mem _ hd))
    refine ⟨a*l,Nat.mul_pos (hp a (by simp)) hl,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (hm d hd) (Nat.dvd_mul_left _ _)

/-- At a large common multiple all division followers are positive; two
positions later the only divisor is 2 and its follower has value zero. -/
private theorem delayed_window {D : List Nat} (h : EvenRules D) :
    ∃ n, 0 < n ∧ n%2=0 ∧ 0 ∉ divValues D (n+2) ∧
      ∀ v, v ∈ divValues D (n+4) ↔ v=0 := by
  obtain ⟨l,hl,hm⟩ := common_multiple D (fun d hd => by have := (h.valid d hd).1; omega)
  refine ⟨8*l-2,by omega,by omega,?_,?_⟩
  · have shift : 8*l-2+2 = 8*l := by omega
    rw [shift]
    intro hz
    obtain ⟨d,hd,_,_,eq⟩ := (mem_div (by omega)).mp hz
    have hdvd := hm d hd
    have qpos : 0 < l/d := by
      have prod := Nat.div_mul_cancel hdvd
      by_cases eq0 : l/d = 0
      · simp [eq0] at prod
        omega
      · exact Nat.pos_of_ne_zero eq0
    rw [Nat.mul_div_assoc 8 hdvd] at eq
    exact even_positive h (by omega) (by omega) eq
  · have shift : 8*l-2+4 = 8*l+2 := by omega
    rw [shift]
    intro v
    have halfZero : grundy D ((8*l+2)/2) = 0 := odd_zero h (by omega) (by omega)
    constructor
    · intro hv
      obtain ⟨d,hd,hp,dvd,eq⟩ := (mem_div (by omega)).mp hv
      have mult : d ∣ 8*l := Nat.dvd_trans (hm d hd) (Nat.dvd_mul_left _ _)
      have two := (Nat.dvd_add_iff_right mult).mpr dvd
      have := Nat.le_of_dvd (by decide : 0 < 2) two
      have ed : d = 2 := by omega
      subst d; exact eq.symm.trans halfZero
    · rintro rfl
      exact (mem_div (by omega)).mpr ⟨2,h.two,by decide,by omega,halfZero⟩

theorem sharp_five {D : List Nat} (h : EvenRules D) (four : 4 ∈ D) : Sharp D 5 := by
  refine ⟨fun n x y _ _ t ht => five_of_four h four n x y t ht,?_⟩
  intro b hb
  obtain ⟨n,hn,he,hz,onlyZero⟩ := delayed_window h
  apply lower_of_witness hn (show b ≤ 4 by omega)
  have atThree (x : Nat) : guess D n x 3 = (if x=0 then 1 else 0) := by
    change step D (n+2+1) (step D (n+2) (step D (n+1) x)) = _
    rw [odd_step h (show (n+1)%2=1 by omega)]
    apply carry h (by omega) hz
    split <;> decide
  change step D (n+4) (guess D n 0 3) ≠ step D (n+4) (guess D n 1 3)
  rw [atThree,atThree]
  exact zero_only_distinguishes onlyZero

/-- Exact least convergence time for every finite even divisor set containing 2. -/
theorem classification {D : List Nat} (h : EvenRules D) :
    Sharp D (if 4 ∈ D then 5 else if 10 ∈ D then 6 else 7) := by
  split <;> rename_i four
  · exact sharp_five h four
  · split <;> rename_i ten
    · exact sharp_six h four ten
    · exact sharp_seven h four ten

theorem paper_example : Sharp [2,4] 5 := by
  apply sharp_five _ (by decide)
  constructor
  · decide
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl <;> decide

theorem true_seed (D : List Nat) (n t : Nat) :
    guess D n (grundy D n) t = grundy D (n+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step D (n+t+1) (guess D n (grundy D n) t) = grundy D (n+t+1)
    rw [ih,grundy_succ D (n+t)]

/-- Beyond the classified time even an unrestricted natural seed gives the true value. -/
theorem recovers_grundy {D : List Nat} (h : EvenRules D) (n x t : Nat)
    (ht : (if 4 ∈ D then 5 else if 10 ∈ D then 6 else 7) ≤ t) :
    guess D n x t = grundy D (n+t) := by
  rw [←true_seed D n t]
  split at ht <;> rename_i four
  · exact five_of_four h four n x _ t ht
  · split at ht <;> rename_i ten
    · exact six_of_ten h ten n x _ t ht
    · exact seven h n x _ t ht

#print axioms IMark.classification
#print axioms IMark.paper_example
#print axioms IMark.recovers_grundy

end IMark
