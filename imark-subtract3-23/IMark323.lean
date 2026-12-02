import Std
namespace IMark323
abbrev Color := Fin 4
def colors : List Color := [0, 1, 2, 3]
def mex (xs : List Color) : Color :=
  if xs.contains 0 then if xs.contains 1 then if xs.contains 2 then 3 else 2 else 1 else 0

theorem color_mem (c : Color) : c ∈ colors := by
  simp [colors]
  obtain ⟨v,hv⟩ := c
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

def options : List (Option Color) := none :: colors.map some
theorem option_mem (x : Option Color) : x ∈ options := by
  cases x <;> simp [options, color_mem]

def divCount (p : Nat) : Nat :=
  (if p % 2 = 0 then 1 else 0) + (if p % 3 = 0 then 1 else 0)

def active (p d : Nat) (c : Color) : Option Color :=
  if p % d = 0 then some c else none

def fs (g : Nat → Color) (p : Nat) : List Color :=
  [active p 2 (g (p/2)), active p 3 (g (p/3))].filterMap id

theorem fs_length (g : Nat → Color) (p : Nat) : (fs g p).length = divCount p := by
  by_cases a : p % 2 = 0 <;> by_cases b : p % 3 = 0 <;>
    simp [fs, active, divCount, a, b]

def valid (old : Color) (p2 p3 : Option Color) : Bool :=
  let fs := [p2,p3].filterMap id
  let a := mex (old :: fs)
  decide (a ∉ old :: fs ∧ a.val ≤ fs.length + (if old < a then 1 else 0)) &&
  colors.all (fun v => decide (v < a → v ∈ old :: fs))

theorem all_valid : colors.all (fun old =>
    options.all (fun p2 => options.all (valid old p2))) = true := by decide

theorem mex_local (g : Nat → Color) (p : Nat) (old : Color) :
    let a := mex (old :: fs g p)
    (a ∉ old :: fs g p ∧ a.val ≤ divCount p + (if old < a then 1 else 0)) ∧
      (∀ c : Color, c < a → c ∈ old :: fs g p) := by
  have h1 := List.all_eq_true.mp all_valid old (color_mem old)
  have h2 := List.all_eq_true.mp h1 _ (option_mem (active p 2 (g (p/2))))
  have h := List.all_eq_true.mp h2 _ (option_mem (active p 3 (g (p/3))))
  change (decide (mex (old :: fs g p) ∉ old :: fs g p ∧
      (mex (old :: fs g p)).val ≤ (fs g p).length +
        (if old < mex (old :: fs g p) then 1 else 0)) &&
      colors.all (fun v => decide (v < mex (old :: fs g p) → v ∈ old :: fs g p))) = true at h
  rw [Bool.and_eq_true, fs_length] at h
  exact ⟨of_decide_eq_true h.1, fun c hc =>
    (of_decide_eq_true (List.all_eq_true.mp h.2 c (color_mem c))) hc⟩

def G : Nat → Color
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | p+3 =>
    mex (G p :: [(if (p+3)%2=0 then some (G ((p+3)/2)) else none),
                 (if (p+3)%3=0 then some (G ((p+3)/3)) else none)].filterMap id)
termination_by n => n
decreasing_by all_goals omega

theorem G_rec (p : Nat) : G (p+3) = mex (G p :: fs G (p+3)) := by
  rw [G.eq_4]
  rfl

theorem G_adj (p : Nat) :
    G (p+3) ≠ G p ∧
      (G (p+3)).val ≤ divCount (p+3) + (if G p < G (p+3) then 1 else 0) := by
  have h := (mex_local G (p+3) (G p)).1
  rw [← G_rec] at h
  exact ⟨fun he => h.1 (List.mem_cons.mpr (Or.inl he)), h.2⟩

def seedBound (p : Nat) : Nat :=
  if p=0 then 0 else divCount p + (if p≥3 then 1 else 0)

theorem G_bound (p : Nat) : (G p).val ≤ seedBound p := by
  rcases p with _ | _ | _ | p
  · rw [G.eq_1]; decide
  · rw [G.eq_2]; decide
  · rw [G.eq_3]; decide
  · change (G (p+3)).val ≤ seedBound (p+3)
    have h := (G_adj p).2
    simp [seedBound, show p+3 ≠ 0 by omega, show 3 ≤ p+3 by omega]
    split at h <;> omega

def domain (q : Nat) : List Color :=
  match q % 6 with
  | 1 | 5 => [0]
  | 2 | 4 => [1,2]
  | 3 => [0,1,2]
  | _ => colors

theorem mex_single_nonzero {c : Color} (h : c ≠ 0) : mex [c] = 0 := by
  simp [mex, Ne.symm h]

theorem G_domain (q : Nat) : G q ∈ domain q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rcases q with _ | _ | _ | p
    · rw [G.eq_1]; decide
    · rw [G.eq_2]; decide
    · rw [G.eq_3]; decide
    · change G (p+3) ∈ domain (p+3)
      have old := ih p (by omega)
      have hn := G_adj p
      have residues : (p+3)%6=0 ∨ (p+3)%6=1 ∨ (p+3)%6=2 ∨
          (p+3)%6=3 ∨ (p+3)%6=4 ∨ (p+3)%6=5 := by omega
      rcases residues with h | h | h | h | h | h
      · simpa [domain,h] using color_mem (G (p+3))
      · have hp : p%6=4 := by omega
        simp [domain,hp] at old
        have nz : G p ≠ 0 := by rcases old with ho|ho <;> rw [ho] <;> decide
        rw [G_rec, show fs G (p+3) = [] by
          simp [fs, active, show (p+3)%2 ≠ 0 by omega, show p%3 ≠ 0 by omega],
          mex_single_nonzero nz]
        simp [domain,h]
      · have hp : p%6=5 := by omega
        have z : G p = 0 := by simpa [domain,hp] using old
        have nz : G (p+3) ≠ 0 := by simpa [z] using hn.1
        have cnt : divCount (p+3) = 1 := by
          simp [divCount,show (p+3)%2=0 by omega,show p%3 ≠ 0 by omega]
        have hb : (G (p+3)).val ≤ 2 := by
          have hh := hn.2; rw [cnt] at hh; split at hh <;> omega
        have hnz : (G (p+3)).val ≠ 0 := fun he => nz (Fin.ext he)
        have he : (G (p+3)).val = 1 ∨ (G (p+3)).val = 2 := by omega
        simp [domain,h]
        exact he.elim (fun e => Or.inl (Fin.ext e)) (fun e => Or.inr (Fin.ext e))
      · have cnt : divCount (p+3) = 1 := by
          simp [divCount,show (p+3)%2 ≠ 0 by omega,show (p+3)%3=0 by omega]
        have hb : (G (p+3)).val ≤ 2 := by
          have hh := hn.2; rw [cnt] at hh; split at hh <;> omega
        have he : (G (p+3)).val = 0 ∨ (G (p+3)).val = 1 ∨ (G (p+3)).val = 2 := by omega
        simp [domain,h]
        rcases he with e|e|e
        · exact Or.inl (Fin.ext e)
        · exact Or.inr (Or.inl (Fin.ext e))
        · exact Or.inr (Or.inr (Fin.ext e))
      · have hp : p%6=1 := by omega
        have z : G p = 0 := by simpa [domain,hp] using old
        have nz : G (p+3) ≠ 0 := by simpa [z] using hn.1
        have cnt : divCount (p+3) = 1 := by
          simp [divCount,show (p+3)%2=0 by omega,show p%3 ≠ 0 by omega]
        have hb : (G (p+3)).val ≤ 2 := by
          have hh := hn.2; rw [cnt] at hh; split at hh <;> omega
        have hnz : (G (p+3)).val ≠ 0 := fun he => nz (Fin.ext he)
        have he : (G (p+3)).val = 1 ∨ (G (p+3)).val = 2 := by omega
        simp [domain,h]
        exact he.elim (fun e => Or.inl (Fin.ext e)) (fun e => Or.inr (Fin.ext e))
      · have hp : p%6=2 := by omega
        simp [domain,hp] at old
        have nz : G p ≠ 0 := by rcases old with ho|ho <;> rw [ho] <;> decide
        rw [G_rec, show fs G (p+3) = [] by
          simp [fs, active, show (p+3)%2 ≠ 0 by omega, show p%3 ≠ 0 by omega],
          mex_single_nonzero nz]
        simp [domain,h]


def allows (q : Nat) (previous : Option Color) (c : Color) : Bool :=
  match previous with
  | none => true
  | some old => decide (c ≠ old ∧ c.val ≤ divCount q + (if old < c then 1 else 0))

def choices (p d : Nat) (previous : Option Color) : List (Option Color) :=
  if p % d = 0 then ((domain (p/d)).filter (allows (p/d) previous)).map some else [none]

structure State where
  a : Color
  b : Color
  a2 : Option Color
  b2 : Option Color
  a3 : Option Color
  b3 : Option Color
  c3 : Option Color
deriving DecidableEq, Repr

def step (p : Nat) (s : State) : List State :=
  (choices p 2 s.b2).flatMap fun c2 =>
  (choices p 3 s.c3).filterMap fun c3 =>
    let fs := [c2,c3].filterMap id
    let a := mex (s.a :: fs)
    let b := mex (s.b :: fs)
    if a ≠ b then some ⟨a,b,c2,s.a2,c3,s.a3,s.b3⟩ else none

def seeds (r : Nat) : List State :=
  let cs := colors.filter (fun c => decide (c.val ≤ 1 + divCount r))
  cs.flatMap fun a => cs.filterMap fun b =>
    if a ≠ b then some ⟨a,b,none,none,none,none,none⟩ else none

def states (r : Nat) : Nat → List State
  | 0 => seeds r
  | t+1 => (states r t).flatMap (step (r+3*(t+1)))

def trace (n : Nat) (c : Color) : Nat → Color
  | 0 => c
  | t+1 => mex (trace n c t :: fs G (n+3*(t+1)))

def track (n t d : Nat) : Option Color :=
  if t = 0 then none else active (n+3*t) d (G ((n+3*t)/d))

def realState (n t : Nat) (a b : Color) : State :=
  ⟨trace n a t, trace n b t, track n t 2, track n (t-1) 2,
    track n t 3, track n (t-1) 3, track n (t-2) 3⟩

theorem divCount_mod (n : Nat) : divCount (n%36) = divCount n := by
  simp [divCount, show (n%36)%2 = n%2 by omega, show (n%36)%3 = n%3 by omega]

theorem seed_le (n : Nat) : seedBound n ≤ 1 + divCount (n%36) := by
  rw [divCount_mod]
  unfold seedBound
  split
  · omega
  · split <;> omega

inductive Divisor : Nat → Prop
  | two : Divisor 2
  | three : Divisor 3

def lag (d : Nat) : Nat := if d=2 then 2 else 3

theorem shift_res {d : Nat} (hd : Divisor d) (n t : Nat) :
    (n+3*t)%d = (n%36+3*t)%d := by
  cases hd <;> omega

theorem shift_dom {d : Nat} (hd : Divisor d) (n t : Nat) :
    domain ((n+3*t)/d) = domain ((n%36+3*t)/d) := by
  unfold domain
  congr 1
  cases hd <;> omega

theorem shift_cnt {d : Nat} (hd : Divisor d) (n t : Nat) :
    divCount ((n+3*t)/d) = divCount ((n%36+3*t)/d) := by
  cases hd with
  | two =>
    simp [divCount, show ((n+3*t)/2)%2 = ((n%36+3*t)/2)%2 by omega,
      show ((n+3*t)/2)%3 = ((n%36+3*t)/2)%3 by omega]
  | three =>
    simp [divCount, show ((n+3*t)/3)%2 = ((n%36+3*t)/3)%2 by omega,
      show ((n+3*t)/3)%3 = ((n%36+3*t)/3)%3 by omega]

theorem track_ok {d : Nat} (hd : Divisor d) (n t : Nat) :
    track n (t+1) d ∈ choices (n%36+3*(t+1)) d (track n (t+1-lag d) d) := by
  have hm := shift_res hd n (t+1)
  by_cases h : (n+3*(t+1))%d = 0
  · have hr := hm.symm.trans h
    rw [choices, if_pos hr]
    simp only [track, Nat.succ_ne_zero, if_false, active, h, if_true, List.mem_map,
      List.mem_filter, Option.some.injEq, exists_eq_right]
    constructor
    · rw [← shift_dom hd]
      exact G_domain _
    · by_cases ht : t+1-lag d = 0
      · simp [ht, allows]
      · have hprev : (n+3*(t+1-lag d))%d = 0 := by
          cases hd <;> simp [lag] at ht ⊢ <;> omega
        have hq : (n+3*(t+1))/d = (n+3*(t+1-lag d))/d + 3 := by
          cases hd <;> simp [lag] at ht ⊢ <;> omega
        simp only [ht, if_false, hprev, if_true, allows, decide_eq_true_eq]
        have hh := G_adj ((n+3*(t+1-lag d))/d)
        rw [← hq, shift_cnt hd] at hh
        exact hh
  · have hr : (n%36+3*(t+1))%d ≠ 0 := fun he => h (hm.trans he)
    simp [track, active, h, choices, hr]

theorem mem_realState (n : Nat) (a b : Color)
    (ha : a.val ≤ seedBound n) (hb : b.val ≤ seedBound n) (t : Nat)
    (hne : trace n a t ≠ trace n b t) : realState n t a b ∈ states (n%36) t := by
  induction t with
  | zero =>
    have ha' := Nat.le_trans ha (seed_le n)
    have hb' := Nat.le_trans hb (seed_le n)
    simp only [trace] at hne
    simp only [states, seeds, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq, List.mem_filterMap]
    exact ⟨a, ⟨color_mem a, ha'⟩, b, ⟨color_mem b, hb'⟩, by
      simp [hne, realState, track, trace]⟩
  | succ t ih =>
    have hprev : trace n a t ≠ trace n b t := by
      intro he
      apply hne
      simp [trace, he]
    simp only [states, List.mem_flatMap]
    refine ⟨realState n t a b, ih hprev, ?_⟩
    simp only [step, List.mem_flatMap, List.mem_filterMap]
    have h2 := track_ok Divisor.two n t
    have h3 := track_ok Divisor.three n t
    simp only [lag, if_true, show t+1-2 = t-1 by omega] at h2
    simp only [lag, show (3:Nat) ≠ 2 by decide, if_false,
      show t+1-3 = t-2 by omega] at h3
    refine ⟨track n (t+1) 2, h2, track n (t+1) 3, h3, ?_⟩
    have ha' : mex (trace n a t :: fs G (n+3*(t+1))) ≠
        mex (trace n b t :: fs G (n+3*(t+1))) := hne
    simp [realState, track, fs, ha', trace, show t+1-1 = t by omega,
      show t+1-2 = t-1 by omega]
    exact ha'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_close : (List.range 36).all (fun r => (states r 8).isEmpty) = true := by
  decide +kernel

theorem close_class (n : Nat) (a b : Color)
    (ha : a.val ≤ seedBound n) (hb : b.val ≤ seedBound n) :
    trace n a 8 = trace n b 8 := by
  have h := List.all_eq_true.mp all_close (n%36)
    (List.mem_range.mpr (by omega))
  by_cases hne : trace n a 8 = trace n b 8
  · exact hne
  exfalso
  have hmem := mem_realState n a b ha hb 8 hne
  have he := List.isEmpty_iff.mp h
  -- The certified search has no remaining unequal pair.
  rw [he] at hmem
  exact List.not_mem_nil hmem


def Seed := Fin 3 → Color
def Admissible (n : Nat) (a : Seed) : Prop :=
  ∀ j : Fin 3, (a j).val ≤ seedBound (n+j.val)

def guess (n : Nat) (a : Seed) (k : Nat) : Color :=
  trace (n+k%3) (a ⟨k%3, by omega⟩) (k/3)

theorem guess_seed (n : Nat) (a : Seed) (j : Fin 3) : guess n a j.val = a j := by
  have hj := j.isLt
  simp [guess, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, trace]

theorem guess_step (n : Nat) (a : Seed) (k : Nat) :
    guess n a (k+3) = mex (guess n a k :: fs G (n+k+3)) := by
  unfold guess
  simp only [show (k+3)%3 = k%3 by omega, show (k+3)/3 = k/3+1 by omega, trace]
  rw [show n+k%3+3*(k/3+1) = n+k+3 by omega]

def Uniform (c : Nat) : Prop :=
  ∀ n (a b : Seed), Admissible n a → Admissible n b →
    ∀ j : Nat, j < 3 → guess n a (c+j) = guess n b (c+j)

theorem convergence : Uniform 24 := by
  intro n a b ha hb j hj
  unfold guess
  simp only [show (24+j)%3 = j by omega, show (24+j)/3 = 8 by omega]
  exact close_class _ _ _ (ha ⟨j,hj⟩) (hb ⟨j,hj⟩)

theorem stay_equal (n : Nat) (a b : Seed) (k t : Nat)
    (h : guess n a k = guess n b k) :
    guess n a (k+3*t) = guess n b (k+3*t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [show k+3*(t+1) = (k+3*t)+3 by omega, guess_step, guess_step, ih]

theorem uniform_persists {c} (h : Uniform c) (n : Nat) (a b : Seed)
    (ha : Admissible n a) (hb : Admissible n b) (k : Nat) (hk : c ≤ k) :
    guess n a k = guess n b k := by
  have hh := stay_equal n a b (c+(k-c)%3) ((k-c)/3) (h n a b ha hb _ (by omega))
  rwa [show c+(k-c)%3+3*((k-c)/3) = k by omega] at hh

def trueSeed (n : Nat) : Seed := fun j => G (n+j.val)

theorem trueSeed_correct (n k : Nat) : guess n (trueSeed n) k = G (n+k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k<3
    · exact guess_seed n (trueSeed n) ⟨k,hk⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k=t+3 := ⟨k-3,by omega⟩
      rw [guess_step, ih t (by omega), ← G_rec, Nat.add_assoc]

theorem correct_from24 (n : Nat) (a : Seed) (ha : Admissible n a) (k : Nat)
    (hk : 24 ≤ k) : guess n a k = G (n+k) := by
  rw [← trueSeed_correct n k]
  exact uniform_persists convergence n a (trueSeed n) ha (fun j => G_bound _) k hk

#print axioms convergence
#print axioms correct_from24
end IMark323
