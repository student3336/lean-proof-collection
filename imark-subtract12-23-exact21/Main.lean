import Std
namespace TwoSubtractions

abbrev V := Fin 5
abbrev State := V × V

def mex (xs : List V) : V :=
  if 0 ∉ xs then 0 else if 1 ∉ xs then 1 else if 2 ∉ xs then 2 else if 3 ∉ xs then 3 else 4

def divisions (g : Nat → V) (m : Nat) : List V :=
  (if m%2=0 then [g (m/2)] else []) ++ (if m%3=0 then [g (m/3)] else [])

def update (s : State) (d : List V) : State := (s.2, mex (s.1 :: s.2 :: d))

def G : Nat → V
  | 0 => 0
  | 1 => 1
  | n+2 => mex (G n :: G (n+1) ::
      ((if (n+2)%2=0 then [G ((n+2)/2)] else []) ++
       (if (n+2)%3=0 then [G ((n+2)/3)] else [])))
termination_by n => n
decreasing_by all_goals omega

theorem recurrence (m : Nat) (hm : 2≤m) :
    G m = mex (G (m-2) :: G (m-1) :: divisions G m) := by
  obtain ⟨n,rfl⟩ : ∃ n, m=n+2 := ⟨m-2,by omega⟩
  rw [G]; rfl

def tr (n : Nat) (s : State) : Nat → State
  | 0 => s
  | i+1 => update (tr n s i) (divisions G (n+i+2))

theorem persists {n i : Nat} {s u : State} (e : tr n s i=tr n u i)
    (t : Nat) (h : i≤t) : tr n s t=tr n u t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  induction j with
  | zero => exact e
  | succ j ih => exact congrArg (fun st => update st (divisions G (n+(i+j)+2))) (ih (by omega))

def band (r : Nat) : List V :=
  if r%3=0 then [2,3,4] else if r%3=1 then [0] else [1]

def opt (d m : Nat) : List (List V) :=
  if m%d=0 then (band (m/d)).map (fun v => [v]) else [[]]

def options (m : Nat) : List (List V) :=
  (opt 2 m).flatMap fun a => (opt 3 m).map fun b => a++b

private theorem optionSound (m : Nat)
    (h2 : m%2=0 → G (m/2) ∈ band (m/2))
    (h3 : m%3=0 → G (m/3) ∈ band (m/3)) :
    divisions G m ∈ options (m%18) := by
  have single (d : Nat) (hd : d=2 ∨ d=3) (hg : m%d=0 → G (m/d) ∈ band (m/d)) :
      (if m%d=0 then [G (m/d)] else []) ∈ opt d (m%18) := by
    have mo : (m%18)%d=m%d := by rcases hd with rfl|rfl <;> omega
    have qo : (m%18/d)%3=(m/d)%3 := by rcases hd with rfl|rfl <;> omega
    have ba : band (m%18/d)=band (m/d) := by simp only [band,qo]
    unfold opt
    rw [mo,ba]
    by_cases he : m%d=0
    · simp [he,hg he]
    · simp [he]
  apply List.mem_flatMap.mpr
  exact ⟨_,single 2 (Or.inl rfl) h2, List.mem_map.mpr ⟨_,single 3 (Or.inr rfl) h3,rfl⟩⟩

private theorem localShape : ∀ r : Fin 18,
    ∀ a ∈ band (r.val+16), ∀ b ∈ band (r.val+17),
    ∀ d ∈ options r.val, mex (a::b::d) ∈ band r.val := by decide

def table : List V := [0, 1, 2, 0, 1, 2, 3, 0, 2, 1, 0, 2, 4, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 3, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 3, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1]
private theorem tableCorrect (n : Nat) (h : n<72) : G n = table[n]! := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n=0
    · subst n; rw [G]; decide
    by_cases h1 : n=1
    · subst n; rw [G]; decide
    rw [recurrence n (by omega)]
    unfold divisions
    rw [ih (n-2) (by omega) (by omega), ih (n-1) (by omega) (by omega), ih (n/2) (by omega) (by omega), ih (n/3) (by omega) (by omega)]
    have cert : ∀ i : Fin 72, 2≤i.val → mex (table[i.val-2]! :: table[i.val-1]! :: ((if i.val%2=0 then [table[i.val/2]!] else []) ++ (if i.val%3=0 then [table[i.val/3]!] else []))) = table[i.val]! := by decide
    exact cert ⟨n,h⟩ (show 2≤n by omega)

theorem shape (m : Nat) (hm : 13≤m) : G m ∈ band m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m<39
    · have base : ∀ i : Fin 39, 13≤i.val → table[i.val]! ∈ band i.val := by decide
      rw [tableCorrect m (by omega)]
      exact base ⟨m,small⟩ hm
    have da := optionSound m (fun _ => ih (m/2) (by omega) (by omega))
      (fun _ => ih (m/3) (by omega) (by omega))
    have sh (i j : Nat) (e : i%3=j%3) : band i=band j := by simp only [band,e]
    have a := ih (m-2) (by omega) (by omega)
    have b := ih (m-1) (by omega) (by omega)
    rw [sh (m-2) (m%18+16) (by omega)] at a
    rw [sh (m-1) (m%18+17) (by omega)] at b
    rw [recurrence m (by omega),sh m (m%18) (by omega)]
    exact localShape ⟨m%18,by omega⟩ _ a _ b _ da

def vals : List V := [0,1,2,3,4]
def allStates : List State := vals.flatMap fun a => vals.map fun b => (a,b)

private theorem allMem (s : State) : s ∈ allStates := (show ∀ a b : V, (a,b) ∈ allStates by decide) s.1 s.2

def spread (states : List State) (ds : List (List V)) : List State :=
  allStates.filter fun p => p ∈ (states.flatMap fun s => ds.map fun d => update s d)

private theorem spreadMem {s : State} {d : List V} {states : List State} {ds : List (List V)}
    (hs : s ∈ states) (hd : d ∈ ds) : update s d ∈ spread states ds := by
  exact List.mem_filter.mpr ⟨allMem _, decide_eq_true (List.mem_flatMap.mpr
    ⟨s,hs,List.mem_map.mpr ⟨d,hd,rfl⟩⟩)⟩

def cert (ds : Nat → List (List V)) (states : List State) (i : Nat) : Nat → Bool
  | 0 => states.length ≤ 1
  | fuel+1 => if states.length ≤ 1 then true else cert ds (spread states (ds i)) (i+1) fuel

private theorem singleton {l : List State} {a b : State} (h : l.length≤1)
    (ha : a ∈ l) (hb : b ∈ l) : a=b := by
  cases l with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil => simpa using (show a=x from by simpa using ha).trans (show b=x from by simpa using hb).symm
    | cons y ys => simp at h

private theorem sound {ds : Nat → List (List V)} {n : Nat} {s u : State}
    (fuel i : Nat) (pool : List State) (a : tr n s i ∈ pool) (b : tr n u i ∈ pool)
    (hd : ∀ j, i≤j → j<i+fuel → divisions G (n+j+2) ∈ ds j)
    (hc : cert ds pool i fuel = true) : tr n s (i+fuel)=tr n u (i+fuel) := by
  induction fuel generalizing i pool with
  | zero => exact singleton (of_decide_eq_true hc) a b
  | succ f ih =>
    by_cases e : pool.length≤1
    · exact persists (singleton e a b) _ (by omega)
    · simp only [cert,if_neg e] at hc
      have now := hd i (by omega) (by omega)
      rw [show i+(f+1)=i+1+f by omega]
      exact ih (i+1) _ (spreadMem a now) (spreadMem b now)
        (fun j h1 h2 => hd j (by omega) (by omega)) hc

def followers (m : Nat) : List Nat :=
  ((if 1≤m then [m-1] else []) ++ (if 2≤m then [m-2] else []) ++
   (if 0<m ∧ m%2=0 then [m/2] else []) ++ (if 0<m ∧ m%3=0 then [m/3] else [])).eraseDups
def Legal (n : Nat) (s : State) := s.1.val≤(followers n).length ∧ s.2.val≤(followers (n+1)).length
instance (n : Nat) (s : State) : Decidable (Legal n s) := by unfold Legal; infer_instance
def Uniform (c : Nat) := ∀ n s u, Legal n s → Legal n u → ∀ t, c≤t → tr n s t = tr n u t

def initial (n : Nat) : List State := if n=0 then [(0,0),(0,1)] else allStates

private theorem initialMem (n : Nat) (s : State) (h : Legal n s) : s ∈ initial n := by
  by_cases e : n=0
  · subst n
    exact (show ∀ a b : V, Legal 0 (a,b) → (a,b) ∈ initial 0 by decide) s.1 s.2 h
  · simpa [initial,e] using allMem s

def exactOpts (m : Nat) := [divisions (fun i => table[i]!) m]
def smallOpts (r i : Nat) := exactOpts (r+i+2)
def largeOpts (r i : Nat) := options ((r+i+2)%18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem finiteSmall : ∀ r : Fin 39, cert (smallOpts r.val) (initial r.val) 0 21 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem finiteLarge : ∀ r : Fin 18, cert (largeOpts r.val) allStates 0 15 = true := by decide

private theorem exactMem (m : Nat) (h : m<72) : divisions G m ∈ exactOpts m := by
  simp only [exactOpts,List.mem_singleton,divisions, tableCorrect (m/2) (by omega),
    tableCorrect (m/3) (by omega)]

theorem large15 (n : Nat) (h : 39≤n) (s u : State) : tr n s 15 = tr n u 15 := by
  have dom (j : Nat) : divisions G (n+j+2) ∈ largeOpts (n%18) j := by
    unfold largeOpts
    rw [show (n%18+j+2)%18=(n+j+2)%18 by omega]
    exact optionSound _ (fun _ => shape _ (by omega)) (fun _ => shape _ (by omega))
  exact sound 15 0 allStates (allMem s) (allMem u)
    (fun j _ _ => dom j) (finiteLarge ⟨n%18,by omega⟩)

theorem upper21 (n : Nat) (s u : State) (hs : Legal n s) (hu : Legal n u) : tr n s 21=tr n u 21 := by
  by_cases h : n<39
  · exact sound 21 0 (initial n) (initialMem n s hs) (initialMem n u hu)
      (fun j _ hj => exactMem (n+j+2) (by omega)) (finiteSmall ⟨n,h⟩)
  · exact persists (large15 n (by omega) s u) _ (by omega)


private def tabTr (n : Nat) (s : State) : Nat → State
  | 0 => s
  | i+1 => update (tabTr n s i) (divisions (fun j => table[j]!) (n+i+2))

private theorem tabCorrect (n : Nat) (s : State) (i : Nat) (h : n+i+1<72) :
    tr n s i = tabTr n s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tr,tabTr,ih (by omega)]
    have d := exactMem (n+i+2) (by omega)
    simp only [exactOpts,List.mem_singleton] at d
    rw [d]

set_option maxRecDepth 10000 in
theorem witness : (tr 1 (0,0) 20).1 = 3 ∧ (tr 1 (1,2) 20).1 = 2 := by
  rw [tabCorrect 1 (0,0) 20 (by decide),tabCorrect 1 (1,2) 20 (by decide)]
  decide

theorem sharp21 : Uniform 21 ∧ ∀ c, c<21 → ¬ Uniform c := by
  constructor
  · intro n s u hs hu t ht
    exact persists (upper21 n s u hs hu) t ht
  · intro c hc h
    have e := congrArg Prod.fst (h 1 (0,0) (1,2) (by decide) (by decide) 20 (by omega))
    rw [witness.1,witness.2] at e
    contradiction

#print axioms shape
#print axioms large15
#print axioms upper21
#print axioms witness
#print axioms sharp21
end TwoSubtractions
