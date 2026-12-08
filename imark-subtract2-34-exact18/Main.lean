import Std
namespace StrideTwo34

def mex (l : List Nat) := if 0 ∉ l then 0 else if 1 ∉ l then 1 else if 2 ∉ l then 2 else 3

def divs (g : Nat → Nat) (m : Nat) : List Nat := (if m%4=0 then [g (m/4)] else []) ++ (if m%3=0 then [g (m/3)] else [])
def step (g : Nat → Nat) (m p : Nat) := mex (p::divs g m)
def G : Nat → Nat
  | 0 => 0
  | 1 => 0
  | m+2 => mex (G m :: ((if (m+2)%4=0 then [G ((m+2)/4)] else []) ++ (if (m+2)%3=0 then [G ((m+2)/3)] else [])))
termination_by n => n
decreasing_by all_goals omega

theorem recG (m : Nat) : G (m+2)=step G (m+2) (G m) := by rw [G]; rfl
def F (m : Nat) := 0 ∈ divs G m
private theorem mz (l : List Nat) : mex l=0 ↔ 0 ∉ l := by
  unfold mex
  split <;> rename_i h
  · simp [h]
  · simp only [h, iff_false]; split <;> first | decide | split <;> decide
private theorem sz (m p : Nat) : step G m p=0 ↔ p≠0 ∧ ¬ F m := by
  unfold step
  rw [mz]
  simp [F,eq_comm]
private theorem ff (m : Nat) : F m ↔ (m%4=0 ∧ G (m/4)=0) ∨ (m%3=0 ∧ G (m/3)=0) := by
  unfold F divs
  by_cases a : m%4=0 <;> by_cases b : m%3=0 <;> simp [a,b,eq_comm]
private theorem zr (m : Nat) (hm : 2≤m) : G m=0 ↔ G (m-2)≠0 ∧ ¬F m := by
  obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
  rw [recG,sz]; simp

theorem odd_zero (m : Nat) (odd : m%2=1) : G m=0 ↔ m%4=1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m<2
    · have e : m=1 := by omega
      subst m; rw [G]; decide
    have prev := ih (m-2) (by omega) (by omega)
    rw [zr m (by omega),ff]
    constructor
    · intro v
      by_cases e : m%4=1
      · exact e
      · exact False.elim (v.1 (prev.mpr (by omega)))
    · intro r
      refine ⟨fun h => ?_, ?_⟩
      · have e := prev.mp h; omega
      · rintro (⟨e,_⟩ | ⟨e,h⟩)
        · omega
        · have q := (ih (m/3) (by omega) (by omega)).mp h
          omega

private def onM (m : Nat) := m%12=3 ∨ m%16=4
private def offM (m : Nat) := m%12=5 ∨ (m%4=2 ∧ m%3≠0)
private theorem onF (m : Nat) (h : onM m) : F m := by
  apply (ff m).mpr
  rcases h with h|h
  · right; exact ⟨by omega,(odd_zero _ (by omega)).mpr (by omega)⟩
  · left; exact ⟨by omega,(odd_zero _ (by omega)).mpr (by omega)⟩
private theorem offF (m : Nat) (h : offM m) : ¬F m := by
  intro f
  rcases h with h|h
  · rcases (ff _).mp f with ⟨e,_⟩|⟨e,_⟩ <;> omega
  · rcases h with ⟨h4,h3⟩
    rcases (ff _).mp f with ⟨e,_⟩|⟨e,_⟩ <;> omega

def tr (m x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => step G (m+2*(t+1)) (tr m x t)
theorem true_seed (m t : Nat) : tr m (G m) t = G (m+2*t) := by
  induction t with
  | zero => simp [tr]
  | succ t ih =>
    rw [tr,ih]; have e : m+2*(t+1)=(m+2*t)+2 := by omega
    rw [e,recG]
private theorem persists {m x y a : Nat} (h : tr m x a=tr m y a) (b : Nat) (hab : a≤b) : tr m x b=tr m y b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction j with
  | zero => exact h
  | succ j ih => change step G _ (tr m x (a+j)) = step G _ (tr m y (a+j)); rw [ih]
private theorem nd {m x y : Nat} (d : tr m x 11 ≠ tr m y 11) (i : Nat) (lo : 1≤i) (hi : i<11) : F (m+2*i) → F (m+2*(i+1)) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  intro a
  by_cases b : F (m+2*(j+1+1))
  · exact b
  · exfalso; apply d; apply persists (a:=j+1+1) _ 11 (by omega)
    have z (v : Nat) : tr m v (j+1+1)=0 := by
      rw [tr,sz]; exact ⟨fun e => ((sz _ _).mp e).2 a,b⟩
    rw [z,z]
private theorem markers (m : Nat) : ∃ i j, 1≤i ∧ i<j ∧ j≤11 ∧ onM (m+2*i) ∧ offM (m+2*j) := by
  let r := m%48
  have hr : r<48 := Nat.mod_lt _ (by decide)
  have mods (a : Nat) : (m+a)%3=(r+a)%3 ∧ (m+a)%4=(r+a)%4 ∧ (m+a)%12=(r+a)%12 ∧ (m+a)%16=(r+a)%16 := by dsimp [r]; omega
  simp only [onM,offM,fun a => (mods a).1,fun a => (mods a).2.1,fun a => (mods a).2.2.1,fun a => (mods a).2.2.2]
  by_cases h : r=0
  · rw [h]; exact ⟨2,5,by decide⟩
  by_cases h : r=1
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=2
  · rw [h]; exact ⟨1,4,by decide⟩
  by_cases h : r=3
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=4
  · rw [h]; exact ⟨8,9,by decide⟩
  by_cases h : r=5
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=6
  · rw [h]; exact ⟨7,8,by decide⟩
  by_cases h : r=7
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=8
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=9
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=10
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=11
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=12
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=13
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=14
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=15
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=16
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=17
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=18
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=19
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=20
  · rw [h]; exact ⟨8,9,by decide⟩
  by_cases h : r=21
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=22
  · rw [h]; exact ⟨7,8,by decide⟩
  by_cases h : r=23
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=24
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=25
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=26
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=27
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=28
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=29
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=30
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=31
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=32
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=33
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=34
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=35
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=36
  · rw [h]; exact ⟨8,11,by decide⟩
  by_cases h : r=37
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=38
  · rw [h]; exact ⟨7,10,by decide⟩
  by_cases h : r=39
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=40
  · rw [h]; exact ⟨6,9,by decide⟩
  by_cases h : r=41
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=42
  · rw [h]; exact ⟨5,8,by decide⟩
  by_cases h : r=43
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=44
  · rw [h]; exact ⟨4,7,by decide⟩
  by_cases h : r=45
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=46
  · rw [h]; exact ⟨3,6,by decide⟩
  by_cases h : r=47
  · rw [h]; exact ⟨2,3,by decide⟩
  omega

theorem eleven (m x y : Nat) : tr m x 11=tr m y 11 := by
  apply Classical.byContradiction; intro d
  obtain ⟨i,j,lo,lt,hi,onM',offM'⟩ := markers m
  have chain (k : Nat) (lower : i≤k) (upper : k≤11) : F (m+2*k) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lower
    clear lower
    induction b with
    | zero => exact onF _ onM'
    | succ b ih => exact nd d (i+b) (by omega) (by omega) (ih (by omega))
  exact offF _ offM' (chain j (by omega) hi)
def guess (n x y t : Nat) := if t%2=0 then tr n x (t/2) else tr (n+1) y (t/2)
theorem recover (n x y t : Nat) (ht : 22≤t) : guess n x y t = G (n+t) := by
  unfold guess; split <;> rename_i he
  · have e := persists (eleven n x (G n)) (t/2) (by omega)
    rw [e,true_seed]; congr 1; omega
  · have e := persists (eleven (n+1) y (G (n+1))) (t/2) (by omega)
    rw [e,true_seed]; congr 1; omega

theorem witness : guess 3 0 0 17 = 2 ∧ guess 3 0 1 17 = 1 := by
  simp [guess,tr,step,divs,G,mex]
def followers (n : Nat) : List Nat :=
  ((if 2≤n then [n-2] else []) ++ (if 0<n ∧ n%4=0 then [n/4] else []) ++ (if 0<n ∧ n%3=0 then [n/3] else [])).eraseDups

def Uniform (c : Nat) := ∀ n x y u v, x≤(followers n).length → y≤(followers (n+1)).length → u≤(followers n).length → v≤(followers (n+1)).length → ∀ t, c≤t → guess n x y t=guess n u v t

theorem bounds : Uniform 22 ∧ ∀ c, c<18 → ¬ Uniform c := by
  constructor
  · intro n x y u v _ _ _ _ t ht
    rw [recover n x y t ht,recover n u v t ht]
  · intro c hc h
    have bad := h 3 0 0 0 1 (by decide) (by decide) (by decide) (by decide) 17 (by omega)
    rw [witness.1,witness.2] at bad
    contradiction

def TrackOK (m : Nat) := m%48 ≠ 36 ∧ m%48 ≠ 38
def Regular (n : Nat) := TrackOK n ∧ TrackOK (n+1)
theorem regularClasses (n : Nat) : Regular n ↔ n%48 < 35 ∨ 38 < n%48 := by
  unfold Regular TrackOK
  omega
private theorem nd9 {m x y : Nat} (d : tr m x 9 ≠ tr m y 9) (i : Nat) (lo : 1≤i) (hi : i<9) : F (m+2*i) → F (m+2*(i+1)) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  intro a
  by_cases b : F (m+2*(j+1+1))
  · exact b
  · exfalso; apply d; apply persists (a:=j+1+1) _ 9 (by omega)
    have z (v : Nat) : tr m v (j+1+1)=0 := by
      rw [tr,sz]; exact ⟨fun e => ((sz _ _).mp e).2 a,b⟩
    rw [z,z]
private theorem markers9 (m : Nat) (good : TrackOK m) : ∃ i j, 1≤i ∧ i<j ∧ j≤9 ∧ onM (m+2*i) ∧ offM (m+2*j) := by
  let r := m%48
  have hr : r<48 := Nat.mod_lt _ (by decide)
  have mods (a : Nat) : (m+a)%3=(r+a)%3 ∧ (m+a)%4=(r+a)%4 ∧ (m+a)%12=(r+a)%12 ∧ (m+a)%16=(r+a)%16 := by dsimp [r]; omega
  simp only [onM,offM,fun a => (mods a).1,fun a => (mods a).2.1,fun a => (mods a).2.2.1,fun a => (mods a).2.2.2]
  by_cases h : r=0
  · rw [h]; exact ⟨2,5,by decide⟩
  by_cases h : r=1
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=2
  · rw [h]; exact ⟨1,4,by decide⟩
  by_cases h : r=3
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=4
  · rw [h]; exact ⟨8,9,by decide⟩
  by_cases h : r=5
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=6
  · rw [h]; exact ⟨7,8,by decide⟩
  by_cases h : r=7
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=8
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=9
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=10
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=11
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=12
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=13
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=14
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=15
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=16
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=17
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=18
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=19
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=20
  · rw [h]; exact ⟨8,9,by decide⟩
  by_cases h : r=21
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=22
  · rw [h]; exact ⟨7,8,by decide⟩
  by_cases h : r=23
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=24
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=25
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=26
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=27
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=28
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=29
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=30
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=31
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=32
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=33
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=34
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=35
  · rw [h]; exact ⟨2,3,by decide⟩
  by_cases h : r=36
  · exact False.elim (good.1 h)
  by_cases h : r=37
  · rw [h]; exact ⟨1,2,by decide⟩
  by_cases h : r=38
  · exact False.elim (good.2 h)
  by_cases h : r=39
  · rw [h]; exact ⟨6,7,by decide⟩
  by_cases h : r=40
  · rw [h]; exact ⟨6,9,by decide⟩
  by_cases h : r=41
  · rw [h]; exact ⟨5,6,by decide⟩
  by_cases h : r=42
  · rw [h]; exact ⟨5,8,by decide⟩
  by_cases h : r=43
  · rw [h]; exact ⟨4,5,by decide⟩
  by_cases h : r=44
  · rw [h]; exact ⟨4,7,by decide⟩
  by_cases h : r=45
  · rw [h]; exact ⟨3,4,by decide⟩
  by_cases h : r=46
  · rw [h]; exact ⟨3,6,by decide⟩
  by_cases h : r=47
  · rw [h]; exact ⟨2,3,by decide⟩
  omega

theorem nine (m x y : Nat) (good : TrackOK m) : tr m x 9=tr m y 9 := by
  apply Classical.byContradiction; intro d
  obtain ⟨i,j,lo,lt,hi,onM',offM'⟩ := markers9 m good
  have chain (k : Nat) (lower : i≤k) (upper : k≤9) : F (m+2*k) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lower
    clear lower
    induction b with
    | zero => exact onF _ onM'
    | succ b ih => exact nd9 d (i+b) (by omega) (by omega) (ih (by omega))
  exact offF _ offM' (chain j (by omega) hi)
theorem regularRecover (n x y t : Nat) (h : Regular n) (ht : 18≤t) : guess n x y t = G (n+t) := by
  unfold guess; split <;> rename_i he
  · have e := persists (nine n x (G n) h.1) (t/2) (by omega)
    rw [e,true_seed]; congr 1; omega
  · have e := persists (nine (n+1) y (G (n+1)) h.2) (t/2) (by omega)
    rw [e,true_seed]; congr 1; omega


def On (D : Nat → Prop) (c : Nat) := ∀ n x y u v, D n → x≤(followers n).length → y≤(followers (n+1)).length → u≤(followers n).length → v≤(followers (n+1)).length → ∀ t, c≤t → guess n x y t=guess n u v t

theorem sharpRegular : On Regular 18 ∧ ∀ c, c<18 → ¬ On Regular c := by
  constructor
  · intro n x y u v hn _ _ _ _ t ht
    rw [regularRecover n x y t hn ht,regularRecover n u v t hn ht]
  · intro c hc h
    have bad := h 3 0 0 0 1 ((regularClasses 3).2 (by decide)) (by decide) (by decide) (by decide) (by decide) 17 (by omega)
    rw [witness.1,witness.2] at bad
    contradiction

theorem remaining : Uniform 18 ↔ On (fun n => 35 ≤ n%48 ∧ n%48 ≤ 38) 18 := by
  constructor
  · intro h n x y u v _
    exact h n x y u v
  · intro h n x y u v
    by_cases hr : Regular n
    · exact sharpRegular.1 n x y u v hr
    · have bad := mt (regularClasses n).2 hr
      exact h n x y u v (by omega)

private theorem f_48_4 (k : Nat) : F (48*k+4) ↔ (G (12*k+1) = 0 ∨ False) := by
  have h4 : (48*k+4)%4 = 0 := by omega
  have q4 : (48*k+4)/4 = (12*k+1) := by omega
  have h3 : (48*k+4)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_48_10 (k : Nat) : F (48*k+10) ↔ (False) := by
  have h4 : (48*k+10)%4 ≠ 0 := by omega
  have h3 : (48*k+10)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_48_20 (k : Nat) : F (48*k+20) ↔ (G (12*k+5) = 0 ∨ False) := by
  have h4 : (48*k+20)%4 = 0 := by omega
  have q4 : (48*k+20)/4 = (12*k+5) := by omega
  have h3 : (48*k+20)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_48_22 (k : Nat) : F (48*k+22) ↔ (False) := by
  have h4 : (48*k+22)%4 ≠ 0 := by omega
  have h3 : (48*k+22)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_48_26 (k : Nat) : F (48*k+26) ↔ (False) := by
  have h4 : (48*k+26)%4 ≠ 0 := by omega
  have h3 : (48*k+26)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_48_34 (k : Nat) : F (48*k+34) ↔ (False) := by
  have h4 : (48*k+34)%4 ≠ 0 := by omega
  have h3 : (48*k+34)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_48_46 (k : Nat) : F (48*k+46) ↔ (False) := by
  have h4 : (48*k+46)%4 ≠ 0 := by omega
  have h3 : (48*k+46)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_20 (k : Nat) : F (144*k+20) ↔ (G (36*k+5) = 0 ∨ False) := by
  have h4 : (144*k+20)%4 = 0 := by omega
  have q4 : (144*k+20)/4 = (36*k+5) := by omega
  have h3 : (144*k+20)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_144_22 (k : Nat) : F (144*k+22) ↔ (False) := by
  have h4 : (144*k+22)%4 ≠ 0 := by omega
  have h3 : (144*k+22)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_24 (k : Nat) : F (144*k+24) ↔ (G (48*k+8) = 0 ∨ G (36*k+6) = 0 ∨ False) := by
  have h4 : (144*k+24)%4 = 0 := by omega
  have q4 : (144*k+24)/4 = (36*k+6) := by omega
  have h3 : (144*k+24)%3 = 0 := by omega
  have q3 : (144*k+24)/3 = (48*k+8) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_144_26 (k : Nat) : F (144*k+26) ↔ (False) := by
  have h4 : (144*k+26)%4 ≠ 0 := by omega
  have h3 : (144*k+26)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_30 (k : Nat) : F (144*k+30) ↔ (G (48*k+10) = 0 ∨ False) := by
  have h4 : (144*k+30)%4 ≠ 0 := by omega
  have h3 : (144*k+30)%3 = 0 := by omega
  have q3 : (144*k+30)/3 = (48*k+10) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_144_34 (k : Nat) : F (144*k+34) ↔ (False) := by
  have h4 : (144*k+34)%4 ≠ 0 := by omega
  have h3 : (144*k+34)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_36 (k : Nat) : F (144*k+36) ↔ (G (48*k+12) = 0 ∨ G (36*k+9) = 0 ∨ False) := by
  have h4 : (144*k+36)%4 = 0 := by omega
  have q4 : (144*k+36)/4 = (36*k+9) := by omega
  have h3 : (144*k+36)%3 = 0 := by omega
  have q3 : (144*k+36)/3 = (48*k+12) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_144_38 (k : Nat) : F (144*k+38) ↔ (False) := by
  have h4 : (144*k+38)%4 ≠ 0 := by omega
  have h3 : (144*k+38)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_42 (k : Nat) : F (144*k+42) ↔ (G (48*k+14) = 0 ∨ False) := by
  have h4 : (144*k+42)%4 ≠ 0 := by omega
  have h3 : (144*k+42)%3 = 0 := by omega
  have q3 : (144*k+42)/3 = (48*k+14) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_144_46 (k : Nat) : F (144*k+46) ↔ (False) := by
  have h4 : (144*k+46)%4 ≠ 0 := by omega
  have h3 : (144*k+46)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_60 (k : Nat) : F (144*k+60) ↔ (G (48*k+20) = 0 ∨ G (36*k+15) = 0 ∨ False) := by
  have h4 : (144*k+60)%4 = 0 := by omega
  have q4 : (144*k+60)/4 = (36*k+15) := by omega
  have h3 : (144*k+60)%3 = 0 := by omega
  have q3 : (144*k+60)/3 = (48*k+20) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_144_62 (k : Nat) : F (144*k+62) ↔ (False) := by
  have h4 : (144*k+62)%4 ≠ 0 := by omega
  have h3 : (144*k+62)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_66 (k : Nat) : F (144*k+66) ↔ (G (48*k+22) = 0 ∨ False) := by
  have h4 : (144*k+66)%4 ≠ 0 := by omega
  have h3 : (144*k+66)%3 = 0 := by omega
  have q3 : (144*k+66)/3 = (48*k+22) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_144_70 (k : Nat) : F (144*k+70) ↔ (False) := by
  have h4 : (144*k+70)%4 ≠ 0 := by omega
  have h3 : (144*k+70)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_84 (k : Nat) : F (144*k+84) ↔ (G (48*k+28) = 0 ∨ G (36*k+21) = 0 ∨ False) := by
  have h4 : (144*k+84)%4 = 0 := by omega
  have q4 : (144*k+84)/4 = (36*k+21) := by omega
  have h3 : (144*k+84)%3 = 0 := by omega
  have q3 : (144*k+84)/3 = (48*k+28) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_144_86 (k : Nat) : F (144*k+86) ↔ (False) := by
  have h4 : (144*k+86)%4 ≠ 0 := by omega
  have h3 : (144*k+86)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_90 (k : Nat) : F (144*k+90) ↔ (G (48*k+30) = 0 ∨ False) := by
  have h4 : (144*k+90)%4 ≠ 0 := by omega
  have h3 : (144*k+90)%3 = 0 := by omega
  have q3 : (144*k+90)/3 = (48*k+30) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_144_94 (k : Nat) : F (144*k+94) ↔ (False) := by
  have h4 : (144*k+94)%4 ≠ 0 := by omega
  have h3 : (144*k+94)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_96 (k : Nat) : F (144*k+96) ↔ (G (48*k+32) = 0 ∨ G (36*k+24) = 0 ∨ False) := by
  have h4 : (144*k+96)%4 = 0 := by omega
  have q4 : (144*k+96)/4 = (36*k+24) := by omega
  have h3 : (144*k+96)%3 = 0 := by omega
  have q3 : (144*k+96)/3 = (48*k+32) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_144_98 (k : Nat) : F (144*k+98) ↔ (False) := by
  have h4 : (144*k+98)%4 ≠ 0 := by omega
  have h3 : (144*k+98)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_102 (k : Nat) : F (144*k+102) ↔ (G (48*k+34) = 0 ∨ False) := by
  have h4 : (144*k+102)%4 ≠ 0 := by omega
  have h3 : (144*k+102)%3 = 0 := by omega
  have q3 : (144*k+102)/3 = (48*k+34) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_144_106 (k : Nat) : F (144*k+106) ↔ (False) := by
  have h4 : (144*k+106)%4 ≠ 0 := by omega
  have h3 : (144*k+106)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_116 (k : Nat) : F (144*k+116) ↔ (G (36*k+29) = 0 ∨ False) := by
  have h4 : (144*k+116)%4 = 0 := by omega
  have q4 : (144*k+116)/4 = (36*k+29) := by omega
  have h3 : (144*k+116)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_144_118 (k : Nat) : F (144*k+118) ↔ (False) := by
  have h4 : (144*k+118)%4 ≠ 0 := by omega
  have h3 : (144*k+118)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_132 (k : Nat) : F (144*k+132) ↔ (G (48*k+44) = 0 ∨ G (36*k+33) = 0 ∨ False) := by
  have h4 : (144*k+132)%4 = 0 := by omega
  have q4 : (144*k+132)/4 = (36*k+33) := by omega
  have h3 : (144*k+132)%3 = 0 := by omega
  have q3 : (144*k+132)/3 = (48*k+44) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_144_134 (k : Nat) : F (144*k+134) ↔ (False) := by
  have h4 : (144*k+134)%4 ≠ 0 := by omega
  have h3 : (144*k+134)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_138 (k : Nat) : F (144*k+138) ↔ (G (48*k+46) = 0 ∨ False) := by
  have h4 : (144*k+138)%4 ≠ 0 := by omega
  have h3 : (144*k+138)%3 = 0 := by omega
  have q3 : (144*k+138)/3 = (48*k+46) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_144_142 (k : Nat) : F (144*k+142) ↔ (False) := by
  have h4 : (144*k+142)%4 ≠ 0 := by omega
  have h3 : (144*k+142)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_16 (k : Nat) : F (192*k+16) ↔ (G (48*k+4) = 0 ∨ False) := by
  have h4 : (192*k+16)%4 = 0 := by omega
  have q4 : (192*k+16)/4 = (48*k+4) := by omega
  have h3 : (192*k+16)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_192_36 (k : Nat) : F (192*k+36) ↔ (G (64*k+12) = 0 ∨ G (48*k+9) = 0 ∨ False) := by
  have h4 : (192*k+36)%4 = 0 := by omega
  have q4 : (192*k+36)/4 = (48*k+9) := by omega
  have h3 : (192*k+36)%3 = 0 := by omega
  have q3 : (192*k+36)/3 = (64*k+12) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_192_38 (k : Nat) : F (192*k+38) ↔ (False) := by
  have h4 : (192*k+38)%4 ≠ 0 := by omega
  have h3 : (192*k+38)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_42 (k : Nat) : F (192*k+42) ↔ (G (64*k+14) = 0 ∨ False) := by
  have h4 : (192*k+42)%4 ≠ 0 := by omega
  have h3 : (192*k+42)%3 = 0 := by omega
  have q3 : (192*k+42)/3 = (64*k+14) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_192_46 (k : Nat) : F (192*k+46) ↔ (False) := by
  have h4 : (192*k+46)%4 ≠ 0 := by omega
  have h3 : (192*k+46)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_48 (k : Nat) : F (192*k+48) ↔ (G (64*k+16) = 0 ∨ G (48*k+12) = 0 ∨ False) := by
  have h4 : (192*k+48)%4 = 0 := by omega
  have q4 : (192*k+48)/4 = (48*k+12) := by omega
  have h3 : (192*k+48)%3 = 0 := by omega
  have q3 : (192*k+48)/3 = (64*k+16) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_192_64 (k : Nat) : F (192*k+64) ↔ (G (48*k+16) = 0 ∨ False) := by
  have h4 : (192*k+64)%4 = 0 := by omega
  have q4 : (192*k+64)/4 = (48*k+16) := by omega
  have h3 : (192*k+64)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_192_80 (k : Nat) : F (192*k+80) ↔ (G (48*k+20) = 0 ∨ False) := by
  have h4 : (192*k+80)%4 = 0 := by omega
  have q4 : (192*k+80)/4 = (48*k+20) := by omega
  have h3 : (192*k+80)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_192_84 (k : Nat) : F (192*k+84) ↔ (G (64*k+28) = 0 ∨ G (48*k+21) = 0 ∨ False) := by
  have h4 : (192*k+84)%4 = 0 := by omega
  have q4 : (192*k+84)/4 = (48*k+21) := by omega
  have h3 : (192*k+84)%3 = 0 := by omega
  have q3 : (192*k+84)/3 = (64*k+28) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_192_86 (k : Nat) : F (192*k+86) ↔ (False) := by
  have h4 : (192*k+86)%4 ≠ 0 := by omega
  have h3 : (192*k+86)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_90 (k : Nat) : F (192*k+90) ↔ (G (64*k+30) = 0 ∨ False) := by
  have h4 : (192*k+90)%4 ≠ 0 := by omega
  have h3 : (192*k+90)%3 = 0 := by omega
  have q3 : (192*k+90)/3 = (64*k+30) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_192_94 (k : Nat) : F (192*k+94) ↔ (False) := by
  have h4 : (192*k+94)%4 ≠ 0 := by omega
  have h3 : (192*k+94)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_96 (k : Nat) : F (192*k+96) ↔ (G (64*k+32) = 0 ∨ G (48*k+24) = 0 ∨ False) := by
  have h4 : (192*k+96)%4 = 0 := by omega
  have q4 : (192*k+96)/4 = (48*k+24) := by omega
  have h3 : (192*k+96)%3 = 0 := by omega
  have q3 : (192*k+96)/3 = (64*k+32) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_192_112 (k : Nat) : F (192*k+112) ↔ (G (48*k+28) = 0 ∨ False) := by
  have h4 : (192*k+112)%4 = 0 := by omega
  have q4 : (192*k+112)/4 = (48*k+28) := by omega
  have h3 : (192*k+112)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_192_128 (k : Nat) : F (192*k+128) ↔ (G (48*k+32) = 0 ∨ False) := by
  have h4 : (192*k+128)%4 = 0 := by omega
  have q4 : (192*k+128)/4 = (48*k+32) := by omega
  have h3 : (192*k+128)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_192_132 (k : Nat) : F (192*k+132) ↔ (G (64*k+44) = 0 ∨ G (48*k+33) = 0 ∨ False) := by
  have h4 : (192*k+132)%4 = 0 := by omega
  have q4 : (192*k+132)/4 = (48*k+33) := by omega
  have h3 : (192*k+132)%3 = 0 := by omega
  have q3 : (192*k+132)/3 = (64*k+44) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_192_134 (k : Nat) : F (192*k+134) ↔ (False) := by
  have h4 : (192*k+134)%4 ≠ 0 := by omega
  have h3 : (192*k+134)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_138 (k : Nat) : F (192*k+138) ↔ (G (64*k+46) = 0 ∨ False) := by
  have h4 : (192*k+138)%4 ≠ 0 := by omega
  have h3 : (192*k+138)%3 = 0 := by omega
  have q3 : (192*k+138)/3 = (64*k+46) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_192_142 (k : Nat) : F (192*k+142) ↔ (False) := by
  have h4 : (192*k+142)%4 ≠ 0 := by omega
  have h3 : (192*k+142)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_144 (k : Nat) : F (192*k+144) ↔ (G (64*k+48) = 0 ∨ G (48*k+36) = 0 ∨ False) := by
  have h4 : (192*k+144)%4 = 0 := by omega
  have q4 : (192*k+144)/4 = (48*k+36) := by omega
  have h3 : (192*k+144)%3 = 0 := by omega
  have q3 : (192*k+144)/3 = (64*k+48) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_192_180 (k : Nat) : F (192*k+180) ↔ (G (64*k+60) = 0 ∨ G (48*k+45) = 0 ∨ False) := by
  have h4 : (192*k+180)%4 = 0 := by omega
  have q4 : (192*k+180)/4 = (48*k+45) := by omega
  have h3 : (192*k+180)%3 = 0 := by omega
  have q3 : (192*k+180)/3 = (64*k+60) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_192_182 (k : Nat) : F (192*k+182) ↔ (False) := by
  have h4 : (192*k+182)%4 ≠ 0 := by omega
  have h3 : (192*k+182)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_186 (k : Nat) : F (192*k+186) ↔ (G (64*k+62) = 0 ∨ False) := by
  have h4 : (192*k+186)%4 ≠ 0 := by omega
  have h3 : (192*k+186)%3 = 0 := by omega
  have q3 : (192*k+186)/3 = (64*k+62) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_192_190 (k : Nat) : F (192*k+190) ↔ (False) := by
  have h4 : (192*k+190)%4 ≠ 0 := by omega
  have h3 : (192*k+190)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_192 (k : Nat) : F (192*k+192) ↔ (G (64*k+64) = 0 ∨ G (48*k+48) = 0 ∨ False) := by
  have h4 : (192*k+192)%4 = 0 := by omega
  have q4 : (192*k+192)/4 = (48*k+48) := by omega
  have h3 : (192*k+192)%3 = 0 := by omega
  have q3 : (192*k+192)/3 = (64*k+64) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_42 (k : Nat) : F (576*k+42) ↔ (G (192*k+14) = 0 ∨ False) := by
  have h4 : (576*k+42)%4 ≠ 0 := by omega
  have h3 : (576*k+42)%3 = 0 := by omega
  have q3 : (576*k+42)/3 = (192*k+14) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_44 (k : Nat) : F (576*k+44) ↔ (G (144*k+11) = 0 ∨ False) := by
  have h4 : (576*k+44)%4 = 0 := by omega
  have q4 : (576*k+44)/4 = (144*k+11) := by omega
  have h3 : (576*k+44)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_46 (k : Nat) : F (576*k+46) ↔ (False) := by
  have h4 : (576*k+46)%4 ≠ 0 := by omega
  have h3 : (576*k+46)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_48 (k : Nat) : F (576*k+48) ↔ (G (192*k+16) = 0 ∨ G (144*k+12) = 0 ∨ False) := by
  have h4 : (576*k+48)%4 = 0 := by omega
  have q4 : (576*k+48)/4 = (144*k+12) := by omega
  have h3 : (576*k+48)%3 = 0 := by omega
  have q3 : (576*k+48)/3 = (192*k+16) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_50 (k : Nat) : F (576*k+50) ↔ (False) := by
  have h4 : (576*k+50)%4 ≠ 0 := by omega
  have h3 : (576*k+50)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_88 (k : Nat) : F (576*k+88) ↔ (G (144*k+22) = 0 ∨ False) := by
  have h4 : (576*k+88)%4 = 0 := by omega
  have q4 : (576*k+88)/4 = (144*k+22) := by omega
  have h3 : (576*k+88)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_90 (k : Nat) : F (576*k+90) ↔ (G (192*k+30) = 0 ∨ False) := by
  have h4 : (576*k+90)%4 ≠ 0 := by omega
  have h3 : (576*k+90)%3 = 0 := by omega
  have q3 : (576*k+90)/3 = (192*k+30) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_92 (k : Nat) : F (576*k+92) ↔ (G (144*k+23) = 0 ∨ False) := by
  have h4 : (576*k+92)%4 = 0 := by omega
  have q4 : (576*k+92)/4 = (144*k+23) := by omega
  have h3 : (576*k+92)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_94 (k : Nat) : F (576*k+94) ↔ (False) := by
  have h4 : (576*k+94)%4 ≠ 0 := by omega
  have h3 : (576*k+94)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_136 (k : Nat) : F (576*k+136) ↔ (G (144*k+34) = 0 ∨ False) := by
  have h4 : (576*k+136)%4 = 0 := by omega
  have q4 : (576*k+136)/4 = (144*k+34) := by omega
  have h3 : (576*k+136)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_138 (k : Nat) : F (576*k+138) ↔ (G (192*k+46) = 0 ∨ False) := by
  have h4 : (576*k+138)%4 ≠ 0 := by omega
  have h3 : (576*k+138)%3 = 0 := by omega
  have q3 : (576*k+138)/3 = (192*k+46) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_140 (k : Nat) : F (576*k+140) ↔ (G (144*k+35) = 0 ∨ False) := by
  have h4 : (576*k+140)%4 = 0 := by omega
  have q4 : (576*k+140)/4 = (144*k+35) := by omega
  have h3 : (576*k+140)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_142 (k : Nat) : F (576*k+142) ↔ (False) := by
  have h4 : (576*k+142)%4 ≠ 0 := by omega
  have h3 : (576*k+142)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_144 (k : Nat) : F (576*k+144) ↔ (G (192*k+48) = 0 ∨ G (144*k+36) = 0 ∨ False) := by
  have h4 : (576*k+144)%4 = 0 := by omega
  have q4 : (576*k+144)/4 = (144*k+36) := by omega
  have h3 : (576*k+144)%3 = 0 := by omega
  have q3 : (576*k+144)/3 = (192*k+48) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_146 (k : Nat) : F (576*k+146) ↔ (False) := by
  have h4 : (576*k+146)%4 ≠ 0 := by omega
  have h3 : (576*k+146)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_184 (k : Nat) : F (576*k+184) ↔ (G (144*k+46) = 0 ∨ False) := by
  have h4 : (576*k+184)%4 = 0 := by omega
  have q4 : (576*k+184)/4 = (144*k+46) := by omega
  have h3 : (576*k+184)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_186 (k : Nat) : F (576*k+186) ↔ (G (192*k+62) = 0 ∨ False) := by
  have h4 : (576*k+186)%4 ≠ 0 := by omega
  have h3 : (576*k+186)%3 = 0 := by omega
  have q3 : (576*k+186)/3 = (192*k+62) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_188 (k : Nat) : F (576*k+188) ↔ (G (144*k+47) = 0 ∨ False) := by
  have h4 : (576*k+188)%4 = 0 := by omega
  have q4 : (576*k+188)/4 = (144*k+47) := by omega
  have h3 : (576*k+188)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_190 (k : Nat) : F (576*k+190) ↔ (False) := by
  have h4 : (576*k+190)%4 ≠ 0 := by omega
  have h3 : (576*k+190)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_192 (k : Nat) : F (576*k+192) ↔ (G (192*k+64) = 0 ∨ G (144*k+48) = 0 ∨ False) := by
  have h4 : (576*k+192)%4 = 0 := by omega
  have q4 : (576*k+192)/4 = (144*k+48) := by omega
  have h3 : (576*k+192)%3 = 0 := by omega
  have q3 : (576*k+192)/3 = (192*k+64) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_194 (k : Nat) : F (576*k+194) ↔ (False) := by
  have h4 : (576*k+194)%4 ≠ 0 := by omega
  have h3 : (576*k+194)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_234 (k : Nat) : F (576*k+234) ↔ (G (192*k+78) = 0 ∨ False) := by
  have h4 : (576*k+234)%4 ≠ 0 := by omega
  have h3 : (576*k+234)%3 = 0 := by omega
  have q3 : (576*k+234)/3 = (192*k+78) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_236 (k : Nat) : F (576*k+236) ↔ (G (144*k+59) = 0 ∨ False) := by
  have h4 : (576*k+236)%4 = 0 := by omega
  have q4 : (576*k+236)/4 = (144*k+59) := by omega
  have h3 : (576*k+236)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_238 (k : Nat) : F (576*k+238) ↔ (False) := by
  have h4 : (576*k+238)%4 ≠ 0 := by omega
  have h3 : (576*k+238)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_240 (k : Nat) : F (576*k+240) ↔ (G (192*k+80) = 0 ∨ G (144*k+60) = 0 ∨ False) := by
  have h4 : (576*k+240)%4 = 0 := by omega
  have q4 : (576*k+240)/4 = (144*k+60) := by omega
  have h3 : (576*k+240)%3 = 0 := by omega
  have q3 : (576*k+240)/3 = (192*k+80) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_242 (k : Nat) : F (576*k+242) ↔ (False) := by
  have h4 : (576*k+242)%4 ≠ 0 := by omega
  have h3 : (576*k+242)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_280 (k : Nat) : F (576*k+280) ↔ (G (144*k+70) = 0 ∨ False) := by
  have h4 : (576*k+280)%4 = 0 := by omega
  have q4 : (576*k+280)/4 = (144*k+70) := by omega
  have h3 : (576*k+280)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_282 (k : Nat) : F (576*k+282) ↔ (G (192*k+94) = 0 ∨ False) := by
  have h4 : (576*k+282)%4 ≠ 0 := by omega
  have h3 : (576*k+282)%3 = 0 := by omega
  have q3 : (576*k+282)/3 = (192*k+94) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_284 (k : Nat) : F (576*k+284) ↔ (G (144*k+71) = 0 ∨ False) := by
  have h4 : (576*k+284)%4 = 0 := by omega
  have q4 : (576*k+284)/4 = (144*k+71) := by omega
  have h3 : (576*k+284)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_286 (k : Nat) : F (576*k+286) ↔ (False) := by
  have h4 : (576*k+286)%4 ≠ 0 := by omega
  have h3 : (576*k+286)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_288 (k : Nat) : F (576*k+288) ↔ (G (192*k+96) = 0 ∨ G (144*k+72) = 0 ∨ False) := by
  have h4 : (576*k+288)%4 = 0 := by omega
  have q4 : (576*k+288)/4 = (144*k+72) := by omega
  have h3 : (576*k+288)%3 = 0 := by omega
  have q3 : (576*k+288)/3 = (192*k+96) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_290 (k : Nat) : F (576*k+290) ↔ (False) := by
  have h4 : (576*k+290)%4 ≠ 0 := by omega
  have h3 : (576*k+290)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_330 (k : Nat) : F (576*k+330) ↔ (G (192*k+110) = 0 ∨ False) := by
  have h4 : (576*k+330)%4 ≠ 0 := by omega
  have h3 : (576*k+330)%3 = 0 := by omega
  have q3 : (576*k+330)/3 = (192*k+110) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_332 (k : Nat) : F (576*k+332) ↔ (G (144*k+83) = 0 ∨ False) := by
  have h4 : (576*k+332)%4 = 0 := by omega
  have q4 : (576*k+332)/4 = (144*k+83) := by omega
  have h3 : (576*k+332)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_334 (k : Nat) : F (576*k+334) ↔ (False) := by
  have h4 : (576*k+334)%4 ≠ 0 := by omega
  have h3 : (576*k+334)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_336 (k : Nat) : F (576*k+336) ↔ (G (192*k+112) = 0 ∨ G (144*k+84) = 0 ∨ False) := by
  have h4 : (576*k+336)%4 = 0 := by omega
  have q4 : (576*k+336)/4 = (144*k+84) := by omega
  have h3 : (576*k+336)%3 = 0 := by omega
  have q3 : (576*k+336)/3 = (192*k+112) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_338 (k : Nat) : F (576*k+338) ↔ (False) := by
  have h4 : (576*k+338)%4 ≠ 0 := by omega
  have h3 : (576*k+338)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_376 (k : Nat) : F (576*k+376) ↔ (G (144*k+94) = 0 ∨ False) := by
  have h4 : (576*k+376)%4 = 0 := by omega
  have q4 : (576*k+376)/4 = (144*k+94) := by omega
  have h3 : (576*k+376)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_378 (k : Nat) : F (576*k+378) ↔ (G (192*k+126) = 0 ∨ False) := by
  have h4 : (576*k+378)%4 ≠ 0 := by omega
  have h3 : (576*k+378)%3 = 0 := by omega
  have q3 : (576*k+378)/3 = (192*k+126) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_380 (k : Nat) : F (576*k+380) ↔ (G (144*k+95) = 0 ∨ False) := by
  have h4 : (576*k+380)%4 = 0 := by omega
  have q4 : (576*k+380)/4 = (144*k+95) := by omega
  have h3 : (576*k+380)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_382 (k : Nat) : F (576*k+382) ↔ (False) := by
  have h4 : (576*k+382)%4 ≠ 0 := by omega
  have h3 : (576*k+382)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_384 (k : Nat) : F (576*k+384) ↔ (G (192*k+128) = 0 ∨ G (144*k+96) = 0 ∨ False) := by
  have h4 : (576*k+384)%4 = 0 := by omega
  have q4 : (576*k+384)/4 = (144*k+96) := by omega
  have h3 : (576*k+384)%3 = 0 := by omega
  have q3 : (576*k+384)/3 = (192*k+128) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_386 (k : Nat) : F (576*k+386) ↔ (False) := by
  have h4 : (576*k+386)%4 ≠ 0 := by omega
  have h3 : (576*k+386)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_424 (k : Nat) : F (576*k+424) ↔ (G (144*k+106) = 0 ∨ False) := by
  have h4 : (576*k+424)%4 = 0 := by omega
  have q4 : (576*k+424)/4 = (144*k+106) := by omega
  have h3 : (576*k+424)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_426 (k : Nat) : F (576*k+426) ↔ (G (192*k+142) = 0 ∨ False) := by
  have h4 : (576*k+426)%4 ≠ 0 := by omega
  have h3 : (576*k+426)%3 = 0 := by omega
  have q3 : (576*k+426)/3 = (192*k+142) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_428 (k : Nat) : F (576*k+428) ↔ (G (144*k+107) = 0 ∨ False) := by
  have h4 : (576*k+428)%4 = 0 := by omega
  have q4 : (576*k+428)/4 = (144*k+107) := by omega
  have h3 : (576*k+428)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_430 (k : Nat) : F (576*k+430) ↔ (False) := by
  have h4 : (576*k+430)%4 ≠ 0 := by omega
  have h3 : (576*k+430)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_432 (k : Nat) : F (576*k+432) ↔ (G (192*k+144) = 0 ∨ G (144*k+108) = 0 ∨ False) := by
  have h4 : (576*k+432)%4 = 0 := by omega
  have q4 : (576*k+432)/4 = (144*k+108) := by omega
  have h3 : (576*k+432)%3 = 0 := by omega
  have q3 : (576*k+432)/3 = (192*k+144) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_434 (k : Nat) : F (576*k+434) ↔ (False) := by
  have h4 : (576*k+434)%4 ≠ 0 := by omega
  have h3 : (576*k+434)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_472 (k : Nat) : F (576*k+472) ↔ (G (144*k+118) = 0 ∨ False) := by
  have h4 : (576*k+472)%4 = 0 := by omega
  have q4 : (576*k+472)/4 = (144*k+118) := by omega
  have h3 : (576*k+472)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_474 (k : Nat) : F (576*k+474) ↔ (G (192*k+158) = 0 ∨ False) := by
  have h4 : (576*k+474)%4 ≠ 0 := by omega
  have h3 : (576*k+474)%3 = 0 := by omega
  have q3 : (576*k+474)/3 = (192*k+158) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_476 (k : Nat) : F (576*k+476) ↔ (G (144*k+119) = 0 ∨ False) := by
  have h4 : (576*k+476)%4 = 0 := by omega
  have q4 : (576*k+476)/4 = (144*k+119) := by omega
  have h3 : (576*k+476)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_478 (k : Nat) : F (576*k+478) ↔ (False) := by
  have h4 : (576*k+478)%4 ≠ 0 := by omega
  have h3 : (576*k+478)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_568 (k : Nat) : F (576*k+568) ↔ (G (144*k+142) = 0 ∨ False) := by
  have h4 : (576*k+568)%4 = 0 := by omega
  have q4 : (576*k+568)/4 = (144*k+142) := by omega
  have h3 : (576*k+568)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_570 (k : Nat) : F (576*k+570) ↔ (G (192*k+190) = 0 ∨ False) := by
  have h4 : (576*k+570)%4 ≠ 0 := by omega
  have h3 : (576*k+570)%3 = 0 := by omega
  have q3 : (576*k+570)/3 = (192*k+190) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_572 (k : Nat) : F (576*k+572) ↔ (G (144*k+143) = 0 ∨ False) := by
  have h4 : (576*k+572)%4 = 0 := by omega
  have q4 : (576*k+572)/4 = (144*k+143) := by omega
  have h3 : (576*k+572)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_574 (k : Nat) : F (576*k+574) ↔ (False) := by
  have h4 : (576*k+574)%4 ≠ 0 := by omega
  have h3 : (576*k+574)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_576_576 (k : Nat) : F (576*k+576) ↔ (G (192*k+192) = 0 ∨ G (144*k+144) = 0 ∨ False) := by
  have h4 : (576*k+576)%4 = 0 := by omega
  have q4 : (576*k+576)/4 = (144*k+144) := by omega
  have h3 : (576*k+576)%3 = 0 := by omega
  have q3 : (576*k+576)/3 = (192*k+192) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_578 (k : Nat) : F (576*k+578) ↔ (False) := by
  have h4 : (576*k+578)%4 ≠ 0 := by omega
  have h3 : (576*k+578)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem nine_36 (k x y : Nat) : tr (576*k+36) x 9 = tr (576*k+36) y 9 := by
  apply Classical.byContradiction
  intro neq
  have q0 : (48*k+4)-2 = (48*k+2) := by omega
  have v0 := zr (48*k+4) (by omega)
  rw [q0, f_48_4] at v0
  have v1 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+42) → F (576*k+44) at v1
  rw [f_576_42, f_576_44] at v1
  have q2 : (192*k+16)-2 = (192*k+14) := by omega
  have v2 := zr (192*k+16) (by omega)
  rw [q2, f_192_16] at v2
  have v3 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+44) → F (576*k+46) at v3
  rw [f_576_44, f_576_46] at v3
  have v4 := nd9 neq 6 (by decide) (by decide)
  change F (576*k+48) → F (576*k+50) at v4
  rw [f_576_48, f_576_50] at v4
  have v5 := odd_zero (12*k+1) (by omega)
  have e5 : (12*k+1)%4 = 1 := by omega
  rw [e5] at v5
  have u0 : ¬ (G (144*k+11) = 0) := by
    intro bad
    have check := v3
    simp [bad] at check
  have u1 : ¬ (G (192*k+14) = 0) := by
    intro bad
    have check := v1
    simp [u0, bad] at check
  have u2 : ¬ (G (192*k+16) = 0) := by
    intro bad
    have check := v4
    simp [bad] at check
  have u3 : (G (48*k+4) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u2, u1, bad] at check
  have u4 : ¬ (G (48*k+2) = 0) := by
    intro bad
    have check := v0
    simp [u3, bad] at check
  have u5 : ¬ (G (12*k+1) = 0) := by
    intro bad
    have check := v0
    simp [u3, bad] at check
  have check := v5
  simp [u5] at check

private theorem nine_38 (k x y : Nat) : tr (576*k+38) x 9 = tr (576*k+38) y 9 := by
  apply Classical.byContradiction
  intro neq
  have q0 : (48*k+4)-2 = (48*k+2) := by omega
  have v0 := zr (48*k+4) (by omega)
  rw [q0, f_48_4] at v0
  have v1 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+42) → F (576*k+44) at v1
  rw [f_576_42, f_576_44] at v1
  have q2 : (192*k+16)-2 = (192*k+14) := by omega
  have v2 := zr (192*k+16) (by omega)
  rw [q2, f_192_16] at v2
  have v3 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+44) → F (576*k+46) at v3
  rw [f_576_44, f_576_46] at v3
  have v4 := nd9 neq 5 (by decide) (by decide)
  change F (576*k+48) → F (576*k+50) at v4
  rw [f_576_48, f_576_50] at v4
  have v5 := odd_zero (12*k+1) (by omega)
  have e5 : (12*k+1)%4 = 1 := by omega
  rw [e5] at v5
  have u0 : ¬ (G (144*k+11) = 0) := by
    intro bad
    have check := v3
    simp [bad] at check
  have u1 : ¬ (G (192*k+14) = 0) := by
    intro bad
    have check := v1
    simp [u0, bad] at check
  have u2 : ¬ (G (192*k+16) = 0) := by
    intro bad
    have check := v4
    simp [bad] at check
  have u3 : (G (48*k+4) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u2, u1, bad] at check
  have u4 : ¬ (G (48*k+2) = 0) := by
    intro bad
    have check := v0
    simp [u3, bad] at check
  have u5 : ¬ (G (12*k+1) = 0) := by
    intro bad
    have check := v0
    simp [u3, bad] at check
  have check := v5
  simp [u5] at check

private theorem nine_84 (k x y : Nat) : tr (576*k+84) x 9 = tr (576*k+84) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+88) → F (576*k+90) at v0
  rw [f_576_88, f_576_90] at v0
  have q1 : (144*k+20)-2 = (144*k+18) := by omega
  have v1 := zr (144*k+20) (by omega)
  rw [q1, f_144_20] at v1
  have q2 : (144*k+22)-2 = (144*k+20) := by omega
  have v2 := zr (144*k+22) (by omega)
  rw [q2, f_144_22] at v2
  have v3 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+90) → F (576*k+92) at v3
  rw [f_576_90, f_576_92] at v3
  have v4 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+92) → F (576*k+94) at v4
  rw [f_576_92, f_576_94] at v4
  have v5 := odd_zero (36*k+5) (by omega)
  have e5 : (36*k+5)%4 = 1 := by omega
  rw [e5] at v5
  have u0 : ¬ (G (144*k+23) = 0) := by
    intro bad
    have check := v4
    simp [bad] at check
  have u1 : ¬ (G (192*k+30) = 0) := by
    intro bad
    have check := v3
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+22) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+20) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+18) = 0) := by
    intro bad
    have check := v1
    simp [u3, bad] at check
  have u5 : ¬ (G (36*k+5) = 0) := by
    intro bad
    have check := v1
    simp [u3, bad] at check
  have check := v5
  simp [u5] at check

private theorem nine_86 (k x y : Nat) : tr (576*k+86) x 9 = tr (576*k+86) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 1 (by decide) (by decide)
  change F (576*k+88) → F (576*k+90) at v0
  rw [f_576_88, f_576_90] at v0
  have q1 : (144*k+20)-2 = (144*k+18) := by omega
  have v1 := zr (144*k+20) (by omega)
  rw [q1, f_144_20] at v1
  have q2 : (144*k+22)-2 = (144*k+20) := by omega
  have v2 := zr (144*k+22) (by omega)
  rw [q2, f_144_22] at v2
  have v3 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+90) → F (576*k+92) at v3
  rw [f_576_90, f_576_92] at v3
  have v4 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+92) → F (576*k+94) at v4
  rw [f_576_92, f_576_94] at v4
  have v5 := odd_zero (36*k+5) (by omega)
  have e5 : (36*k+5)%4 = 1 := by omega
  rw [e5] at v5
  have u0 : ¬ (G (144*k+23) = 0) := by
    intro bad
    have check := v4
    simp [bad] at check
  have u1 : ¬ (G (192*k+30) = 0) := by
    intro bad
    have check := v3
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+22) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+20) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+18) = 0) := by
    intro bad
    have check := v1
    simp [u3, bad] at check
  have u5 : ¬ (G (36*k+5) = 0) := by
    intro bad
    have check := v1
    simp [u3, bad] at check
  have check := v5
  simp [u5] at check

private theorem nine_180 (k x y : Nat) : tr (576*k+180) x 9 = tr (576*k+180) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+184) → F (576*k+186) at v0
  rw [f_576_184, f_576_186] at v0
  have q1 : (144*k+36)-2 = (144*k+34) := by omega
  have v1 := zr (144*k+36) (by omega)
  rw [q1, f_144_36] at v1
  have q2 : (48*k+16)-2 = (48*k+14) := by omega
  have v2 := zr (48*k+16) (by omega)
  rw [q2] at v2
  have q3 : (144*k+38)-2 = (144*k+36) := by omega
  have v3 := zr (144*k+38) (by omega)
  rw [q3, f_144_38] at v3
  have q4 : (144*k+40)-2 = (144*k+38) := by omega
  have v4 := zr (144*k+40) (by omega)
  rw [q4] at v4
  have q5 : (144*k+42)-2 = (144*k+40) := by omega
  have v5 := zr (144*k+42) (by omega)
  rw [q5, f_144_42] at v5
  have q6 : (144*k+44)-2 = (144*k+42) := by omega
  have v6 := zr (144*k+44) (by omega)
  rw [q6] at v6
  have q7 : (144*k+46)-2 = (144*k+44) := by omega
  have v7 := zr (144*k+46) (by omega)
  rw [q7, f_144_46] at v7
  have v8 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+186) → F (576*k+188) at v8
  rw [f_576_186, f_576_188] at v8
  have q9 : (192*k+64)-2 = (192*k+62) := by omega
  have v9 := zr (192*k+64) (by omega)
  rw [q9, f_192_64] at v9
  have v10 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+188) → F (576*k+190) at v10
  rw [f_576_188, f_576_190] at v10
  have v11 := nd9 neq 6 (by decide) (by decide)
  change F (576*k+192) → F (576*k+194) at v11
  rw [f_576_192, f_576_194] at v11
  have v12 := odd_zero (36*k+9) (by omega)
  have e12 : (36*k+9)%4 = 1 := by omega
  rw [e12] at v12
  have u0 : ¬ (G (144*k+47) = 0) := by
    intro bad
    have check := v10
    simp [bad] at check
  have u1 : ¬ (G (192*k+62) = 0) := by
    intro bad
    have check := v8
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+46) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+44) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v7
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+42) = 0) := by
    intro bad
    have check := v6
    simp [u3, bad] at check
  have u5 : ¬ (G (192*k+64) = 0) := by
    intro bad
    have check := v11
    simp [bad] at check
  have u6 : (G (48*k+16) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v9
    simp [u5, u1, bad] at check
  have u7 : ¬ (G (48*k+14) = 0) := by
    intro bad
    have check := v2
    simp [u6, bad] at check
  have u8 : (G (144*k+40) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v5
    simp [u4, u7, bad] at check
  have u9 : ¬ (G (144*k+38) = 0) := by
    intro bad
    have check := v4
    simp [u8, bad] at check
  have u10 : (G (144*k+36) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v3
    simp [u9, bad] at check
  have u11 : ¬ (G (144*k+34) = 0) := by
    intro bad
    have check := v1
    simp [u10, bad] at check
  have u12 : ¬ (G (48*k+12) = 0) := by
    intro bad
    have check := v1
    simp [u10, bad] at check
  have u13 : ¬ (G (36*k+9) = 0) := by
    intro bad
    have check := v1
    simp [u10, bad] at check
  have check := v12
  simp [u13] at check

private theorem nine_182 (k x y : Nat) : tr (576*k+182) x 9 = tr (576*k+182) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 1 (by decide) (by decide)
  change F (576*k+184) → F (576*k+186) at v0
  rw [f_576_184, f_576_186] at v0
  have q1 : (144*k+36)-2 = (144*k+34) := by omega
  have v1 := zr (144*k+36) (by omega)
  rw [q1, f_144_36] at v1
  have q2 : (48*k+16)-2 = (48*k+14) := by omega
  have v2 := zr (48*k+16) (by omega)
  rw [q2] at v2
  have q3 : (144*k+38)-2 = (144*k+36) := by omega
  have v3 := zr (144*k+38) (by omega)
  rw [q3, f_144_38] at v3
  have q4 : (144*k+40)-2 = (144*k+38) := by omega
  have v4 := zr (144*k+40) (by omega)
  rw [q4] at v4
  have q5 : (144*k+42)-2 = (144*k+40) := by omega
  have v5 := zr (144*k+42) (by omega)
  rw [q5, f_144_42] at v5
  have q6 : (144*k+44)-2 = (144*k+42) := by omega
  have v6 := zr (144*k+44) (by omega)
  rw [q6] at v6
  have q7 : (144*k+46)-2 = (144*k+44) := by omega
  have v7 := zr (144*k+46) (by omega)
  rw [q7, f_144_46] at v7
  have v8 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+186) → F (576*k+188) at v8
  rw [f_576_186, f_576_188] at v8
  have q9 : (192*k+64)-2 = (192*k+62) := by omega
  have v9 := zr (192*k+64) (by omega)
  rw [q9, f_192_64] at v9
  have v10 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+188) → F (576*k+190) at v10
  rw [f_576_188, f_576_190] at v10
  have v11 := nd9 neq 5 (by decide) (by decide)
  change F (576*k+192) → F (576*k+194) at v11
  rw [f_576_192, f_576_194] at v11
  have v12 := odd_zero (36*k+9) (by omega)
  have e12 : (36*k+9)%4 = 1 := by omega
  rw [e12] at v12
  have u0 : ¬ (G (144*k+47) = 0) := by
    intro bad
    have check := v10
    simp [bad] at check
  have u1 : ¬ (G (192*k+62) = 0) := by
    intro bad
    have check := v8
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+46) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+44) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v7
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+42) = 0) := by
    intro bad
    have check := v6
    simp [u3, bad] at check
  have u5 : ¬ (G (192*k+64) = 0) := by
    intro bad
    have check := v11
    simp [bad] at check
  have u6 : (G (48*k+16) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v9
    simp [u5, u1, bad] at check
  have u7 : ¬ (G (48*k+14) = 0) := by
    intro bad
    have check := v2
    simp [u6, bad] at check
  have u8 : (G (144*k+40) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v5
    simp [u4, u7, bad] at check
  have u9 : ¬ (G (144*k+38) = 0) := by
    intro bad
    have check := v4
    simp [u8, bad] at check
  have u10 : (G (144*k+36) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v3
    simp [u9, bad] at check
  have u11 : ¬ (G (144*k+34) = 0) := by
    intro bad
    have check := v1
    simp [u10, bad] at check
  have u12 : ¬ (G (48*k+12) = 0) := by
    intro bad
    have check := v1
    simp [u10, bad] at check
  have u13 : ¬ (G (36*k+9) = 0) := by
    intro bad
    have check := v1
    simp [u10, bad] at check
  have check := v12
  simp [u13] at check

private theorem nine_228 (k x y : Nat) : tr (576*k+228) x 9 = tr (576*k+228) y 9 := by
  apply Classical.byContradiction
  intro neq
  have q0 : (48*k+20)-2 = (48*k+18) := by omega
  have v0 := zr (48*k+20) (by omega)
  rw [q0, f_48_20] at v0
  have v1 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+234) → F (576*k+236) at v1
  rw [f_576_234, f_576_236] at v1
  have q2 : (192*k+80)-2 = (192*k+78) := by omega
  have v2 := zr (192*k+80) (by omega)
  rw [q2, f_192_80] at v2
  have v3 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+236) → F (576*k+238) at v3
  rw [f_576_236, f_576_238] at v3
  have v4 := nd9 neq 6 (by decide) (by decide)
  change F (576*k+240) → F (576*k+242) at v4
  rw [f_576_240, f_576_242] at v4
  have v5 := odd_zero (12*k+5) (by omega)
  have e5 : (12*k+5)%4 = 1 := by omega
  rw [e5] at v5
  have u0 : ¬ (G (144*k+59) = 0) := by
    intro bad
    have check := v3
    simp [bad] at check
  have u1 : ¬ (G (192*k+78) = 0) := by
    intro bad
    have check := v1
    simp [u0, bad] at check
  have u2 : ¬ (G (192*k+80) = 0) := by
    intro bad
    have check := v4
    simp [bad] at check
  have u3 : (G (48*k+20) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u2, u1, bad] at check
  have u4 : ¬ (G (48*k+18) = 0) := by
    intro bad
    have check := v0
    simp [u3, bad] at check
  have u5 : ¬ (G (12*k+5) = 0) := by
    intro bad
    have check := v0
    simp [u3, bad] at check
  have check := v5
  simp [u5] at check

private theorem nine_230 (k x y : Nat) : tr (576*k+230) x 9 = tr (576*k+230) y 9 := by
  apply Classical.byContradiction
  intro neq
  have q0 : (192*k+80)-2 = (192*k+78) := by omega
  have v0 := zr (192*k+80) (by omega)
  rw [q0, f_192_80] at v0
  have v1 := nd9 neq 5 (by decide) (by decide)
  change F (576*k+240) → F (576*k+242) at v1
  rw [f_576_240, f_576_242] at v1
  have v2 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+234) → F (576*k+236) at v2
  rw [f_576_234, f_576_236] at v2
  have v3 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+236) → F (576*k+238) at v3
  rw [f_576_236, f_576_238] at v3
  have q4 : (48*k+20)-2 = (48*k+18) := by omega
  have v4 := zr (48*k+20) (by omega)
  rw [q4, f_48_20] at v4
  have v5 := odd_zero (12*k+5) (by omega)
  have e5 : (12*k+5)%4 = 1 := by omega
  rw [e5] at v5
  have u0 : ¬ (G (192*k+80) = 0) := by
    intro bad
    have check := v1
    simp [bad] at check
  have u1 : ¬ (G (144*k+60) = 0) := by
    intro bad
    have check := v1
    simp [bad] at check
  have u2 : ¬ (G (144*k+59) = 0) := by
    intro bad
    have check := v3
    simp [bad] at check
  have u3 : ¬ (G (192*k+78) = 0) := by
    intro bad
    have check := v2
    simp [u2, bad] at check
  have u4 : (G (48*k+20) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v0
    simp [u0, u3, bad] at check
  have u5 : ¬ (G (48*k+18) = 0) := by
    intro bad
    have check := v4
    simp [u4, bad] at check
  have u6 : ¬ (G (12*k+5) = 0) := by
    intro bad
    have check := v4
    simp [u4, bad] at check
  have check := v5
  simp [u6] at check

private theorem nine_324 (k x y : Nat) : tr (576*k+324) x 9 = tr (576*k+324) y 9 := by
  apply Classical.byContradiction
  intro neq
  have q0 : (192*k+112)-2 = (192*k+110) := by omega
  have v0 := zr (192*k+112) (by omega)
  rw [q0, f_192_112] at v0
  have v1 := nd9 neq 6 (by decide) (by decide)
  change F (576*k+336) → F (576*k+338) at v1
  rw [f_576_336, f_576_338] at v1
  have v2 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+332) → F (576*k+334) at v2
  rw [f_576_332, f_576_334] at v2
  have v3 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+330) → F (576*k+332) at v3
  rw [f_576_330, f_576_332] at v3
  have q4 : (48*k+28)-2 = (48*k+26) := by omega
  have v4 := zr (48*k+28) (by omega)
  rw [q4] at v4
  have q5 : (48*k+26)-2 = (48*k+24) := by omega
  have v5 := zr (48*k+26) (by omega)
  rw [q5, f_48_26] at v5
  have q6 : (48*k+24)-2 = (48*k+22) := by omega
  have v6 := zr (48*k+24) (by omega)
  rw [q6] at v6
  have q7 : (48*k+22)-2 = (48*k+20) := by omega
  have v7 := zr (48*k+22) (by omega)
  rw [q7, f_48_22] at v7
  have q8 : (48*k+20)-2 = (48*k+18) := by omega
  have v8 := zr (48*k+20) (by omega)
  rw [q8, f_48_20] at v8
  have v9 := odd_zero (12*k+5) (by omega)
  have e9 : (12*k+5)%4 = 1 := by omega
  rw [e9] at v9
  have u0 : ¬ (G (192*k+112) = 0) := by
    intro bad
    have check := v1
    simp [bad] at check
  have u1 : ¬ (G (144*k+84) = 0) := by
    intro bad
    have check := v1
    simp [bad] at check
  have u2 : ¬ (G (144*k+83) = 0) := by
    intro bad
    have check := v2
    simp [bad] at check
  have u3 : ¬ (G (192*k+110) = 0) := by
    intro bad
    have check := v3
    simp [u2, bad] at check
  have u4 : (G (48*k+28) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v0
    simp [u0, u3, bad] at check
  have u5 : ¬ (G (48*k+26) = 0) := by
    intro bad
    have check := v4
    simp [u4, bad] at check
  have u6 : (G (48*k+24) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v5
    simp [u5, bad] at check
  have u7 : ¬ (G (48*k+22) = 0) := by
    intro bad
    have check := v6
    simp [u6, bad] at check
  have u8 : (G (48*k+20) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v7
    simp [u7, bad] at check
  have u9 : ¬ (G (48*k+18) = 0) := by
    intro bad
    have check := v8
    simp [u8, bad] at check
  have u10 : ¬ (G (12*k+5) = 0) := by
    intro bad
    have check := v8
    simp [u8, bad] at check
  have check := v9
  simp [u10] at check

private theorem nine_326 (k x y : Nat) : tr (576*k+326) x 9 = tr (576*k+326) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+330) → F (576*k+332) at v0
  rw [f_576_330, f_576_332] at v0
  have q1 : (48*k+24)-2 = (48*k+22) := by omega
  have v1 := zr (48*k+24) (by omega)
  rw [q1] at v1
  have q2 : (48*k+22)-2 = (48*k+20) := by omega
  have v2 := zr (48*k+22) (by omega)
  rw [q2, f_48_22] at v2
  have q3 : (48*k+20)-2 = (48*k+18) := by omega
  have v3 := zr (48*k+20) (by omega)
  rw [q3, f_48_20] at v3
  have q4 : (48*k+28)-2 = (48*k+26) := by omega
  have v4 := zr (48*k+28) (by omega)
  rw [q4] at v4
  have q5 : (48*k+26)-2 = (48*k+24) := by omega
  have v5 := zr (48*k+26) (by omega)
  rw [q5, f_48_26] at v5
  have q6 : (192*k+112)-2 = (192*k+110) := by omega
  have v6 := zr (192*k+112) (by omega)
  rw [q6, f_192_112] at v6
  have v7 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+332) → F (576*k+334) at v7
  rw [f_576_332, f_576_334] at v7
  have v8 := nd9 neq 5 (by decide) (by decide)
  change F (576*k+336) → F (576*k+338) at v8
  rw [f_576_336, f_576_338] at v8
  have v9 := odd_zero (12*k+5) (by omega)
  have e9 : (12*k+5)%4 = 1 := by omega
  rw [e9] at v9
  have u0 : ¬ (G (144*k+83) = 0) := by
    intro bad
    have check := v7
    simp [bad] at check
  have u1 : ¬ (G (192*k+110) = 0) := by
    intro bad
    have check := v0
    simp [u0, bad] at check
  have u2 : ¬ (G (192*k+112) = 0) := by
    intro bad
    have check := v8
    simp [bad] at check
  have u3 : (G (48*k+28) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v6
    simp [u2, u1, bad] at check
  have u4 : ¬ (G (48*k+26) = 0) := by
    intro bad
    have check := v4
    simp [u3, bad] at check
  have u5 : (G (48*k+24) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v5
    simp [u4, bad] at check
  have u6 : ¬ (G (48*k+22) = 0) := by
    intro bad
    have check := v1
    simp [u5, bad] at check
  have u7 : (G (48*k+20) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u6, bad] at check
  have u8 : ¬ (G (48*k+18) = 0) := by
    intro bad
    have check := v3
    simp [u7, bad] at check
  have u9 : ¬ (G (12*k+5) = 0) := by
    intro bad
    have check := v3
    simp [u7, bad] at check
  have check := v9
  simp [u9] at check

private theorem nine_372 (k x y : Nat) : tr (576*k+372) x 9 = tr (576*k+372) y 9 := by
  apply Classical.byContradiction
  intro neq
  have q0 : (144*k+84)-2 = (144*k+82) := by omega
  have v0 := zr (144*k+84) (by omega)
  rw [q0, f_144_84] at v0
  have q1 : (144*k+94)-2 = (144*k+92) := by omega
  have v1 := zr (144*k+94) (by omega)
  rw [q1, f_144_94] at v1
  have q2 : (144*k+92)-2 = (144*k+90) := by omega
  have v2 := zr (144*k+92) (by omega)
  rw [q2] at v2
  have v3 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+376) → F (576*k+378) at v3
  rw [f_576_376, f_576_378] at v3
  have q4 : (144*k+90)-2 = (144*k+88) := by omega
  have v4 := zr (144*k+90) (by omega)
  rw [q4, f_144_90] at v4
  have v5 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+378) → F (576*k+380) at v5
  rw [f_576_378, f_576_380] at v5
  have q6 : (144*k+88)-2 = (144*k+86) := by omega
  have v6 := zr (144*k+88) (by omega)
  rw [q6] at v6
  have q7 : (144*k+86)-2 = (144*k+84) := by omega
  have v7 := zr (144*k+86) (by omega)
  rw [q7, f_144_86] at v7
  have q8 : (48*k+32)-2 = (48*k+30) := by omega
  have v8 := zr (48*k+32) (by omega)
  rw [q8] at v8
  have q9 : (192*k+128)-2 = (192*k+126) := by omega
  have v9 := zr (192*k+128) (by omega)
  rw [q9, f_192_128] at v9
  have v10 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+380) → F (576*k+382) at v10
  rw [f_576_380, f_576_382] at v10
  have v11 := nd9 neq 6 (by decide) (by decide)
  change F (576*k+384) → F (576*k+386) at v11
  rw [f_576_384, f_576_386] at v11
  have v12 := odd_zero (36*k+21) (by omega)
  have e12 : (36*k+21)%4 = 1 := by omega
  rw [e12] at v12
  have u0 : ¬ (G (144*k+95) = 0) := by
    intro bad
    have check := v10
    simp [bad] at check
  have u1 : ¬ (G (192*k+126) = 0) := by
    intro bad
    have check := v5
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+94) = 0) := by
    intro bad
    have check := v3
    simp [u1, bad] at check
  have u3 : (G (144*k+92) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v1
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+90) = 0) := by
    intro bad
    have check := v2
    simp [u3, bad] at check
  have u5 : ¬ (G (192*k+128) = 0) := by
    intro bad
    have check := v11
    simp [bad] at check
  have u6 : (G (48*k+32) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v9
    simp [u5, u1, bad] at check
  have u7 : ¬ (G (48*k+30) = 0) := by
    intro bad
    have check := v8
    simp [u6, bad] at check
  have u8 : (G (144*k+88) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v4
    simp [u4, u7, bad] at check
  have u9 : ¬ (G (144*k+86) = 0) := by
    intro bad
    have check := v6
    simp [u8, bad] at check
  have u10 : (G (144*k+84) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v7
    simp [u9, bad] at check
  have u11 : ¬ (G (144*k+82) = 0) := by
    intro bad
    have check := v0
    simp [u10, bad] at check
  have u12 : ¬ (G (48*k+28) = 0) := by
    intro bad
    have check := v0
    simp [u10, bad] at check
  have u13 : ¬ (G (36*k+21) = 0) := by
    intro bad
    have check := v0
    simp [u10, bad] at check
  have check := v12
  simp [u13] at check

private theorem nine_374 (k x y : Nat) : tr (576*k+374) x 9 = tr (576*k+374) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+378) → F (576*k+380) at v0
  rw [f_576_378, f_576_380] at v0
  have q1 : (144*k+88)-2 = (144*k+86) := by omega
  have v1 := zr (144*k+88) (by omega)
  rw [q1] at v1
  have q2 : (144*k+84)-2 = (144*k+82) := by omega
  have v2 := zr (144*k+84) (by omega)
  rw [q2, f_144_84] at v2
  have q3 : (144*k+94)-2 = (144*k+92) := by omega
  have v3 := zr (144*k+94) (by omega)
  rw [q3, f_144_94] at v3
  have q4 : (144*k+92)-2 = (144*k+90) := by omega
  have v4 := zr (144*k+92) (by omega)
  rw [q4] at v4
  have q5 : (144*k+90)-2 = (144*k+88) := by omega
  have v5 := zr (144*k+90) (by omega)
  rw [q5, f_144_90] at v5
  have q6 : (144*k+86)-2 = (144*k+84) := by omega
  have v6 := zr (144*k+86) (by omega)
  rw [q6, f_144_86] at v6
  have v7 := nd9 neq 1 (by decide) (by decide)
  change F (576*k+376) → F (576*k+378) at v7
  rw [f_576_376, f_576_378] at v7
  have q8 : (48*k+32)-2 = (48*k+30) := by omega
  have v8 := zr (48*k+32) (by omega)
  rw [q8] at v8
  have q9 : (192*k+128)-2 = (192*k+126) := by omega
  have v9 := zr (192*k+128) (by omega)
  rw [q9, f_192_128] at v9
  have v10 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+380) → F (576*k+382) at v10
  rw [f_576_380, f_576_382] at v10
  have v11 := nd9 neq 5 (by decide) (by decide)
  change F (576*k+384) → F (576*k+386) at v11
  rw [f_576_384, f_576_386] at v11
  have v12 := odd_zero (36*k+21) (by omega)
  have e12 : (36*k+21)%4 = 1 := by omega
  rw [e12] at v12
  have u0 : ¬ (G (144*k+95) = 0) := by
    intro bad
    have check := v10
    simp [bad] at check
  have u1 : ¬ (G (192*k+126) = 0) := by
    intro bad
    have check := v0
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+94) = 0) := by
    intro bad
    have check := v7
    simp [u1, bad] at check
  have u3 : (G (144*k+92) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v3
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+90) = 0) := by
    intro bad
    have check := v4
    simp [u3, bad] at check
  have u5 : ¬ (G (192*k+128) = 0) := by
    intro bad
    have check := v11
    simp [bad] at check
  have u6 : (G (48*k+32) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v9
    simp [u5, u1, bad] at check
  have u7 : ¬ (G (48*k+30) = 0) := by
    intro bad
    have check := v8
    simp [u6, bad] at check
  have u8 : (G (144*k+88) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v5
    simp [u4, u7, bad] at check
  have u9 : ¬ (G (144*k+86) = 0) := by
    intro bad
    have check := v1
    simp [u8, bad] at check
  have u10 : (G (144*k+84) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v6
    simp [u9, bad] at check
  have u11 : ¬ (G (144*k+82) = 0) := by
    intro bad
    have check := v2
    simp [u10, bad] at check
  have u12 : ¬ (G (48*k+28) = 0) := by
    intro bad
    have check := v2
    simp [u10, bad] at check
  have u13 : ¬ (G (36*k+21) = 0) := by
    intro bad
    have check := v2
    simp [u10, bad] at check
  have check := v12
  simp [u13] at check

private theorem nine_468 (k x y : Nat) : tr (576*k+468) x 9 = tr (576*k+468) y 9 := by
  apply Classical.byContradiction
  intro neq
  have q0 : (144*k+116)-2 = (144*k+114) := by omega
  have v0 := zr (144*k+116) (by omega)
  rw [q0, f_144_116] at v0
  have q1 : (144*k+118)-2 = (144*k+116) := by omega
  have v1 := zr (144*k+118) (by omega)
  rw [q1, f_144_118] at v1
  have v2 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+472) → F (576*k+474) at v2
  rw [f_576_472, f_576_474] at v2
  have v3 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+474) → F (576*k+476) at v3
  rw [f_576_474, f_576_476] at v3
  have v4 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+476) → F (576*k+478) at v4
  rw [f_576_476, f_576_478] at v4
  have v5 := odd_zero (36*k+29) (by omega)
  have e5 : (36*k+29)%4 = 1 := by omega
  rw [e5] at v5
  have u0 : ¬ (G (144*k+119) = 0) := by
    intro bad
    have check := v4
    simp [bad] at check
  have u1 : ¬ (G (192*k+158) = 0) := by
    intro bad
    have check := v3
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+118) = 0) := by
    intro bad
    have check := v2
    simp [u1, bad] at check
  have u3 : (G (144*k+116) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v1
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+114) = 0) := by
    intro bad
    have check := v0
    simp [u3, bad] at check
  have u5 : ¬ (G (36*k+29) = 0) := by
    intro bad
    have check := v0
    simp [u3, bad] at check
  have check := v5
  simp [u5] at check

private theorem nine_470 (k x y : Nat) : tr (576*k+470) x 9 = tr (576*k+470) y 9 := by
  apply Classical.byContradiction
  intro neq
  have q0 : (144*k+118)-2 = (144*k+116) := by omega
  have v0 := zr (144*k+118) (by omega)
  rw [q0, f_144_118] at v0
  have v1 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+474) → F (576*k+476) at v1
  rw [f_576_474, f_576_476] at v1
  have q2 : (144*k+116)-2 = (144*k+114) := by omega
  have v2 := zr (144*k+116) (by omega)
  rw [q2, f_144_116] at v2
  have v3 := nd9 neq 1 (by decide) (by decide)
  change F (576*k+472) → F (576*k+474) at v3
  rw [f_576_472, f_576_474] at v3
  have v4 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+476) → F (576*k+478) at v4
  rw [f_576_476, f_576_478] at v4
  have v5 := odd_zero (36*k+29) (by omega)
  have e5 : (36*k+29)%4 = 1 := by omega
  rw [e5] at v5
  have u0 : ¬ (G (144*k+119) = 0) := by
    intro bad
    have check := v4
    simp [bad] at check
  have u1 : ¬ (G (192*k+158) = 0) := by
    intro bad
    have check := v1
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+118) = 0) := by
    intro bad
    have check := v3
    simp [u1, bad] at check
  have u3 : (G (144*k+116) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v0
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+114) = 0) := by
    intro bad
    have check := v2
    simp [u3, bad] at check
  have u5 : ¬ (G (36*k+29) = 0) := by
    intro bad
    have check := v2
    simp [u3, bad] at check
  have check := v5
  simp [u5] at check

private theorem nine_132 (k x y : Nat) : tr (576*k+132) x 9 = tr (576*k+132) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+136) → F (576*k+138) at v0
  rw [f_576_136, f_576_138] at v0
  have q1 : (144*k+24)-2 = (144*k+22) := by omega
  have v1 := zr (144*k+24) (by omega)
  rw [q1, f_144_24] at v1
  have q2 : (48*k+10)-2 = (48*k+8) := by omega
  have v2 := zr (48*k+10) (by omega)
  rw [q2, f_48_10] at v2
  have q3 : (48*k+12)-2 = (48*k+10) := by omega
  have v3 := zr (48*k+12) (by omega)
  rw [q3] at v3
  have q4 : (144*k+26)-2 = (144*k+24) := by omega
  have v4 := zr (144*k+26) (by omega)
  rw [q4, f_144_26] at v4
  have q5 : (144*k+28)-2 = (144*k+26) := by omega
  have v5 := zr (144*k+28) (by omega)
  rw [q5] at v5
  have q6 : (144*k+30)-2 = (144*k+28) := by omega
  have v6 := zr (144*k+30) (by omega)
  rw [q6, f_144_30] at v6
  have q7 : (144*k+32)-2 = (144*k+30) := by omega
  have v7 := zr (144*k+32) (by omega)
  rw [q7] at v7
  have q8 : (144*k+34)-2 = (144*k+32) := by omega
  have v8 := zr (144*k+34) (by omega)
  rw [q8, f_144_34] at v8
  have v9 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+138) → F (576*k+140) at v9
  rw [f_576_138, f_576_140] at v9
  have q10 : (192*k+36)-2 = (192*k+34) := by omega
  have v10 := zr (192*k+36) (by omega)
  rw [q10, f_192_36] at v10
  have q11 : (64*k+16)-2 = (64*k+14) := by omega
  have v11 := zr (64*k+16) (by omega)
  rw [q11] at v11
  have q12 : (192*k+38)-2 = (192*k+36) := by omega
  have v12 := zr (192*k+38) (by omega)
  rw [q12, f_192_38] at v12
  have q13 : (192*k+40)-2 = (192*k+38) := by omega
  have v13 := zr (192*k+40) (by omega)
  rw [q13] at v13
  have q14 : (192*k+42)-2 = (192*k+40) := by omega
  have v14 := zr (192*k+42) (by omega)
  rw [q14, f_192_42] at v14
  have q15 : (192*k+44)-2 = (192*k+42) := by omega
  have v15 := zr (192*k+44) (by omega)
  rw [q15] at v15
  have q16 : (192*k+46)-2 = (192*k+44) := by omega
  have v16 := zr (192*k+46) (by omega)
  rw [q16, f_192_46] at v16
  have q17 : (192*k+48)-2 = (192*k+46) := by omega
  have v17 := zr (192*k+48) (by omega)
  rw [q17, f_192_48] at v17
  have v18 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+140) → F (576*k+142) at v18
  rw [f_576_140, f_576_142] at v18
  have v19 := nd9 neq 6 (by decide) (by decide)
  change F (576*k+144) → F (576*k+146) at v19
  rw [f_576_144, f_576_146] at v19
  have v20 := odd_zero (48*k+9) (by omega)
  have e20 : (48*k+9)%4 = 1 := by omega
  rw [e20] at v20
  have u0 : ¬ (G (144*k+35) = 0) := by
    intro bad
    have check := v18
    simp [bad] at check
  have u1 : ¬ (G (192*k+46) = 0) := by
    intro bad
    have check := v9
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+34) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+32) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v8
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+30) = 0) := by
    intro bad
    have check := v7
    simp [u3, bad] at check
  have u5 : (G (192*k+44) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v16
    simp [u1, bad] at check
  have u6 : ¬ (G (192*k+42) = 0) := by
    intro bad
    have check := v15
    simp [u5, bad] at check
  have u7 : ¬ (G (192*k+48) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u8 : ¬ (G (144*k+36) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u9 : (G (48*k+9) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v20
    simp [bad] at check
  have u10 : ¬ (G (192*k+36) = 0) := by
    intro bad
    have check := v10
    simp [u9, bad] at check
  have u11 : (G (192*k+38) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v12
    simp [u10, bad] at check
  have u12 : ¬ (G (192*k+40) = 0) := by
    intro bad
    have check := v13
    simp [u11, bad] at check
  have u13 : (G (64*k+14) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v14
    simp [u6, u12, bad] at check
  have u14 : ¬ (G (64*k+16) = 0) := by
    intro bad
    have check := v11
    simp [u13, bad] at check
  have u15 : (G (48*k+12) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v17
    simp [u7, u1, u14, bad] at check
  have u16 : ¬ (G (48*k+10) = 0) := by
    intro bad
    have check := v3
    simp [u15, bad] at check
  have u17 : (G (48*k+8) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u16, bad] at check
  have u18 : ¬ (G (144*k+24) = 0) := by
    intro bad
    have check := v1
    simp [u17, bad] at check
  have u19 : (G (144*k+26) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v4
    simp [u18, bad] at check
  have u20 : ¬ (G (144*k+28) = 0) := by
    intro bad
    have check := v5
    simp [u19, bad] at check
  have check := v6
  simp [u4, u20, u16] at check

private theorem nine_276 (k x y : Nat) : tr (576*k+276) x 9 = tr (576*k+276) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+280) → F (576*k+282) at v0
  rw [f_576_280, f_576_282] at v0
  have q1 : (144*k+60)-2 = (144*k+58) := by omega
  have v1 := zr (144*k+60) (by omega)
  rw [q1, f_144_60] at v1
  have q2 : (48*k+22)-2 = (48*k+20) := by omega
  have v2 := zr (48*k+22) (by omega)
  rw [q2, f_48_22] at v2
  have q3 : (48*k+24)-2 = (48*k+22) := by omega
  have v3 := zr (48*k+24) (by omega)
  rw [q3] at v3
  have q4 : (144*k+62)-2 = (144*k+60) := by omega
  have v4 := zr (144*k+62) (by omega)
  rw [q4, f_144_62] at v4
  have q5 : (144*k+64)-2 = (144*k+62) := by omega
  have v5 := zr (144*k+64) (by omega)
  rw [q5] at v5
  have q6 : (144*k+66)-2 = (144*k+64) := by omega
  have v6 := zr (144*k+66) (by omega)
  rw [q6, f_144_66] at v6
  have q7 : (144*k+68)-2 = (144*k+66) := by omega
  have v7 := zr (144*k+68) (by omega)
  rw [q7] at v7
  have q8 : (144*k+70)-2 = (144*k+68) := by omega
  have v8 := zr (144*k+70) (by omega)
  rw [q8, f_144_70] at v8
  have v9 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+282) → F (576*k+284) at v9
  rw [f_576_282, f_576_284] at v9
  have q10 : (192*k+84)-2 = (192*k+82) := by omega
  have v10 := zr (192*k+84) (by omega)
  rw [q10, f_192_84] at v10
  have q11 : (64*k+32)-2 = (64*k+30) := by omega
  have v11 := zr (64*k+32) (by omega)
  rw [q11] at v11
  have q12 : (192*k+86)-2 = (192*k+84) := by omega
  have v12 := zr (192*k+86) (by omega)
  rw [q12, f_192_86] at v12
  have q13 : (192*k+88)-2 = (192*k+86) := by omega
  have v13 := zr (192*k+88) (by omega)
  rw [q13] at v13
  have q14 : (192*k+90)-2 = (192*k+88) := by omega
  have v14 := zr (192*k+90) (by omega)
  rw [q14, f_192_90] at v14
  have q15 : (192*k+92)-2 = (192*k+90) := by omega
  have v15 := zr (192*k+92) (by omega)
  rw [q15] at v15
  have q16 : (192*k+94)-2 = (192*k+92) := by omega
  have v16 := zr (192*k+94) (by omega)
  rw [q16, f_192_94] at v16
  have q17 : (192*k+96)-2 = (192*k+94) := by omega
  have v17 := zr (192*k+96) (by omega)
  rw [q17, f_192_96] at v17
  have v18 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+284) → F (576*k+286) at v18
  rw [f_576_284, f_576_286] at v18
  have v19 := nd9 neq 6 (by decide) (by decide)
  change F (576*k+288) → F (576*k+290) at v19
  rw [f_576_288, f_576_290] at v19
  have v20 := odd_zero (48*k+21) (by omega)
  have e20 : (48*k+21)%4 = 1 := by omega
  rw [e20] at v20
  have u0 : ¬ (G (144*k+71) = 0) := by
    intro bad
    have check := v18
    simp [bad] at check
  have u1 : ¬ (G (192*k+94) = 0) := by
    intro bad
    have check := v9
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+70) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+68) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v8
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+66) = 0) := by
    intro bad
    have check := v7
    simp [u3, bad] at check
  have u5 : (G (192*k+92) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v16
    simp [u1, bad] at check
  have u6 : ¬ (G (192*k+90) = 0) := by
    intro bad
    have check := v15
    simp [u5, bad] at check
  have u7 : ¬ (G (192*k+96) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u8 : ¬ (G (144*k+72) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u9 : (G (48*k+21) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v20
    simp [bad] at check
  have u10 : ¬ (G (192*k+84) = 0) := by
    intro bad
    have check := v10
    simp [u9, bad] at check
  have u11 : (G (192*k+86) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v12
    simp [u10, bad] at check
  have u12 : ¬ (G (192*k+88) = 0) := by
    intro bad
    have check := v13
    simp [u11, bad] at check
  have u13 : (G (64*k+30) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v14
    simp [u6, u12, bad] at check
  have u14 : ¬ (G (64*k+32) = 0) := by
    intro bad
    have check := v11
    simp [u13, bad] at check
  have u15 : (G (48*k+24) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v17
    simp [u7, u1, u14, bad] at check
  have u16 : ¬ (G (48*k+22) = 0) := by
    intro bad
    have check := v3
    simp [u15, bad] at check
  have u17 : (G (48*k+20) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u16, bad] at check
  have u18 : ¬ (G (144*k+60) = 0) := by
    intro bad
    have check := v1
    simp [u17, bad] at check
  have u19 : (G (144*k+62) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v4
    simp [u18, bad] at check
  have u20 : ¬ (G (144*k+64) = 0) := by
    intro bad
    have check := v5
    simp [u19, bad] at check
  have check := v6
  simp [u4, u20, u16] at check

private theorem nine_420 (k x y : Nat) : tr (576*k+420) x 9 = tr (576*k+420) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+424) → F (576*k+426) at v0
  rw [f_576_424, f_576_426] at v0
  have q1 : (144*k+96)-2 = (144*k+94) := by omega
  have v1 := zr (144*k+96) (by omega)
  rw [q1, f_144_96] at v1
  have q2 : (48*k+34)-2 = (48*k+32) := by omega
  have v2 := zr (48*k+34) (by omega)
  rw [q2, f_48_34] at v2
  have q3 : (48*k+36)-2 = (48*k+34) := by omega
  have v3 := zr (48*k+36) (by omega)
  rw [q3] at v3
  have q4 : (144*k+98)-2 = (144*k+96) := by omega
  have v4 := zr (144*k+98) (by omega)
  rw [q4, f_144_98] at v4
  have q5 : (144*k+100)-2 = (144*k+98) := by omega
  have v5 := zr (144*k+100) (by omega)
  rw [q5] at v5
  have q6 : (144*k+102)-2 = (144*k+100) := by omega
  have v6 := zr (144*k+102) (by omega)
  rw [q6, f_144_102] at v6
  have q7 : (144*k+104)-2 = (144*k+102) := by omega
  have v7 := zr (144*k+104) (by omega)
  rw [q7] at v7
  have q8 : (144*k+106)-2 = (144*k+104) := by omega
  have v8 := zr (144*k+106) (by omega)
  rw [q8, f_144_106] at v8
  have v9 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+426) → F (576*k+428) at v9
  rw [f_576_426, f_576_428] at v9
  have q10 : (192*k+132)-2 = (192*k+130) := by omega
  have v10 := zr (192*k+132) (by omega)
  rw [q10, f_192_132] at v10
  have q11 : (64*k+48)-2 = (64*k+46) := by omega
  have v11 := zr (64*k+48) (by omega)
  rw [q11] at v11
  have q12 : (192*k+134)-2 = (192*k+132) := by omega
  have v12 := zr (192*k+134) (by omega)
  rw [q12, f_192_134] at v12
  have q13 : (192*k+136)-2 = (192*k+134) := by omega
  have v13 := zr (192*k+136) (by omega)
  rw [q13] at v13
  have q14 : (192*k+138)-2 = (192*k+136) := by omega
  have v14 := zr (192*k+138) (by omega)
  rw [q14, f_192_138] at v14
  have q15 : (192*k+140)-2 = (192*k+138) := by omega
  have v15 := zr (192*k+140) (by omega)
  rw [q15] at v15
  have q16 : (192*k+142)-2 = (192*k+140) := by omega
  have v16 := zr (192*k+142) (by omega)
  rw [q16, f_192_142] at v16
  have q17 : (192*k+144)-2 = (192*k+142) := by omega
  have v17 := zr (192*k+144) (by omega)
  rw [q17, f_192_144] at v17
  have v18 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+428) → F (576*k+430) at v18
  rw [f_576_428, f_576_430] at v18
  have v19 := nd9 neq 6 (by decide) (by decide)
  change F (576*k+432) → F (576*k+434) at v19
  rw [f_576_432, f_576_434] at v19
  have v20 := odd_zero (48*k+33) (by omega)
  have e20 : (48*k+33)%4 = 1 := by omega
  rw [e20] at v20
  have u0 : ¬ (G (144*k+107) = 0) := by
    intro bad
    have check := v18
    simp [bad] at check
  have u1 : ¬ (G (192*k+142) = 0) := by
    intro bad
    have check := v9
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+106) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+104) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v8
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+102) = 0) := by
    intro bad
    have check := v7
    simp [u3, bad] at check
  have u5 : (G (192*k+140) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v16
    simp [u1, bad] at check
  have u6 : ¬ (G (192*k+138) = 0) := by
    intro bad
    have check := v15
    simp [u5, bad] at check
  have u7 : ¬ (G (192*k+144) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u8 : ¬ (G (144*k+108) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u9 : (G (48*k+33) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v20
    simp [bad] at check
  have u10 : ¬ (G (192*k+132) = 0) := by
    intro bad
    have check := v10
    simp [u9, bad] at check
  have u11 : (G (192*k+134) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v12
    simp [u10, bad] at check
  have u12 : ¬ (G (192*k+136) = 0) := by
    intro bad
    have check := v13
    simp [u11, bad] at check
  have u13 : (G (64*k+46) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v14
    simp [u6, u12, bad] at check
  have u14 : ¬ (G (64*k+48) = 0) := by
    intro bad
    have check := v11
    simp [u13, bad] at check
  have u15 : (G (48*k+36) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v17
    simp [u7, u1, u14, bad] at check
  have u16 : ¬ (G (48*k+34) = 0) := by
    intro bad
    have check := v3
    simp [u15, bad] at check
  have u17 : (G (48*k+32) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u16, bad] at check
  have u18 : ¬ (G (144*k+96) = 0) := by
    intro bad
    have check := v1
    simp [u17, bad] at check
  have u19 : (G (144*k+98) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v4
    simp [u18, bad] at check
  have u20 : ¬ (G (144*k+100) = 0) := by
    intro bad
    have check := v5
    simp [u19, bad] at check
  have check := v6
  simp [u4, u20, u16] at check

private theorem nine_564 (k x y : Nat) : tr (576*k+564) x 9 = tr (576*k+564) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+568) → F (576*k+570) at v0
  rw [f_576_568, f_576_570] at v0
  have q1 : (144*k+132)-2 = (144*k+130) := by omega
  have v1 := zr (144*k+132) (by omega)
  rw [q1, f_144_132] at v1
  have q2 : (48*k+46)-2 = (48*k+44) := by omega
  have v2 := zr (48*k+46) (by omega)
  rw [q2, f_48_46] at v2
  have q3 : (48*k+48)-2 = (48*k+46) := by omega
  have v3 := zr (48*k+48) (by omega)
  rw [q3] at v3
  have q4 : (144*k+134)-2 = (144*k+132) := by omega
  have v4 := zr (144*k+134) (by omega)
  rw [q4, f_144_134] at v4
  have q5 : (144*k+136)-2 = (144*k+134) := by omega
  have v5 := zr (144*k+136) (by omega)
  rw [q5] at v5
  have q6 : (144*k+138)-2 = (144*k+136) := by omega
  have v6 := zr (144*k+138) (by omega)
  rw [q6, f_144_138] at v6
  have q7 : (144*k+140)-2 = (144*k+138) := by omega
  have v7 := zr (144*k+140) (by omega)
  rw [q7] at v7
  have q8 : (144*k+142)-2 = (144*k+140) := by omega
  have v8 := zr (144*k+142) (by omega)
  rw [q8, f_144_142] at v8
  have v9 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+570) → F (576*k+572) at v9
  rw [f_576_570, f_576_572] at v9
  have q10 : (192*k+180)-2 = (192*k+178) := by omega
  have v10 := zr (192*k+180) (by omega)
  rw [q10, f_192_180] at v10
  have q11 : (64*k+64)-2 = (64*k+62) := by omega
  have v11 := zr (64*k+64) (by omega)
  rw [q11] at v11
  have q12 : (192*k+182)-2 = (192*k+180) := by omega
  have v12 := zr (192*k+182) (by omega)
  rw [q12, f_192_182] at v12
  have q13 : (192*k+184)-2 = (192*k+182) := by omega
  have v13 := zr (192*k+184) (by omega)
  rw [q13] at v13
  have q14 : (192*k+186)-2 = (192*k+184) := by omega
  have v14 := zr (192*k+186) (by omega)
  rw [q14, f_192_186] at v14
  have q15 : (192*k+188)-2 = (192*k+186) := by omega
  have v15 := zr (192*k+188) (by omega)
  rw [q15] at v15
  have q16 : (192*k+190)-2 = (192*k+188) := by omega
  have v16 := zr (192*k+190) (by omega)
  rw [q16, f_192_190] at v16
  have q17 : (192*k+192)-2 = (192*k+190) := by omega
  have v17 := zr (192*k+192) (by omega)
  rw [q17, f_192_192] at v17
  have v18 := nd9 neq 4 (by decide) (by decide)
  change F (576*k+572) → F (576*k+574) at v18
  rw [f_576_572, f_576_574] at v18
  have v19 := nd9 neq 6 (by decide) (by decide)
  change F (576*k+576) → F (576*k+578) at v19
  rw [f_576_576, f_576_578] at v19
  have v20 := odd_zero (48*k+45) (by omega)
  have e20 : (48*k+45)%4 = 1 := by omega
  rw [e20] at v20
  have u0 : ¬ (G (144*k+143) = 0) := by
    intro bad
    have check := v18
    simp [bad] at check
  have u1 : ¬ (G (192*k+190) = 0) := by
    intro bad
    have check := v9
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+142) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+140) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v8
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+138) = 0) := by
    intro bad
    have check := v7
    simp [u3, bad] at check
  have u5 : (G (192*k+188) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v16
    simp [u1, bad] at check
  have u6 : ¬ (G (192*k+186) = 0) := by
    intro bad
    have check := v15
    simp [u5, bad] at check
  have u7 : ¬ (G (192*k+192) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u8 : ¬ (G (144*k+144) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u9 : (G (48*k+45) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v20
    simp [bad] at check
  have u10 : ¬ (G (192*k+180) = 0) := by
    intro bad
    have check := v10
    simp [u9, bad] at check
  have u11 : (G (192*k+182) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v12
    simp [u10, bad] at check
  have u12 : ¬ (G (192*k+184) = 0) := by
    intro bad
    have check := v13
    simp [u11, bad] at check
  have u13 : (G (64*k+62) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v14
    simp [u6, u12, bad] at check
  have u14 : ¬ (G (64*k+64) = 0) := by
    intro bad
    have check := v11
    simp [u13, bad] at check
  have u15 : (G (48*k+48) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v17
    simp [u7, u1, u14, bad] at check
  have u16 : ¬ (G (48*k+46) = 0) := by
    intro bad
    have check := v3
    simp [u15, bad] at check
  have u17 : (G (48*k+44) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u16, bad] at check
  have u18 : ¬ (G (144*k+132) = 0) := by
    intro bad
    have check := v1
    simp [u17, bad] at check
  have u19 : (G (144*k+134) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v4
    simp [u18, bad] at check
  have u20 : ¬ (G (144*k+136) = 0) := by
    intro bad
    have check := v5
    simp [u19, bad] at check
  have check := v6
  simp [u4, u20, u16] at check

private theorem nine_134 (k x y : Nat) : tr (576*k+134) x 9 = tr (576*k+134) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 1 (by decide) (by decide)
  change F (576*k+136) → F (576*k+138) at v0
  rw [f_576_136, f_576_138] at v0
  have q1 : (144*k+24)-2 = (144*k+22) := by omega
  have v1 := zr (144*k+24) (by omega)
  rw [q1, f_144_24] at v1
  have q2 : (48*k+10)-2 = (48*k+8) := by omega
  have v2 := zr (48*k+10) (by omega)
  rw [q2, f_48_10] at v2
  have q3 : (48*k+12)-2 = (48*k+10) := by omega
  have v3 := zr (48*k+12) (by omega)
  rw [q3] at v3
  have q4 : (144*k+26)-2 = (144*k+24) := by omega
  have v4 := zr (144*k+26) (by omega)
  rw [q4, f_144_26] at v4
  have q5 : (144*k+28)-2 = (144*k+26) := by omega
  have v5 := zr (144*k+28) (by omega)
  rw [q5] at v5
  have q6 : (144*k+30)-2 = (144*k+28) := by omega
  have v6 := zr (144*k+30) (by omega)
  rw [q6, f_144_30] at v6
  have q7 : (144*k+32)-2 = (144*k+30) := by omega
  have v7 := zr (144*k+32) (by omega)
  rw [q7] at v7
  have q8 : (144*k+34)-2 = (144*k+32) := by omega
  have v8 := zr (144*k+34) (by omega)
  rw [q8, f_144_34] at v8
  have v9 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+138) → F (576*k+140) at v9
  rw [f_576_138, f_576_140] at v9
  have q10 : (192*k+36)-2 = (192*k+34) := by omega
  have v10 := zr (192*k+36) (by omega)
  rw [q10, f_192_36] at v10
  have q11 : (64*k+16)-2 = (64*k+14) := by omega
  have v11 := zr (64*k+16) (by omega)
  rw [q11] at v11
  have q12 : (192*k+38)-2 = (192*k+36) := by omega
  have v12 := zr (192*k+38) (by omega)
  rw [q12, f_192_38] at v12
  have q13 : (192*k+40)-2 = (192*k+38) := by omega
  have v13 := zr (192*k+40) (by omega)
  rw [q13] at v13
  have q14 : (192*k+42)-2 = (192*k+40) := by omega
  have v14 := zr (192*k+42) (by omega)
  rw [q14, f_192_42] at v14
  have q15 : (192*k+44)-2 = (192*k+42) := by omega
  have v15 := zr (192*k+44) (by omega)
  rw [q15] at v15
  have q16 : (192*k+46)-2 = (192*k+44) := by omega
  have v16 := zr (192*k+46) (by omega)
  rw [q16, f_192_46] at v16
  have q17 : (192*k+48)-2 = (192*k+46) := by omega
  have v17 := zr (192*k+48) (by omega)
  rw [q17, f_192_48] at v17
  have v18 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+140) → F (576*k+142) at v18
  rw [f_576_140, f_576_142] at v18
  have v19 := nd9 neq 5 (by decide) (by decide)
  change F (576*k+144) → F (576*k+146) at v19
  rw [f_576_144, f_576_146] at v19
  have v20 := odd_zero (48*k+9) (by omega)
  have e20 : (48*k+9)%4 = 1 := by omega
  rw [e20] at v20
  have u0 : ¬ (G (144*k+35) = 0) := by
    intro bad
    have check := v18
    simp [bad] at check
  have u1 : ¬ (G (192*k+46) = 0) := by
    intro bad
    have check := v9
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+34) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+32) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v8
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+30) = 0) := by
    intro bad
    have check := v7
    simp [u3, bad] at check
  have u5 : (G (192*k+44) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v16
    simp [u1, bad] at check
  have u6 : ¬ (G (192*k+42) = 0) := by
    intro bad
    have check := v15
    simp [u5, bad] at check
  have u7 : ¬ (G (192*k+48) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u8 : ¬ (G (144*k+36) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u9 : (G (48*k+9) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v20
    simp [bad] at check
  have u10 : ¬ (G (192*k+36) = 0) := by
    intro bad
    have check := v10
    simp [u9, bad] at check
  have u11 : (G (192*k+38) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v12
    simp [u10, bad] at check
  have u12 : ¬ (G (192*k+40) = 0) := by
    intro bad
    have check := v13
    simp [u11, bad] at check
  have u13 : (G (64*k+14) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v14
    simp [u6, u12, bad] at check
  have u14 : ¬ (G (64*k+16) = 0) := by
    intro bad
    have check := v11
    simp [u13, bad] at check
  have u15 : (G (48*k+12) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v17
    simp [u7, u1, u14, bad] at check
  have u16 : ¬ (G (48*k+10) = 0) := by
    intro bad
    have check := v3
    simp [u15, bad] at check
  have u17 : (G (48*k+8) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u16, bad] at check
  have u18 : ¬ (G (144*k+24) = 0) := by
    intro bad
    have check := v1
    simp [u17, bad] at check
  have u19 : (G (144*k+26) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v4
    simp [u18, bad] at check
  have u20 : ¬ (G (144*k+28) = 0) := by
    intro bad
    have check := v5
    simp [u19, bad] at check
  have check := v6
  simp [u4, u20, u16] at check

private theorem nine_278 (k x y : Nat) : tr (576*k+278) x 9 = tr (576*k+278) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 1 (by decide) (by decide)
  change F (576*k+280) → F (576*k+282) at v0
  rw [f_576_280, f_576_282] at v0
  have q1 : (144*k+60)-2 = (144*k+58) := by omega
  have v1 := zr (144*k+60) (by omega)
  rw [q1, f_144_60] at v1
  have q2 : (48*k+22)-2 = (48*k+20) := by omega
  have v2 := zr (48*k+22) (by omega)
  rw [q2, f_48_22] at v2
  have q3 : (48*k+24)-2 = (48*k+22) := by omega
  have v3 := zr (48*k+24) (by omega)
  rw [q3] at v3
  have q4 : (144*k+62)-2 = (144*k+60) := by omega
  have v4 := zr (144*k+62) (by omega)
  rw [q4, f_144_62] at v4
  have q5 : (144*k+64)-2 = (144*k+62) := by omega
  have v5 := zr (144*k+64) (by omega)
  rw [q5] at v5
  have q6 : (144*k+66)-2 = (144*k+64) := by omega
  have v6 := zr (144*k+66) (by omega)
  rw [q6, f_144_66] at v6
  have q7 : (144*k+68)-2 = (144*k+66) := by omega
  have v7 := zr (144*k+68) (by omega)
  rw [q7] at v7
  have q8 : (144*k+70)-2 = (144*k+68) := by omega
  have v8 := zr (144*k+70) (by omega)
  rw [q8, f_144_70] at v8
  have v9 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+282) → F (576*k+284) at v9
  rw [f_576_282, f_576_284] at v9
  have q10 : (192*k+84)-2 = (192*k+82) := by omega
  have v10 := zr (192*k+84) (by omega)
  rw [q10, f_192_84] at v10
  have q11 : (64*k+32)-2 = (64*k+30) := by omega
  have v11 := zr (64*k+32) (by omega)
  rw [q11] at v11
  have q12 : (192*k+86)-2 = (192*k+84) := by omega
  have v12 := zr (192*k+86) (by omega)
  rw [q12, f_192_86] at v12
  have q13 : (192*k+88)-2 = (192*k+86) := by omega
  have v13 := zr (192*k+88) (by omega)
  rw [q13] at v13
  have q14 : (192*k+90)-2 = (192*k+88) := by omega
  have v14 := zr (192*k+90) (by omega)
  rw [q14, f_192_90] at v14
  have q15 : (192*k+92)-2 = (192*k+90) := by omega
  have v15 := zr (192*k+92) (by omega)
  rw [q15] at v15
  have q16 : (192*k+94)-2 = (192*k+92) := by omega
  have v16 := zr (192*k+94) (by omega)
  rw [q16, f_192_94] at v16
  have q17 : (192*k+96)-2 = (192*k+94) := by omega
  have v17 := zr (192*k+96) (by omega)
  rw [q17, f_192_96] at v17
  have v18 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+284) → F (576*k+286) at v18
  rw [f_576_284, f_576_286] at v18
  have v19 := nd9 neq 5 (by decide) (by decide)
  change F (576*k+288) → F (576*k+290) at v19
  rw [f_576_288, f_576_290] at v19
  have v20 := odd_zero (48*k+21) (by omega)
  have e20 : (48*k+21)%4 = 1 := by omega
  rw [e20] at v20
  have u0 : ¬ (G (144*k+71) = 0) := by
    intro bad
    have check := v18
    simp [bad] at check
  have u1 : ¬ (G (192*k+94) = 0) := by
    intro bad
    have check := v9
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+70) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+68) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v8
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+66) = 0) := by
    intro bad
    have check := v7
    simp [u3, bad] at check
  have u5 : (G (192*k+92) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v16
    simp [u1, bad] at check
  have u6 : ¬ (G (192*k+90) = 0) := by
    intro bad
    have check := v15
    simp [u5, bad] at check
  have u7 : ¬ (G (192*k+96) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u8 : ¬ (G (144*k+72) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u9 : (G (48*k+21) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v20
    simp [bad] at check
  have u10 : ¬ (G (192*k+84) = 0) := by
    intro bad
    have check := v10
    simp [u9, bad] at check
  have u11 : (G (192*k+86) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v12
    simp [u10, bad] at check
  have u12 : ¬ (G (192*k+88) = 0) := by
    intro bad
    have check := v13
    simp [u11, bad] at check
  have u13 : (G (64*k+30) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v14
    simp [u6, u12, bad] at check
  have u14 : ¬ (G (64*k+32) = 0) := by
    intro bad
    have check := v11
    simp [u13, bad] at check
  have u15 : (G (48*k+24) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v17
    simp [u7, u1, u14, bad] at check
  have u16 : ¬ (G (48*k+22) = 0) := by
    intro bad
    have check := v3
    simp [u15, bad] at check
  have u17 : (G (48*k+20) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u16, bad] at check
  have u18 : ¬ (G (144*k+60) = 0) := by
    intro bad
    have check := v1
    simp [u17, bad] at check
  have u19 : (G (144*k+62) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v4
    simp [u18, bad] at check
  have u20 : ¬ (G (144*k+64) = 0) := by
    intro bad
    have check := v5
    simp [u19, bad] at check
  have check := v6
  simp [u4, u20, u16] at check

private theorem nine_422 (k x y : Nat) : tr (576*k+422) x 9 = tr (576*k+422) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 1 (by decide) (by decide)
  change F (576*k+424) → F (576*k+426) at v0
  rw [f_576_424, f_576_426] at v0
  have q1 : (144*k+96)-2 = (144*k+94) := by omega
  have v1 := zr (144*k+96) (by omega)
  rw [q1, f_144_96] at v1
  have q2 : (48*k+34)-2 = (48*k+32) := by omega
  have v2 := zr (48*k+34) (by omega)
  rw [q2, f_48_34] at v2
  have q3 : (48*k+36)-2 = (48*k+34) := by omega
  have v3 := zr (48*k+36) (by omega)
  rw [q3] at v3
  have q4 : (144*k+98)-2 = (144*k+96) := by omega
  have v4 := zr (144*k+98) (by omega)
  rw [q4, f_144_98] at v4
  have q5 : (144*k+100)-2 = (144*k+98) := by omega
  have v5 := zr (144*k+100) (by omega)
  rw [q5] at v5
  have q6 : (144*k+102)-2 = (144*k+100) := by omega
  have v6 := zr (144*k+102) (by omega)
  rw [q6, f_144_102] at v6
  have q7 : (144*k+104)-2 = (144*k+102) := by omega
  have v7 := zr (144*k+104) (by omega)
  rw [q7] at v7
  have q8 : (144*k+106)-2 = (144*k+104) := by omega
  have v8 := zr (144*k+106) (by omega)
  rw [q8, f_144_106] at v8
  have v9 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+426) → F (576*k+428) at v9
  rw [f_576_426, f_576_428] at v9
  have q10 : (192*k+132)-2 = (192*k+130) := by omega
  have v10 := zr (192*k+132) (by omega)
  rw [q10, f_192_132] at v10
  have q11 : (64*k+48)-2 = (64*k+46) := by omega
  have v11 := zr (64*k+48) (by omega)
  rw [q11] at v11
  have q12 : (192*k+134)-2 = (192*k+132) := by omega
  have v12 := zr (192*k+134) (by omega)
  rw [q12, f_192_134] at v12
  have q13 : (192*k+136)-2 = (192*k+134) := by omega
  have v13 := zr (192*k+136) (by omega)
  rw [q13] at v13
  have q14 : (192*k+138)-2 = (192*k+136) := by omega
  have v14 := zr (192*k+138) (by omega)
  rw [q14, f_192_138] at v14
  have q15 : (192*k+140)-2 = (192*k+138) := by omega
  have v15 := zr (192*k+140) (by omega)
  rw [q15] at v15
  have q16 : (192*k+142)-2 = (192*k+140) := by omega
  have v16 := zr (192*k+142) (by omega)
  rw [q16, f_192_142] at v16
  have q17 : (192*k+144)-2 = (192*k+142) := by omega
  have v17 := zr (192*k+144) (by omega)
  rw [q17, f_192_144] at v17
  have v18 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+428) → F (576*k+430) at v18
  rw [f_576_428, f_576_430] at v18
  have v19 := nd9 neq 5 (by decide) (by decide)
  change F (576*k+432) → F (576*k+434) at v19
  rw [f_576_432, f_576_434] at v19
  have v20 := odd_zero (48*k+33) (by omega)
  have e20 : (48*k+33)%4 = 1 := by omega
  rw [e20] at v20
  have u0 : ¬ (G (144*k+107) = 0) := by
    intro bad
    have check := v18
    simp [bad] at check
  have u1 : ¬ (G (192*k+142) = 0) := by
    intro bad
    have check := v9
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+106) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+104) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v8
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+102) = 0) := by
    intro bad
    have check := v7
    simp [u3, bad] at check
  have u5 : (G (192*k+140) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v16
    simp [u1, bad] at check
  have u6 : ¬ (G (192*k+138) = 0) := by
    intro bad
    have check := v15
    simp [u5, bad] at check
  have u7 : ¬ (G (192*k+144) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u8 : ¬ (G (144*k+108) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u9 : (G (48*k+33) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v20
    simp [bad] at check
  have u10 : ¬ (G (192*k+132) = 0) := by
    intro bad
    have check := v10
    simp [u9, bad] at check
  have u11 : (G (192*k+134) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v12
    simp [u10, bad] at check
  have u12 : ¬ (G (192*k+136) = 0) := by
    intro bad
    have check := v13
    simp [u11, bad] at check
  have u13 : (G (64*k+46) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v14
    simp [u6, u12, bad] at check
  have u14 : ¬ (G (64*k+48) = 0) := by
    intro bad
    have check := v11
    simp [u13, bad] at check
  have u15 : (G (48*k+36) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v17
    simp [u7, u1, u14, bad] at check
  have u16 : ¬ (G (48*k+34) = 0) := by
    intro bad
    have check := v3
    simp [u15, bad] at check
  have u17 : (G (48*k+32) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u16, bad] at check
  have u18 : ¬ (G (144*k+96) = 0) := by
    intro bad
    have check := v1
    simp [u17, bad] at check
  have u19 : (G (144*k+98) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v4
    simp [u18, bad] at check
  have u20 : ¬ (G (144*k+100) = 0) := by
    intro bad
    have check := v5
    simp [u19, bad] at check
  have check := v6
  simp [u4, u20, u16] at check

private theorem nine_566 (k x y : Nat) : tr (576*k+566) x 9 = tr (576*k+566) y 9 := by
  apply Classical.byContradiction
  intro neq
  have v0 := nd9 neq 1 (by decide) (by decide)
  change F (576*k+568) → F (576*k+570) at v0
  rw [f_576_568, f_576_570] at v0
  have q1 : (144*k+132)-2 = (144*k+130) := by omega
  have v1 := zr (144*k+132) (by omega)
  rw [q1, f_144_132] at v1
  have q2 : (48*k+46)-2 = (48*k+44) := by omega
  have v2 := zr (48*k+46) (by omega)
  rw [q2, f_48_46] at v2
  have q3 : (48*k+48)-2 = (48*k+46) := by omega
  have v3 := zr (48*k+48) (by omega)
  rw [q3] at v3
  have q4 : (144*k+134)-2 = (144*k+132) := by omega
  have v4 := zr (144*k+134) (by omega)
  rw [q4, f_144_134] at v4
  have q5 : (144*k+136)-2 = (144*k+134) := by omega
  have v5 := zr (144*k+136) (by omega)
  rw [q5] at v5
  have q6 : (144*k+138)-2 = (144*k+136) := by omega
  have v6 := zr (144*k+138) (by omega)
  rw [q6, f_144_138] at v6
  have q7 : (144*k+140)-2 = (144*k+138) := by omega
  have v7 := zr (144*k+140) (by omega)
  rw [q7] at v7
  have q8 : (144*k+142)-2 = (144*k+140) := by omega
  have v8 := zr (144*k+142) (by omega)
  rw [q8, f_144_142] at v8
  have v9 := nd9 neq 2 (by decide) (by decide)
  change F (576*k+570) → F (576*k+572) at v9
  rw [f_576_570, f_576_572] at v9
  have q10 : (192*k+180)-2 = (192*k+178) := by omega
  have v10 := zr (192*k+180) (by omega)
  rw [q10, f_192_180] at v10
  have q11 : (64*k+64)-2 = (64*k+62) := by omega
  have v11 := zr (64*k+64) (by omega)
  rw [q11] at v11
  have q12 : (192*k+182)-2 = (192*k+180) := by omega
  have v12 := zr (192*k+182) (by omega)
  rw [q12, f_192_182] at v12
  have q13 : (192*k+184)-2 = (192*k+182) := by omega
  have v13 := zr (192*k+184) (by omega)
  rw [q13] at v13
  have q14 : (192*k+186)-2 = (192*k+184) := by omega
  have v14 := zr (192*k+186) (by omega)
  rw [q14, f_192_186] at v14
  have q15 : (192*k+188)-2 = (192*k+186) := by omega
  have v15 := zr (192*k+188) (by omega)
  rw [q15] at v15
  have q16 : (192*k+190)-2 = (192*k+188) := by omega
  have v16 := zr (192*k+190) (by omega)
  rw [q16, f_192_190] at v16
  have q17 : (192*k+192)-2 = (192*k+190) := by omega
  have v17 := zr (192*k+192) (by omega)
  rw [q17, f_192_192] at v17
  have v18 := nd9 neq 3 (by decide) (by decide)
  change F (576*k+572) → F (576*k+574) at v18
  rw [f_576_572, f_576_574] at v18
  have v19 := nd9 neq 5 (by decide) (by decide)
  change F (576*k+576) → F (576*k+578) at v19
  rw [f_576_576, f_576_578] at v19
  have v20 := odd_zero (48*k+45) (by omega)
  have e20 : (48*k+45)%4 = 1 := by omega
  rw [e20] at v20
  have u0 : ¬ (G (144*k+143) = 0) := by
    intro bad
    have check := v18
    simp [bad] at check
  have u1 : ¬ (G (192*k+190) = 0) := by
    intro bad
    have check := v9
    simp [u0, bad] at check
  have u2 : ¬ (G (144*k+142) = 0) := by
    intro bad
    have check := v0
    simp [u1, bad] at check
  have u3 : (G (144*k+140) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v8
    simp [u2, bad] at check
  have u4 : ¬ (G (144*k+138) = 0) := by
    intro bad
    have check := v7
    simp [u3, bad] at check
  have u5 : (G (192*k+188) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v16
    simp [u1, bad] at check
  have u6 : ¬ (G (192*k+186) = 0) := by
    intro bad
    have check := v15
    simp [u5, bad] at check
  have u7 : ¬ (G (192*k+192) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u8 : ¬ (G (144*k+144) = 0) := by
    intro bad
    have check := v19
    simp [bad] at check
  have u9 : (G (48*k+45) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v20
    simp [bad] at check
  have u10 : ¬ (G (192*k+180) = 0) := by
    intro bad
    have check := v10
    simp [u9, bad] at check
  have u11 : (G (192*k+182) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v12
    simp [u10, bad] at check
  have u12 : ¬ (G (192*k+184) = 0) := by
    intro bad
    have check := v13
    simp [u11, bad] at check
  have u13 : (G (64*k+62) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v14
    simp [u6, u12, bad] at check
  have u14 : ¬ (G (64*k+64) = 0) := by
    intro bad
    have check := v11
    simp [u13, bad] at check
  have u15 : (G (48*k+48) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v17
    simp [u7, u1, u14, bad] at check
  have u16 : ¬ (G (48*k+46) = 0) := by
    intro bad
    have check := v3
    simp [u15, bad] at check
  have u17 : (G (48*k+44) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v2
    simp [u16, bad] at check
  have u18 : ¬ (G (144*k+132) = 0) := by
    intro bad
    have check := v1
    simp [u17, bad] at check
  have u19 : (G (144*k+134) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v4
    simp [u18, bad] at check
  have u20 : ¬ (G (144*k+136) = 0) := by
    intro bad
    have check := v5
    simp [u19, bad] at check
  have check := v6
  simp [u4, u20, u16] at check

def Track576 (n : Nat) := n%576 ≠ 516 ∧ n%576 ≠ 518
private theorem refineNine (m x y : Nat) (hg : Track576 m) : tr m x 9 = tr m y 9 := by
  by_cases h : TrackOK m
  · exact nine m x y h
  unfold TrackOK at h
  unfold Track576 at hg
  let k := m/576
  have decomp : m=576*k+m%576 := by dsimp [k]; omega
  by_cases e36 : m%576=36
  · rw [e36] at decomp; rw [decomp]; exact nine_36 k x y
  by_cases e38 : m%576=38
  · rw [e38] at decomp; rw [decomp]; exact nine_38 k x y
  by_cases e84 : m%576=84
  · rw [e84] at decomp; rw [decomp]; exact nine_84 k x y
  by_cases e86 : m%576=86
  · rw [e86] at decomp; rw [decomp]; exact nine_86 k x y
  by_cases e132 : m%576=132
  · rw [e132] at decomp; rw [decomp]; exact nine_132 k x y
  by_cases e134 : m%576=134
  · rw [e134] at decomp; rw [decomp]; exact nine_134 k x y
  by_cases e180 : m%576=180
  · rw [e180] at decomp; rw [decomp]; exact nine_180 k x y
  by_cases e182 : m%576=182
  · rw [e182] at decomp; rw [decomp]; exact nine_182 k x y
  by_cases e228 : m%576=228
  · rw [e228] at decomp; rw [decomp]; exact nine_228 k x y
  by_cases e230 : m%576=230
  · rw [e230] at decomp; rw [decomp]; exact nine_230 k x y
  by_cases e276 : m%576=276
  · rw [e276] at decomp; rw [decomp]; exact nine_276 k x y
  by_cases e278 : m%576=278
  · rw [e278] at decomp; rw [decomp]; exact nine_278 k x y
  by_cases e324 : m%576=324
  · rw [e324] at decomp; rw [decomp]; exact nine_324 k x y
  by_cases e326 : m%576=326
  · rw [e326] at decomp; rw [decomp]; exact nine_326 k x y
  by_cases e372 : m%576=372
  · rw [e372] at decomp; rw [decomp]; exact nine_372 k x y
  by_cases e374 : m%576=374
  · rw [e374] at decomp; rw [decomp]; exact nine_374 k x y
  by_cases e420 : m%576=420
  · rw [e420] at decomp; rw [decomp]; exact nine_420 k x y
  by_cases e422 : m%576=422
  · rw [e422] at decomp; rw [decomp]; exact nine_422 k x y
  by_cases e468 : m%576=468
  · rw [e468] at decomp; rw [decomp]; exact nine_468 k x y
  by_cases e470 : m%576=470
  · rw [e470] at decomp; rw [decomp]; exact nine_470 k x y
  by_cases e564 : m%576=564
  · rw [e564] at decomp; rw [decomp]; exact nine_564 k x y
  by_cases e566 : m%576=566
  · rw [e566] at decomp; rw [decomp]; exact nine_566 k x y
  have eqmod : m%48 = (m%576)%48 := by omega
  omega
theorem refinedRecover (n x y t : Nat) (h : Track576 n ∧ Track576 (n+1)) (ht : 18≤t) : guess n x y t = G (n+t) := by
  unfold guess; split <;> rename_i he
  · have e := persists (refineNine n x (G n) h.1) (t/2) (by omega)
    rw [e,true_seed]; congr 1; omega
  · have e := persists (refineNine (n+1) y (G (n+1)) h.2) (t/2) (by omega)
    rw [e,true_seed]; congr 1; omega



def Good576 (n : Nat) := n%576 < 515 ∨ 518 < n%576
theorem goodTracks (n : Nat) : Good576 n ↔ Track576 n ∧ Track576 (n+1) := by
  unfold Good576 Track576
  omega
theorem refinedSharp : On Good576 18 ∧ ∀ c, c<18 → ¬ On Good576 c := by
  constructor
  · intro n x y u v hn _ _ _ _ t ht
    rw [refinedRecover n x y t ((goodTracks n).mp hn) ht,refinedRecover n u v t ((goodTracks n).mp hn) ht]
  · intro c hc h
    have bad := h 3 0 0 0 1 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) 17 (by omega)
    rw [witness.1,witness.2] at bad
    contradiction
theorem refinedRemaining : Uniform 18 ↔ On (fun n => 515 ≤ n%576 ∧ n%576 ≤ 518) 18 := by
  constructor
  · intro h n x y u v _
    exact h n x y u v
  · intro h n x y u v
    by_cases hr : Good576 n
    · exact refinedSharp.1 n x y u v hr
    · unfold Good576 at hr
      exact h n x y u v (by omega)
private theorem f_144_122 (k : Nat) : F (144*k+122) ↔ (False) := by
  have h4 : (144*k+122)%4 ≠ 0 := by omega
  have h3 : (144*k+122)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_144_126 (k : Nat) : F (144*k+126) ↔ (G (48*k+42) = 0 ∨ False) := by
  have h4 : (144*k+126)%4 ≠ 0 := by omega
  have h3 : (144*k+126)%3 = 0 := by omega
  have q3 : (144*k+126)/3 = (48*k+42) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_144_130 (k : Nat) : F (144*k+130) ↔ (False) := by
  have h4 : (144*k+130)%4 ≠ 0 := by omega
  have h3 : (144*k+130)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem f_192_176 (k : Nat) : F (192*k+176) ↔ (G (48*k+44) = 0 ∨ False) := by
  have h4 : (192*k+176)%4 = 0 := by omega
  have q4 : (192*k+176)/4 = (48*k+44) := by omega
  have h3 : (192*k+176)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_520 (k : Nat) : F (576*k+520) ↔ (G (144*k+130) = 0 ∨ False) := by
  have h4 : (576*k+520)%4 = 0 := by omega
  have q4 : (576*k+520)/4 = (144*k+130) := by omega
  have h3 : (576*k+520)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_522 (k : Nat) : F (576*k+522) ↔ (G (192*k+174) = 0 ∨ False) := by
  have h4 : (576*k+522)%4 ≠ 0 := by omega
  have h3 : (576*k+522)%3 = 0 := by omega
  have q3 : (576*k+522)/3 = (192*k+174) := by omega
  simp [ff,h4,h3,q3,or_comm]

private theorem f_576_524 (k : Nat) : F (576*k+524) ↔ (G (144*k+131) = 0 ∨ False) := by
  have h4 : (576*k+524)%4 = 0 := by omega
  have q4 : (576*k+524)/4 = (144*k+131) := by omega
  have h3 : (576*k+524)%3 ≠ 0 := by omega
  simp [ff,h4,h3,q4,or_comm]

private theorem f_576_528 (k : Nat) : F (576*k+528) ↔ (G (192*k+176) = 0 ∨ G (144*k+132) = 0 ∨ False) := by
  have h4 : (576*k+528)%4 = 0 := by omega
  have q4 : (576*k+528)/4 = (144*k+132) := by omega
  have h3 : (576*k+528)%3 = 0 := by omega
  have q3 : (576*k+528)/3 = (192*k+176) := by omega
  simp [ff,h4,h3,q4,q3,or_comm]

private theorem f_576_530 (k : Nat) : F (576*k+530) ↔ (False) := by
  have h4 : (576*k+530)%4 ≠ 0 := by omega
  have h3 : (576*k+530)%3 ≠ 0 := by omega
  simp [ff,h4,h3,or_comm]

private theorem noChain (k : Nat)
    (d520 : F (576*k+520) → F (576*k+522))
    (d522 : F (576*k+522) → F (576*k+524))
    (d528 : F (576*k+528) → F (576*k+530))
    : False := by
  have v0 := d520
  rw [f_576_520, f_576_522] at v0
  have v1 := odd_zero (36*k+29) (by omega)
  have e1 : (36*k+29)%4 = 1 := by omega
  rw [e1] at v1
  have q2 : (144*k+116)-2 = (144*k+114) := by omega
  have v2 := zr (144*k+116) (by omega)
  rw [q2, f_144_116] at v2
  have q3 : (144*k+118)-2 = (144*k+116) := by omega
  have v3 := zr (144*k+118) (by omega)
  rw [q3, f_144_118] at v3
  have q4 : (144*k+120)-2 = (144*k+118) := by omega
  have v4 := zr (144*k+120) (by omega)
  rw [q4] at v4
  have q5 : (144*k+122)-2 = (144*k+120) := by omega
  have v5 := zr (144*k+122) (by omega)
  rw [q5, f_144_122] at v5
  have q6 : (144*k+124)-2 = (144*k+122) := by omega
  have v6 := zr (144*k+124) (by omega)
  rw [q6] at v6
  have q7 : (144*k+126)-2 = (144*k+124) := by omega
  have v7 := zr (144*k+126) (by omega)
  rw [q7, f_144_126] at v7
  have q8 : (48*k+44)-2 = (48*k+42) := by omega
  have v8 := zr (48*k+44) (by omega)
  rw [q8] at v8
  have q9 : (144*k+128)-2 = (144*k+126) := by omega
  have v9 := zr (144*k+128) (by omega)
  rw [q9] at v9
  have q10 : (144*k+130)-2 = (144*k+128) := by omega
  have v10 := zr (144*k+130) (by omega)
  rw [q10, f_144_130] at v10
  have v11 := odd_zero (144*k+131) (by omega)
  have e11 : (144*k+131)%4 = 3 := by omega
  rw [e11] at v11
  have v12 := d522
  rw [f_576_522, f_576_524] at v12
  have q13 : (192*k+176)-2 = (192*k+174) := by omega
  have v13 := zr (192*k+176) (by omega)
  rw [q13, f_192_176] at v13
  have v14 := d528
  rw [f_576_528, f_576_530] at v14
  have u0 : (G (36*k+29) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v1
    simp [bad] at check
  have u1 : ¬ (G (144*k+116) = 0) := by
    intro bad
    have check := v2
    simp [u0, bad] at check
  have u2 : (G (144*k+118) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v3
    simp [u1, bad] at check
  have u3 : ¬ (G (144*k+120) = 0) := by
    intro bad
    have check := v4
    simp [u2, bad] at check
  have u4 : (G (144*k+122) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v5
    simp [u3, bad] at check
  have u5 : ¬ (G (144*k+124) = 0) := by
    intro bad
    have check := v6
    simp [u4, bad] at check
  have u6 : ¬ (G (144*k+131) = 0) := by
    intro bad
    have check := v11
    simp [bad] at check
  have u7 : ¬ (G (192*k+174) = 0) := by
    intro bad
    have check := v12
    simp [u6, bad] at check
  have u8 : ¬ (G (144*k+130) = 0) := by
    intro bad
    have check := v0
    simp [u7, bad] at check
  have u9 : (G (144*k+128) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v10
    simp [u8, bad] at check
  have u10 : ¬ (G (144*k+126) = 0) := by
    intro bad
    have check := v9
    simp [u9, bad] at check
  have u11 : (G (48*k+42) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v7
    simp [u10, u5, bad] at check
  have u12 : ¬ (G (48*k+44) = 0) := by
    intro bad
    have check := v8
    simp [u11, bad] at check
  have u13 : (G (192*k+176) = 0) := by
    apply Classical.byContradiction
    intro bad
    have check := v13
    simp [u7, u12, bad] at check
  have check := v14
  simp [u13] at check
private theorem final_516 (k x y : Nat) : tr (576*k+516) x 9 = tr (576*k+516) y 9 := by
  apply Classical.byContradiction
  intro neq
  apply noChain k
  · exact nd9 neq 2 (by decide) (by decide)
  · exact nd9 neq 3 (by decide) (by decide)
  · exact nd9 neq 6 (by decide) (by decide)
private theorem final_518 (k x y : Nat) : tr (576*k+518) x 9 = tr (576*k+518) y 9 := by
  apply Classical.byContradiction
  intro neq
  apply noChain k
  · exact nd9 neq 1 (by decide) (by decide)
  · exact nd9 neq 2 (by decide) (by decide)
  · exact nd9 neq 5 (by decide) (by decide)

theorem nineAll (m x y : Nat) : tr m x 9 = tr m y 9 := by
  by_cases h : Track576 m
  · exact refineNine m x y h
  unfold Track576 at h
  have split : m%576=516 ∨ m%576=518 := by omega
  obtain a|a := split
  · have eq : m=576*(m/576)+516 := by omega
    simpa only [← eq] using final_516 (m/576) x y
  · have eq : m=576*(m/576)+518 := by omega
    simpa only [← eq] using final_518 (m/576) x y
theorem recover18 (n x y t : Nat) (ht : 18≤t) : guess n x y t = G (n+t) := by
  unfold guess; split <;> rename_i he
  · have e := persists (nineAll n x (G n)) (t/2) (by omega)
    rw [e,true_seed]; congr 1; omega
  · have e := persists (nineAll (n+1) y (G (n+1))) (t/2) (by omega)
    rw [e,true_seed]; congr 1; omega


theorem sharp18 : Uniform 18 ∧ ∀ c, c<18 → ¬Uniform c := by
  refine ⟨?_, bounds.2⟩
  intro n x y u v _ _ _ _ t ht
  rw [recover18 n x y t ht, recover18 n u v t ht]

#print axioms nineAll
#print axioms recover18
#print axioms sharp18
#print axioms witness
end StrideTwo34
