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

#print axioms bounds
#print axioms recover
#print axioms witness
end StrideTwo34
