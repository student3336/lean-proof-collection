import Std
namespace Density
def single (a : Nat) := if a = 0 then 1 else 0
def pair (a b : Nat) :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

def update (d : Nat) (f : Nat → Nat) (m : Nat) :=
  if 3 ≤ m then
    if m % d = 0 then pair (f (m-3)) (f (m/d)) else single (f (m-3))
  else if 0 < m ∧ m % d = 0 then single (f (m/d)) else 0

def val (xs : Array Nat) (m : Nat) := xs[m]?.getD 0
def tab (d : Nat) : Nat → Array Nat
  | 0 => #[]
  | n+1 => let xs := tab d n; xs.push (update d (val xs) n)
def G (d m : Nat) := update d (val (tab d m)) m
theorem sizeTab (d m : Nat) : (tab d m).size = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tab, ih]
theorem lookup (d m i : Nat) (h : i<m) : val (tab d m) i = G d i := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : i=m
    · subst i
      change (((tab d m).push (G d m))[m]?).getD 0 = G d m
      rw [Array.getElem?_push, if_pos (sizeTab d m).symm]; rfl
    · simpa [val,tab,Array.getElem?_push,sizeTab,e] using ih (by omega)
theorem recur (d m : Nat) (hd : 1 < d) (hm : 3 ≤ m) :
    G d m = (if m % d = 0 then pair (G d (m-3)) (G d (m/d)) else single (G d (m-3))) := by
  change update d (val (tab d m)) m = _
  simp only [update, if_pos hm]
  rw [lookup d m (m-3) (by omega),lookup d m (m/d) (Nat.div_lt_self (by omega) hd)]

def hit (d n : Nat) := if G d n = 2 then 1 else 0
def count (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count d n + hit d n
theorem count_le (d n : Nat) : count d n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => simp only [count,hit]; split <;> omega
theorem interval (d n k : Nat) : count d n ≤ count d (n+k) ∧ count d (n+k) ≤ count d n+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    change count d n ≤ count d (n+k) + hit d (n+k) ∧ count d (n+k) + hit d (n+k) ≤ _
    unfold hit; split <;> omega

inductive Orbit (d seed : Nat) : Nat → Prop where
  | start : Orbit d seed seed
  | step {n} : Orbit d seed n → Orbit d seed (d*(n+3))

def Listed (d n : Nat) : Prop :=
  n=3*d ∨ Orbit d (6*d) n ∨ Orbit d d n ∨ Orbit d (2*d) n

open Classical in
noncomputable def violations (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => violations d n + (if G d n = 2 ∧ ¬ Listed d n then 1 else 0)
end Density
