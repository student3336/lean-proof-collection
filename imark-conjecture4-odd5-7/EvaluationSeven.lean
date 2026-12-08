import AutomatonSeven
namespace OddSeven
open Density

def state (n : Nat) : Q :=
  if h : n=0 then 0 else next (state (n/7)) (digit n)
termination_by n
decreasing_by omega

theorem radix (n : Nat) (r : Digit) : state (7*n+r.val)=next (state n) r := by
  have dr : digit (7*n+r.val)=r := Fin.ext (by dsimp [digit]; omega)
  by_cases z : 7*n+r.val=0
  · have a : n=0 := by omega
    have b : r=0 := Fin.ext (by omega)
    subst n; subst r; rw [show 7*0+(0:Digit).val=0 by decide,state]; decide
  · rw [state,dif_neg z,dr,show (7*n+r.val)/7=n by omega]

theorem capacity (n : Nat) : cap (state n)=min n 22 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · subst n; rw [state]; decide
    · have prev := ih (n/7) (by omega)
      rw [state,dif_neg z,caps,prev]
      dsimp [digit]; omega

attribute [local semireducible] state

theorem adjacent (n : Nat) : ∃ i : I, left i=state n ∧ right i=state (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      refine ⟨0,?_,?_⟩ <;> decide
    let q := n/7
    let r := digit n
    have hq : 7*q+r.val=n := by dsimp [q,r,digit]; omega
    obtain ⟨i,l,u⟩ := ih q (by dsimp [q]; omega)
    obtain ⟨first,last⟩ := edges i r
    refine ⟨jump i r,?_,?_⟩
    · rw [first,l,←radix,hq]
    · rw [last]; split
      · rw [u,←radix]; congr 1; dsimp [digit]; omega
      · rw [l,←radix]; congr 1; dsimp [digit]; omega

theorem window (m : Nat) : ∃ (i : I) (r : Digit), r.val=m%7 ∧
    next (left i) r=state m ∧ shifted i r=state (m+3) ∧ right i=state (m/7+1) := by
  let r := digit m
  obtain ⟨i,l,u⟩ := adjacent (m/7)
  refine ⟨i,r,rfl,?_,?_,u⟩
  · rw [l,←radix]; congr 1; dsimp [r,digit]; omega
  · unfold shifted; split
    · rw [l,←radix]; congr 1; dsimp [r,digit] at *; omega
    · rw [u,←radix]; congr 1; dsimp [r,digit] at *; omega

theorem computed (n : Nat) : G 7 n=out (state n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<3
    · have cases : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases cases with rfl|rfl|rfl <;> decide
    let m := n-3
    have eq : m+3=n := by dsimp [m]; omega
    obtain ⟨i,r,rem,l,u,v⟩ := window m
    have cert := localGame i r
    rw [l,u,v,eq] at cert
    rw [recur _ _ (by decide) (by omega),ih (n-3) (by omega),ih (n/7) (by omega),cert]
    by_cases hit : n%7=0
    · have e : (r.val+3)%7=0 := by omega
      rw [if_pos hit,if_pos e,show m/7+1=n/7 by omega]
    · have e : (r.val+3)%7≠0 := by omega
      rw [if_neg hit,if_neg e]

theorem descend (m : Nat) : G 7 (7*(m+3))=2 ↔
    m=0 ∨ m=3 ∨ (m≠21 ∧ G 7 m=2) := by
  obtain ⟨i,r,_,l,u,_⟩ := window m
  have h := localTwo i r
  rw [u,l,capacity,←computed,←radix] at h
  simp only [Fin.val_zero,Nat.add_zero] at h
  rw [computed  (7*(m+3))]
  omega
end OddSeven
