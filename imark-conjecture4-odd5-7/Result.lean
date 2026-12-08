import Evaluation
namespace OddFive
open Density

private theorem only (n : Nat) (h : G 5 n=2) : n=15 ∨ Orbit 5 30 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have start : 15≤n := by
      by_cases small : n<15
      · have low : ∀ i : Fin 15, G 5 i.val ≠ 2 := by decide
        exact False.elim (low ⟨n,small⟩ h)
      · omega
    have divides : n%5=0 := by
      by_cases e : n%5=0
      · exact e
      rw [recur _ _ (by decide) (by omega),if_neg e] at h
      unfold single at h; split at h <;> omega
    let m := n/5-3
    have eq : 5*(m+3)=n := by dsimp [m]; omega
    have facts := (descend m).mp (eq.symm ▸ h)
    rcases facts with z|three|⟨not15,prev⟩
    · left; omega
    · right; have e : n=30 := by omega
      rw [e]; exact Orbit.start
    · have earlier := ih m (by omega) prev
      rcases earlier with e|o
      · contradiction
      · right; rw [←eq]; exact Orbit.step o

private theorem orbitTwo {n : Nat} (o : Orbit 5 30 n) : 30≤n ∧ G 5 n=2 := by
  induction o with
  | start => exact ⟨by decide,(descend 3).mpr (Or.inr (Or.inl rfl))⟩
  | step _ ih =>
    refine ⟨by omega,(descend _).mpr (Or.inr (Or.inr ⟨by omega,ih.2⟩))⟩

theorem exactPositions (n : Nat) : G 5 n=2 ↔ n=15 ∨ Orbit 5 30 n := by
  refine ⟨only n,?_⟩
  rintro (rfl|o)
  · exact (descend 0).mpr (Or.inl rfl)
  · exact (orbitTwo o).2

theorem conjectureFourFive (n : Nat) (h : G 5 n=2) : Listed 5 n := by
  rcases (exactPositions n).mp h with first|orb
  · exact Or.inl first
  · exact Or.inr (Or.inl orb)
#print axioms localGame
#print axioms localTwo
#print axioms computed
#print axioms descend
#print axioms exactPositions
#print axioms conjectureFourFive
end OddFive
