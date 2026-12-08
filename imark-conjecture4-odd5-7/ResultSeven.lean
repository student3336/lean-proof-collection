import EvaluationSeven
namespace OddSeven
open Density

private theorem listedStep {m : Nat} (h : Listed 7 m) (ne : m≠21) : Listed 7 (7*(m+3)) := by
  rcases h with e|a|a|a
  · contradiction
  · exact Or.inr (Or.inl (Orbit.step a))
  · exact Or.inr (Or.inr (Or.inl (Orbit.step a)))
  · exact Or.inr (Or.inr (Or.inr (Orbit.step a)))

private theorem necessary (n : Nat) (h : G 7 n=2) : Listed 7 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<21
    · have checked : ∀ i : Fin 21, G 7 i.val=2 → i.val=7 ∨ i.val=14 := by decide
      rcases checked ⟨n,small⟩ h with x|x
      · change n=7 at x; rw [x]; exact Or.inr (Or.inr (Or.inl Orbit.start))
      · change n=14 at x; rw [x]; exact Or.inr (Or.inr (Or.inr Orbit.start))
    have divides : n%7=0 := by
      by_cases e : n%7=0
      · exact e
      rw [recur _ _ (by decide) (by omega),if_neg e] at h
      unfold single at h; split at h <;> omega
    let m := n/7-3
    have eq : 7*(m+3)=n := by dsimp [m]; omega
    have facts := (descend m).mp (eq.symm ▸ h)
    rcases facts with z|three|⟨ne,prev⟩
    · exact Or.inl (by omega)
    · have e : n=42 := by omega
      rw [e]; exact Or.inr (Or.inl Orbit.start)
    · rw [←eq]; exact listedStep (ih m (by omega) prev) ne

private theorem orbitTwo {n s : Nat} (o : Orbit 7 s n) (seed : 7≤s ∧ s≠21 ∧ G 7 s=2) :
    7≤n ∧ n≠21 ∧ G 7 n=2 := by
  induction o with
  | start => exact seed
  | step _ ih => exact ⟨by omega,by omega,(descend _).mpr (Or.inr (Or.inr ⟨ih.2.1,ih.2.2⟩))⟩

theorem exactPositions (n : Nat) : G 7 n=2 ↔ Listed 7 n := by
  refine ⟨necessary n,?_⟩
  rintro (e|a|a|a)
  · rw [e]; exact (descend 0).mpr (Or.inl rfl)
  · exact (orbitTwo a ⟨by decide,by decide,(descend 3).mpr (Or.inr (Or.inl rfl))⟩).2.2
  · exact (orbitTwo a (by decide)).2.2
  · exact (orbitTwo a (by decide)).2.2
#print axioms localGame
#print axioms localTwo
#print axioms computed
#print axioms descend
#print axioms exactPositions
end OddSeven
