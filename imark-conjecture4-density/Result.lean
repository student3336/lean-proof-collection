import General
namespace Density

abbrev threshold (d : Nat) := d*cutoff d

theorem familyOutside (d n : Nat) (hd : Family d) (hn : threshold d ≤ n) (two : G d n=2) :
    ¬ Listed d n := by
  have big := hd.1
  have large := Nat.mul_le_mul_right (cutoff d) (show 1≤d by omega)
  have start : 6*d+3 ≤ n := by change 1*(6*d+3)≤threshold d at large; omega
  have mult : n%d=0 := by
    by_cases h : n%d=0
    · exact h
    rw [recur d n (by omega) (by omega),if_neg h] at two
    unfold single at two; split at two <;> omega
  have back : d*(n/d)=n := by have := Nat.mod_add_div n d; omega
  have enough : cutoff d ≤ n/d :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
  have cmp := familyComplement d (n/d) hd enough
  rw [back,show hit d n=1 by simp [hit,two]] at cmp
  have even : (n/d)%2=0 := by split at cmp <;> omega
  have exclude (s : Nat) (hs : s≤6*d) (ev : s%2=0) (o : Orbit d s n) : False := by
    have := orbitResidue hd ev o
    omega
  intro listed
  rcases listed with h|h|h|h
  · omega
  · exact exclude _ (by omega) (by omega) h
  · exact exclude _ (by omega) hd.2.1 h
  · exact exclude _ (by omega) (by omega) h

private theorem fewer (d n : Nat) : violations d n ≤ count d n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [violations,show count d (n+1)=count d n+hit d n from rfl]; unfold hit
    split <;> split <;> simp_all <;> omega

theorem tailsAgree (d n : Nat) (hd : Family d) (hn : threshold d ≤ n) :
    violations d n + count d (threshold d) = count d n + violations d (threshold d) := by
  induction n with
  | zero => have : threshold d=0 := by omega
            rw [this,Nat.add_comm]
  | succ n ih =>
    by_cases h : threshold d ≤ n
    · have prev := ih h
      rw [violations,show count d (n+1)=count d n+hit d n from rfl]
      unfold hit
      by_cases two : G d n=2
      · simp only [two, familyOutside d n hd h two, not_false_eq_true,and_self,if_true]; omega
      · simp only [two,false_and,if_false]; omega
    · have eq : n+1=threshold d := by omega
      rw [eq,Nat.add_comm]

theorem counterexampleDensity (d : Nat) (hd : Family d) : HasDensity (violations d) (denom d) := by
  intro p
  obtain ⟨N,h⟩ := allFrequencies d hd (2*p)
  let K := denom d * threshold d
  refine ⟨N + threshold d + 2*p*K,?_⟩
  intro n hn
  have h' := h n (by omega)
  have tail := tailsAgree d n hd (by omega)
  have c := count_le d (threshold d)
  have mono := Nat.mul_le_mul_left (denom d) (fewer d n)
  have reverse := Nat.mul_le_mul_left (denom d) (show count d n ≤ violations d n + threshold d by omega)
  rw [Nat.mul_add] at reverse
  have delta : gap (denom d*violations d n) n ≤ gap (denom d*count d n) n + K := by
    dsimp [K,gap]; omega
  have mul := Nat.mul_le_mul_left (2*p) delta
  rw [Nat.mul_add] at mul
  simp only [Nat.mul_assoc 2 p] at mul h' hn
  omega

theorem four : HasDensity (violations 4) 10 := counterexampleDensity 4 (by unfold Family; decide)
theorem eight : HasDensity (violations 8) 18 := counterexampleDensity 8 (by unfold Family; decide)
#print axioms familyParity
#print axioms progression
#print axioms familyScaling
#print axioms allFrequencies
#print axioms familyOutside
#print axioms counterexampleDensity
#print axioms four
#print axioms eight
end Density
