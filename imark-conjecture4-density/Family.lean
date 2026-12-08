import Game
namespace Density
def Family (d : Nat) := 4 ≤ d ∧ d%2=0 ∧ d%3≠0

private theorem evenMul {d : Nat} (hd : Family d) (k : Nat) : (d*k)%2=0 := by
  rw [Nat.mul_mod,hd.2.1]; simp

private theorem offOdd {d n : Nat} (hd : Family d) (odd : n%2=1) : n%d≠0 := by
  intro e
  have z := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hd.2.1) (Nat.dvd_of_mod_eq_zero e))
  omega

private theorem early {d : Nat} (hd : Family d) : G d 1=0 ∧ G d 2=0 ∧ G d 6=0 := by
  obtain ⟨big,ev,three⟩ := hd
  have low (k : Nat) (h : k<3) : G d k=0 := by
    unfold G update; rw [if_neg (by omega),Nat.mod_eq_of_lt (show k<d by omega)]
    split <;> omega
  have a : G d 3=1 := by
    rw [recur _ _ (by omega) (by decide),Nat.mod_eq_of_lt (show 3<d by omega)]
    simp [single, low 0 (by decide)]
  have b : 6%d≠0 := by
    by_cases h : 6<d
    · rw [Nat.mod_eq_of_lt h]; decide
    · have e : d=4 := by omega
      subst d; decide
  refine ⟨low 1 (by decide),low 2 (by decide),?_⟩
  rw [recur _ _ (by omega) (by decide),if_neg b]
  change single (G d 3)=0
  simp [single,a]

private theorem startAt {d k : Nat} (hd : Family d) (hk : 3≤d*k) (zero : G d k=0) :
    G d (d*k) ≠ 0 := by
  rw [recur _ _ (by have := hd.1; omega) hk,Nat.mul_mod_right,if_pos rfl,
      Nat.mul_div_cancel_left _ (by have := hd.1; omega),zero]
  simp [pair]; split <;> decide

private theorem propagate {d m : Nat} (hd : Family d) (even : m%2=0) (start : G d m≠0)
    (j : Nat) : G d (m+3*j)=0 ↔ (m+3*j)%2=1 := by
  induction j with
  | zero => simpa [even] using start
  | succ j ih =>
    have sub : m+3*(j+1)-3=m+3*j := by omega
    rw [recur _ _ (by have := hd.1; omega) (by omega),sub]
    by_cases odd : (m+3*(j+1))%2=1
    · have nz : G d (m+3*j)≠0 := by omega
      simp [offOdd hd odd,single,nz,odd]
    · have z : G d (m+3*j)=0 := ih.mpr (by omega)
      simp only [z,odd,iff_false]; split <;> simp [pair,single] <;> split <;> decide

theorem familyParity (d n : Nat) (hd : Family d) (hn : 6*d ≤ n) : G d n=0 ↔ n%2=1 := by
  have ⟨a,b,c⟩ := early hd
  have big := hd.1
  have sync (k : Nat) (low : 3≤d*k) (high : d*k≤n) (rem : (d*k)%3=n%3) (zero : G d k=0) :
      G d n=0 ↔ n%2=1 := by
    have eq : d*k+3*((n-d*k)/3)=n := by omega
    simpa only [eq] using propagate hd (evenMul hd k) (startAt hd low zero) ((n-d*k)/3)
  have nz := hd.2.2
  by_cases h : (d*1)%3=n%3
  · exact sync 1 (by omega) (by omega) h a
  by_cases h' : (d*2)%3=n%3
  · exact sync 2 (by omega) (by omega) h' b
  have e : d%3=1 ∨ d%3=2 := by omega
  rcases e with e|e <;> simp [Nat.mul_mod d 2 3, e] at h h' <;> exact sync 6 (by omega) (by omega) (by omega) c

theorem orbitResidue {d seed n : Nat} (hd : Family d) (hs : seed%2=0)
    (h : Orbit d seed n) : n=seed ∨ (n/d)%2=1 := by
  have ev {x : Nat} (o : Orbit d seed x) : x%2=0 := by
    cases o with
    | start => exact hs
    | step => exact evenMul hd _
  cases h with
  | start => exact Or.inl rfl
  | step h =>
    right
    rw [Nat.mul_div_cancel_left _ (by have := hd.1; omega)]
    have := ev h; omega

theorem progression (d t : Nat) (hd : Family d) (ht : 7≤t) :
    G d (d*(d*t+2))=2 ∧ ¬Listed d (d*(d*t+2)) := by
  let k := d*t+2
  have big := hd.1
  have dt := Nat.mul_le_mul_left d ht
  have high : 6*d+3≤k := by dsimp [k]; omega
  have even : k%2=0 := by have := evenMul hd t; dsimp [k]; omega
  have off : k%d≠0 := by dsimp [k]; rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (show 2<d by omega)]; decide
  have first : G d k=1 := by
    have zero := (familyParity d (k-3) hd (by omega)).mpr (by omega)
    rw [recur _ _ (by omega) (by omega),if_neg off,zero]; rfl
  have dk := Nat.mul_le_mul_right k (show 1≤d by omega)
  have high' : 6*d+3 ≤ d*k := by omega
  have zero := (familyParity d (d*k-3) hd (by omega)).mpr (by have := evenMul hd k; omega)
  change G d (d*k)=2 ∧ ¬Listed d (d*k)
  constructor
  · rw [recur _ _ (by omega) (by omega),Nat.mul_mod_right,if_pos rfl,
        Nat.mul_div_cancel_left _ (by omega),zero,first]; rfl
  · intro h
    have no (s : Nat) (hs : s≤6*d) (ev : s%2=0) (o : Orbit d s (d*k)) : False := by
      have e := orbitResidue hd ev o
      rw [Nat.mul_div_cancel_left _ (by omega)] at e
      omega
    rcases h with e|o|o|o
    · omega
    · exact no _ (by omega) (by omega) o
    · exact no _ (by omega) hd.2.1 o
    · exact no _ (by omega) (by omega) o
#print axioms familyParity
#print axioms progression
end Density
