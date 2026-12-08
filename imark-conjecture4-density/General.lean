import Family
namespace Density

abbrev cutoff (d : Nat) := 6*d+3
private theorem nonmult {d n : Nat} (hd : Family d) (hn : 3≤n) (off : n%d≠0) :
    hit d n=0 := by
  rw [hit,recur d n (by have := hd.1; omega) hn,if_neg off]
  unfold single; split <;> decide

theorem familyBlock (d n : Nat) (hd : Family d) (hn : cutoff d ≤ n) :
    count d (d*(n+1)) = count d (d*n) + hit d (d*n) := by
  have big := hd.1
  have dn := Nat.mul_le_mul_right n (show 1≤d by omega)
  have aux (k : Nat) (hk : k<d) : count d (d*n+1+k) = count d (d*n+1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have off : (d*n+1+k)%d ≠ 0 := by
        rw [Nat.add_assoc,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]; omega
      change count d (d*n+1+k) + hit d (d*n+1+k) = _
      rw [nonmult hd (by unfold cutoff at hn; omega) off,ih (by omega),Nat.add_zero]
  rw [Nat.mul_add,Nat.mul_one,show d*n+d=d*n+1+(d-1) by omega]
  exact aux _ (by omega)

theorem familyComplement (d n : Nat) (hd : Family d) (hn : cutoff d ≤ n) :
    hit d (d*n) + hit d n = (if n%2=0 then 1 else 0) := by
  have big := hd.1
  have dn := Nat.mul_le_mul_right n (show 1≤d by omega)
  unfold cutoff at hn
  have even : (d*n)%2=0 := by rw [Nat.mul_mod,hd.2.1]; simp
  have z : G d (d*n-3)=0 := (familyParity d _ hd (by omega)).mpr (by omega)
  have lim : G d n ≤ 2 := by
    rw [recur _ _ (by omega) (by omega)]; unfold pair single
    repeat' split <;> try omega
  simp only [hit,recur d (d*n) (by omega) (by omega),Nat.mul_mod_right,if_true,
      Nat.mul_div_cancel_left _ (show 0<d by omega),z]
  have par := familyParity d n hd (by omega)
  have cases : G d n=0 ∨ G d n=1 ∨ G d n=2 := by omega
  rcases cases with h|h|h <;> by_cases e : n%2=0 <;> simp [h,e,pair] <;> omega

-- Keep the finite initial correction in the identity.
theorem familyScaling (d n : Nat) (hd : Family d) (hn : cutoff d ≤ n) :
    count d (d*n) + count d n + (cutoff d+1)/2 =
      (n+1)/2 + count d (d*cutoff d) + count d (cutoff d) := by
  induction n with
  | zero => unfold cutoff at hn; omega
  | succ n ih =>
    by_cases h : cutoff d ≤ n
    · have prev := ih h
      have extra := familyComplement d n hd h
      rw [familyBlock d n hd h,show count d (n+1)=count d n+hit d n from rfl]
      split at extra <;> omega
    · have eq : n+1=cutoff d := by omega
      rw [eq]; omega

def gap (a b : Nat) := (a-b)+(b-a)
abbrev denom (d : Nat) := (d+1)*2
def deviation (d n : Nat) := gap (denom d * count d n) n

private theorem rearrange (d a b : Nat) : (d+1)*(2*(a+b)) = denom d*a+denom d*b := by
  simp [denom,Nat.mul_add,Nat.mul_assoc]

theorem contracts (d : Nat) (hd : Family d) : ∃ C, ∀ n, cutoff d ≤ n/d →
    deviation d n ≤ deviation d (n/d) + C := by
  let B := 2*(count d (d*cutoff d) + count d (cutoff d) + cutoff d + d + 2)
  refine ⟨(d+1)*B+d, ?_⟩
  intro n hn
  let q := n/d
  have eq := familyScaling d q hd hn
  have big := hd.1
  have rem := Nat.mod_lt n (show 0<d by omega)
  have back : d*q + n%d=n := by simpa [q,Nat.add_comm] using Nat.mod_add_div n d
  have bounds := interval d (d*q) (n%d)
  rw [back] at bounds
  have up : 2*(count d n+count d q) ≤ q+B := by dsimp [B]; omega
  have down : q ≤ 2*(count d n+count d q)+B := by dsimp [B]; omega
  have high := Nat.mul_le_mul_left (d+1) up
  have low := Nat.mul_le_mul_left (d+1) down
  rw [rearrange,Nat.mul_add,Nat.add_mul,Nat.one_mul] at high
  rw [Nat.mul_add,rearrange,Nat.add_mul,Nat.one_mul] at low
  change gap (denom d * count d n) n ≤ gap (denom d * count d q) q + _
  unfold gap
  omega

def HasDensity (a : Nat → Nat) (L : Nat) : Prop :=
  ∀ p : Nat, ∃ N : Nat, ∀ n ≥ N, p * gap (L*a n) n ≤ n

theorem allFrequencies (d : Nat) (hd : Family d) : HasDensity (count d) (denom d) := by
  obtain ⟨C,step⟩ := contracts d hd
  have big := hd.1
  have budget (p : Nat) : ∃ K, ∀ n, p*deviation d n ≤ n+K := by
    let M := d*cutoff d + 2*(p*C)+1
    refine ⟨p*((denom d+1)*M), ?_⟩
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n ≤ M
      · have mono := Nat.mul_le_mul_left (denom d) (Nat.le_trans (count_le d n) small)
        have bound : deviation d n ≤ (denom d+1)*M := by
          unfold deviation gap; rw [Nat.add_mul,Nat.one_mul]; omega
        have := Nat.mul_le_mul_left p bound
        omega
      · have elig : cutoff d ≤ n/d := (Nat.le_div_iff_mul_le (by omega)).mpr
          (by rw [Nat.mul_comm]; dsimp [M] at small; omega)
        have less := Nat.div_lt_self (show 0<n by omega) (show 1<d by omega)
        have prev := ih _ less
        have inc := Nat.mul_le_mul_left p (step n elig)
        rw [Nat.mul_add] at inc
        have twice := Nat.mul_le_mul_right (n/d) (show 2≤d by omega)
        have back := Nat.mod_add_div n d
        dsimp [M] at small; omega
  intro p
  obtain ⟨K,all⟩ := budget (2*p)
  refine ⟨K,?_⟩
  intro n hn
  have h := all n
  rw [Nat.mul_assoc] at h
  change p*deviation d n ≤ n
  omega
end Density
