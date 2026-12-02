import Table

namespace IMark323

theorem fs_congr {f g : Nat → Color} {p : Nat}
    (h2 : f (p/2) = g (p/2)) (h3 : f (p/3) = g (p/3)) :
    fs f p = fs g p := by
  unfold fs
  rw [h2, h3]

theorem table_ground (i : Nat) (hi : i ≤ 2190) : table i = G i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases i with _ | _ | _ | p
    · rw [G.eq_1]; decide +kernel
    · rw [G.eq_2]; decide +kernel
    · rw [G.eq_3]; decide +kernel
    · change table (p+3) = G (p+3)
      have hb : p/64 ∈ List.range 35 := List.mem_range.mpr (by omega)
      have hx : p%64 ∈ List.range (min 64 (2188 - 64*(p/64))) :=
        List.mem_range.mpr (by omega)
      have hh := List.all_eq_true.mp (List.all_eq_true.mp valid_all _ hb) _ hx
      rw [show 64*(p/64)+p%64 = p by omega] at hh
      have he : table (p+3) = mex (table p :: fs table (p+3)) := beq_iff_eq.mp hh
      rw [he, ih p (by omega) (by omega),
        fs_congr (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))]
      exact (G_rec p).symm

def tabTrace (n : Nat) (c : Color) : Nat → Color
  | 0 => c
  | t+1 => mex (tabTrace n c t :: fs table (n+3*(t+1)))

theorem tabTrace_eq (n : Nat) (c : Color) (t : Nat) (h : (n+3*t)/2 ≤ 2190) :
    tabTrace n c t = trace n c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tabTrace, trace, ih (by omega),
      fs_congr (table_ground _ h) (table_ground _ (by omega))]

def witnessA : Seed := fun _ => 0
def witnessB : Seed := fun j => if j.val = 2 then 1 else 0

theorem witnessA_valid : Admissible 4357 witnessA := by
  intro j
  exact Nat.zero_le _

theorem witnessB_valid : Admissible 4357 witnessB := by
  intro j
  have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by have := j.isLt; omega
  rcases h with h | h | h <;> simp [witnessB, h, seedBound, divCount]

theorem witness_values :
    guess 4357 witnessA 23 = 1 ∧ guess 4357 witnessB 23 = 3 := by
  change trace 4359 0 7 = 1 ∧ trace 4359 1 7 = 3
  rw [← tabTrace_eq 4359 0 7 (by decide), ← tabTrace_eq 4359 1 7 (by decide)]
  decide +kernel

theorem lower_bound (c : Nat) (hc : c < 24) : ¬ Uniform c := by
  intro hu
  have hh := uniform_persists hu 4357 witnessA witnessB witnessA_valid witnessB_valid 23 (by omega)
  rw [witness_values.1, witness_values.2] at hh
  exact (by decide : (1 : Color) ≠ 3) hh

theorem sharp24 : Uniform 24 ∧ ∀ c < 24, ¬ Uniform c := ⟨convergence, lower_bound⟩

#print axioms witness_values
#print axioms lower_bound
#print axioms sharp24

end IMark323
