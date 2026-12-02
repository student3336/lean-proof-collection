import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace Erdos302LayerTwo

/-- The positive-integer reciprocal relation with denominators cleared. -/
def ClearFree (A : Nat → Bool) : Prop :=
  ∀ ⦃a b c : Nat⦄, 0 < a → 0 < b → 0 < c →
    a ≠ b → a ≠ c → b ≠ c → A a = true → A b = true → A c = true →
    a * (b + c) ≠ b * c

def HasAllOdds (A : Nat → Bool) : Prop := ∀ n, n % 2 = 1 → A n = true

def Supported (A : Nat → Bool) : Prop :=
  ∀ n, A n = true → n % 2 = 1 ∨ n % 8 = 4

def countFrom (A : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countFrom A start k + (A (start + k)).toNat

theorem split_count (A : Nat → Bool) (start len tail : Nat) :
    countFrom A start (len + tail) =
      countFrom A start len + countFrom A (start + len) tail := by
  induction tail with
  | zero => simp [countFrom]
  | succ t ih =>
    rw [Nat.add_succ]
    change countFrom A start (len+t) + (A (start+(len+t))).toNat =
      countFrom A start len + (countFrom A (start+len) t + (A (start+len+t)).toNat)
    rw [ih]
    simp only [Nat.add_assoc]

theorem count_le_length (A : Nat → Bool) (start len : Nat) :
    countFrom A start len ≤ len := by
  induction len with
  | zero => simp [countFrom]
  | succ n ih =>
    have h : (A (start+n)).toNat ≤ 1 := by cases A (start+n) <;> decide
    simp only [countFrom]
    omega

theorem forced_pair (A : Nat → Bool) (odds : HasAllOdds A) (free : ClearFree A)
    (u : Nat) (hu : u % 2 = 1) :
    ¬ (A (4 * u) = true ∧ A (4 * (u+4)) = true) := by
  intro h
  have hpos : 0 < u := by omega
  have hbOdd : (u * (u + 4)) % 2 = 1 := by
    rw [Nat.mul_mod, hu, Nat.add_mod, hu]
  have haEven : (4*u) % 2 = 0 := by omega
  have hcEven : (4*(u+4)) % 2 = 0 := by omega
  have hab : 4*u ≠ u*(u+4) := by intro e; rw [e] at haEven; omega
  have hbc : u*(u+4) ≠ 4*(u+4) := by intro e; rw [e] at hbOdd; omega
  apply free (a := 4*u) (b := u*(u+4)) (c := 4*(u+4))
    (by omega) (Nat.mul_pos hpos (by omega)) (by omega) hab (by omega) hbc
    h.1 (odds _ hbOdd) h.2
  ring

private theorem pair_count (x y : Bool) (h : ¬ (x = true ∧ y = true)) :
    x.toNat + y.toNat ≤ 1 := by
  cases x <;> cases y <;> simp_all

private theorem bit_bound (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

theorem upper_block (A : Nat → Bool) (odds : HasAllOdds A) (supp : Supported A)
    (free : ClearFree A) (t : Nat) : countFrom A (32*t) 32 ≤ 18 := by
  have p := forced_pair A odds free (8*t+1) (by omega)
  have q := forced_pair A odds free (8*t+3) (by omega)
  have p' : ¬ (A (32*t+4) = true ∧ A (32*t+20) = true) := by
    simpa only [show 4*(8*t+1) = 32*t+4 by omega,
      show 4*(8*t+1+4) = 32*t+20 by omega] using p
  have q' : ¬ (A (32*t+12) = true ∧ A (32*t+28) = true) := by
    simpa only [show 4*(8*t+3) = 32*t+12 by omega,
      show 4*(8*t+3+4) = 32*t+28 by omega] using q
  have hp := pair_count _ _ p'
  have hq := pair_count _ _ q'
  have hzero (i : Nat) (he : i % 2 = 0) (hf : i % 8 ≠ 4) :
      A (32*t+i) = false := by
    cases h : A (32*t+i)
    · rfl
    · have hh := supp _ h
      omega
  have z0 := hzero 0 (by decide) (by decide)
  have o1 := bit_bound (A (32*t+1))
  have z2 := hzero 2 (by decide) (by decide)
  have o3 := bit_bound (A (32*t+3))
  have o5 := bit_bound (A (32*t+5))
  have z6 := hzero 6 (by decide) (by decide)
  have o7 := bit_bound (A (32*t+7))
  have z8 := hzero 8 (by decide) (by decide)
  have o9 := bit_bound (A (32*t+9))
  have z10 := hzero 10 (by decide) (by decide)
  have o11 := bit_bound (A (32*t+11))
  have o13 := bit_bound (A (32*t+13))
  have z14 := hzero 14 (by decide) (by decide)
  have o15 := bit_bound (A (32*t+15))
  have z16 := hzero 16 (by decide) (by decide)
  have o17 := bit_bound (A (32*t+17))
  have z18 := hzero 18 (by decide) (by decide)
  have o19 := bit_bound (A (32*t+19))
  have o21 := bit_bound (A (32*t+21))
  have z22 := hzero 22 (by decide) (by decide)
  have o23 := bit_bound (A (32*t+23))
  have z24 := hzero 24 (by decide) (by decide)
  have o25 := bit_bound (A (32*t+25))
  have z26 := hzero 26 (by decide) (by decide)
  have o27 := bit_bound (A (32*t+27))
  have o29 := bit_bound (A (32*t+29))
  have z30 := hzero 30 (by decide) (by decide)
  have o31 := bit_bound (A (32*t+31))
  have zz0 : A (32*t) = false := by simpa using z0
  clear p q p' q' hzero
  simp only [countFrom, zz0, z0, z2, z6, z8, z10, z14, z16, z18, z22, z24, z26, z30, Bool.toNat_false, Nat.zero_add, Nat.add_zero]
  omega

def extremizer (n : Nat) : Bool :=
  (n % 2 == 1) || (n % 32 == 4) || (n % 32 == 28)

private theorem finite_congruence :
    ∀ a b c : Fin 32, extremizer a.val = true →
      extremizer b.val = true → extremizer c.val = true →
      (a.val * (b.val + c.val)) % 32 ≠ (b.val * c.val) % 32 := by
  decide

theorem extremizer_odds : HasAllOdds extremizer := by
  intro n h
  simp [extremizer, h]

theorem extremizer_supported : Supported extremizer := by
  intro n h
  simp [extremizer] at h
  omega

private theorem extremizer_reduce (n : Nat) : extremizer (n % 32) = extremizer n := by
  have h : n % 32 % 2 = n % 2 := by omega
  simp [extremizer, h]

theorem extremizer_free : ClearFree extremizer := by
  intro a b c _ _ _ _ _ _ ha hb hc h
  let ra : Fin 32 := ⟨a % 32, Nat.mod_lt _ (by decide)⟩
  let rb : Fin 32 := ⟨b % 32, Nat.mod_lt _ (by decide)⟩
  let rc : Fin 32 := ⟨c % 32, Nat.mod_lt _ (by decide)⟩
  have hm := finite_congruence ra rb rc
    (by simpa only [ra, extremizer_reduce] using ha)
    (by simpa only [rb, extremizer_reduce] using hb)
    (by simpa only [rc, extremizer_reduce] using hc)
  apply hm
  change ((a%32) * (b%32+c%32))%32 = (b%32*(c%32))%32
  rw [Nat.mod_mul_mod, ← Nat.mul_mod_mod a (b%32+c%32) 32,
    ← Nat.add_mod, Nat.mul_mod_mod, h, Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem extremizer_block (t : Nat) : countFrom extremizer (32*t) 32 = 18 := by
  have shift (i : Nat) : extremizer (32*t+i) = extremizer i := by
    have h2 : (32*t+i)%2 = i%2 := by omega
    have h32 : (32*t+i)%32 = i%32 := by omega
    simp only [extremizer, h2, h32]
  simp only [countFrom, shift]
  decide

theorem upper_aligned (A : Nat → Bool) (odds : HasAllOdds A) (supp : Supported A)
    (free : ClearFree A) (t : Nat) : countFrom A 0 (32*t) ≤ 18*t := by
  induction t with
  | zero => simp [countFrom]
  | succ t ih =>
    rw [Nat.mul_succ, split_count, Nat.zero_add]
    have h := upper_block A odds supp free t
    omega

theorem extremizer_aligned (t : Nat) : countFrom extremizer 0 (32*t) = 18*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ, split_count, Nat.zero_add, ih, extremizer_block, Nat.mul_succ]

theorem uniform_upper (A : Nat → Bool) (odds : HasAllOdds A) (supp : Supported A)
    (free : ClearFree A) (N : Nat) :
    countFrom A 0 N ≤ 18*(N/32) + N%32 := by
  have hN : N = 32*(N/32) + N%32 := by omega
  have h := upper_aligned A odds supp free (N/32)
  have hr := count_le_length A (32*(N/32)) (N%32)
  conv_lhs => rw [hN, split_count, Nat.zero_add]
  omega

def RationalFree (A : Nat → Bool) : Prop :=
  ∀ ⦃a b c : Nat⦄, 0 < a → 0 < b → 0 < c →
    a ≠ b → a ≠ c → b ≠ c → A a = true → A b = true → A c = true →
    (1 : ℚ)/(a : ℚ) ≠ 1/(b : ℚ) + 1/(c : ℚ)

theorem rational_relation {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((1 : ℚ)/(a : ℚ) = 1/(b : ℚ) + 1/(c : ℚ)) ↔ a * (b+c) = b*c := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc
  have hh : ((a : ℚ)*((b : ℚ)+(c : ℚ)) = (b : ℚ)*(c : ℚ)) ↔ a*(b+c)=b*c := by
    exact_mod_cast Iff.rfl
  rw [← hh]
  constructor
  · intro he
    field_simp [ha', hb', hc'] at he
    linear_combination -he
  · intro he
    field_simp [ha', hb', hc']
    linear_combination -he

theorem clearFree_iff (A : Nat → Bool) : ClearFree A ↔ RationalFree A := by
  constructor
  · intro h a b c ha hb hc hab hac hbc hA hB hC he
    exact h ha hb hc hab hac hbc hA hB hC ((rational_relation ha hb hc).mp he)
  · intro h a b c ha hb hc hab hac hbc hA hB hC he
    exact h ha hb hc hab hac hbc hA hB hC ((rational_relation ha hb hc).mpr he)

theorem rational_upper (A : Nat → Bool) (odds : HasAllOdds A) (supp : Supported A)
    (free : RationalFree A) (N : Nat) :
    countFrom A 0 N ≤ 18*(N/32) + N%32 :=
  uniform_upper A odds supp ((clearFree_iff A).mpr free) N

/-- The bound is sharp: one fixed set attains 18 per block of 32. -/
theorem rational_sharp :
    ∃ A : Nat → Bool, HasAllOdds A ∧ Supported A ∧ RationalFree A ∧
      ∀ t, countFrom A 0 (32*t) = 18*t :=
  ⟨extremizer, extremizer_odds, extremizer_supported,
    (clearFree_iff extremizer).mp extremizer_free, extremizer_aligned⟩

/-- A uniform integer inequality giving upper density at most 9/16. -/
theorem rational_scaled_upper (A : Nat → Bool) (odds : HasAllOdds A) (supp : Supported A)
    (free : RationalFree A) (N : Nat) :
    16 * countFrom A 0 N ≤ 9*N + 7*(N%32) := by
  have h := rational_upper A odds supp free N
  omega

/-- The same fixed extremizer attains density 9/16 with bounded discrepancy. -/
theorem extremizer_sandwich (N : Nat) :
    9*N ≤ 16 * countFrom extremizer 0 N + 9*(N%32) ∧
    16 * countFrom extremizer 0 N ≤ 9*N + 7*(N%32) := by
  refine ⟨?_, rational_scaled_upper _ extremizer_odds extremizer_supported
    ((clearFree_iff _).mp extremizer_free) N⟩
  have hN : N = 32*(N/32) + N%32 := by omega
  have h : countFrom extremizer 0 N =
      18*(N/32) + countFrom extremizer (32*(N/32)) (N%32) := by
    conv_lhs => rw [hN, split_count, Nat.zero_add, extremizer_aligned]
  rw [h]
  omega

#print axioms rational_upper
#print axioms rational_sharp
#print axioms rational_scaled_upper
#print axioms extremizer_sandwich

end Erdos302LayerTwo
