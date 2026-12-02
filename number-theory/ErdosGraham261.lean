import Std
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ErdosGraham261

def period : Nat := 539805420
def modulus : Nat := 926387382415495

-- Base 2, least-significant bit first.
def value : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * value bs

def powBits (m : Nat) : List Bool → Nat
  | [] => 1 % m
  | b :: bs =>
    let x := powBits m bs
    ((if b then 2 else 1) * ((x * x) % m)) % m

theorem powBits_correct (m : Nat) (bs : List Bool) :
    powBits m bs = (2 ^ value bs) % m := by
  induction bs with
  | nil => simp [powBits, value]
  | cons b bs ih =>
    have hex : (2 : Nat) ^ (2 * value bs) = 2 ^ value bs * 2 ^ value bs := by
      rw [Nat.two_mul, Nat.pow_add]
    cases b <;> simp [powBits, value, ih, hex, Nat.pow_add]

private def periodBits : List Bool :=
  [false, false, true, true, false, true, true, true, false, true,
  true, false, false, false, true, true, false, false, true, true,
  false, true, false, false, false, false, false, false, false, true]

theorem period_certificate : 2 ^ period % modulus = 1 := by
  have h : value periodBits = period := by decide
  rw [← h, ← powBits_correct]
  decide

theorem progression_mod (t : Nat) : 2 ^ (period * t) % modulus = 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.mul_succ, Nat.pow_add 2 (period * t) period]
    calc
      (2 ^ (period * t) * 2 ^ period) % modulus =
          ((2 ^ (period * t) % modulus) * (2 ^ period % modulus)) % modulus :=
        Nat.mul_mod _ _ _
      _ = (1 * 1) % modulus := congrArg₂ (fun a b : Nat => a * b % modulus) ih period_certificate
      _ = 1 := by decide

theorem power_growth (g : Nat) : g + 1 ≤ 2 ^ g := by
  induction g with
  | zero => decide
  | succ g ih => rw [Nat.pow_succ]; omega

-- Clear the common denominator 2^(n+L) of the selected summands.
def weighted (n : Nat) : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then (n + 1) * 2 ^ bs.length else 0) + weighted (n + 1) bs

def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

theorem prefix_weight (n m : Nat) (bs : List Bool) :
    weighted n (List.replicate m true ++ bs) + (n + m + 2) * 2 ^ bs.length =
    (n + 2) * 2 ^ (m + bs.length) + weighted (n + m) bs := by
  induction m generalizing n with
  | zero => simp [Nat.add_comm]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, weighted, ↓reduceIte,
      List.length_append, List.length_replicate]
    rw [show n + (m + 1) = n + 1 + m by omega]
    rw [Nat.add_assoc ((n + 1) * 2 ^ (m + bs.length))]
    rw [ih]
    rw [show m + 1 + bs.length = (m + bs.length) + 1 by omega, Nat.pow_succ]
    simp only [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    rw [Nat.mul_comm (2 ^ (m + bs.length)) 2] at *
    simp only [Nat.mul_left_comm n 2, Nat.mul_assoc] at *
    omega

theorem prefix_count (m : Nat) (bs : List Bool) :
    countTrue (List.replicate m true ++ bs) = m + countTrue bs := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, countTrue, ih]; omega

-- Every pattern uses a fixed tail and starts with a growing consecutive block.
def pattern (m0 g : Nat) (bs : List Bool) := List.replicate (m0 + g) true ++ bs

-- Cancel the consecutive block from the target equality.
theorem glue {n m A B C : Nat} {bs : List Bool}
    (hB : A + B = 2 ^ bs.length)
    (hW : weighted (n + m) bs = A * (n + m) + C)
    (h : B * (n + m) + 2 ^ (bs.length + 1) = 2 ^ (m + bs.length + 1) + C) :
    weighted n (List.replicate m true ++ bs) =
      n * 2 ^ (List.replicate m true ++ bs).length := by
  have h0 := prefix_weight n m bs
  rw [hW] at h0
  rw [Nat.pow_succ, Nat.pow_succ] at h
  have hb := congrArg (fun x : Nat => x * (n + m)) hB
  simp only [Nat.add_mul] at hb
  rw [Nat.mul_comm (2 ^ bs.length)] at hb
  simp only [List.length_append, List.length_replicate]
  simp only [Nat.add_mul, Nat.mul_comm 2] at h0 hb
  omega


/-- An increasing list of offsets of size k, encoded by its selection mask.
The equation is the original rational equation multiplied by 2^(n+mask.length). -/
def HasSolution (k n : Nat) : Prop :=
  0 < n ∧ ∃ bs : List Bool, countTrue bs = k ∧ weighted n bs = n * 2 ^ bs.length

private theorem lift_pattern {g s m0 n0 A B C E K : Nat} (bs : List Bool)
    (hx : 2 ^ g = 1 + modulus * s)
    (hm : m0 + countTrue bs = 10)
    (hp : 0 < n0)
    (hK : modulus ≤ K)
    (hB : A + B = 2 ^ bs.length)
    (hW : ∀ y, weighted y bs = A * y + C)
    (hE : 2 ^ (m0 + bs.length + 1) = E)
    (hbase : B * (n0 + m0) + 2 ^ (bs.length + 1) = E + C)
    (hcoef : B * K = E * modulus) :
    HasSolution (10 + g) (n0 + K * s - g) := by
  have hpg := power_growth g
  have hmul := Nat.mul_le_mul_right s hK
  have hpos : 0 < n0 + K * s - g := by omega
  let n := n0 + K * s - g
  let m := m0 + g
  have hy : n + m = n0 + m0 + K * s := by dsimp [n, m]; omega
  refine ⟨hpos, pattern m0 g bs, ?_, ?_⟩
  · dsimp [pattern]
    rw [prefix_count]
    omega
  · change weighted n (List.replicate m true ++ bs) = n * 2 ^ (List.replicate m true ++ bs).length
    apply glue hB (hW (n + m))
    rw [hy, show m + bs.length + 1 = (m0 + bs.length + 1) + g by dsimp [m]; omega,
      Nat.pow_add 2 (m0 + bs.length + 1) g, hE, hx]
    simp only [Nat.mul_add, ← Nat.mul_assoc, hcoef, Nat.mul_one]
    simp only [Nat.mul_add] at hbase
    omega


set_option maxRecDepth 4096 in
/-- For every natural parameter t there are seven pairwise distinct positive n
    admitting this same number of summands. -/
theorem seven_solutions (t : Nat) :
    ∃ ns : List Nat, ns.length = 7 ∧ ns.Pairwise (· < ·) ∧
      ∀ n ∈ ns, HasSolution (10 + period * t) n := by
  let g := period * t
  let s := 2 ^ g / modulus
  have hx : 2 ^ g = 1 + modulus * s := by
    change 2 ^ (period * t) = 1 + modulus * (2 ^ (period * t) / modulus)
    rw [← progression_mod t, Nat.mod_add_div]
  have hg : g ≤ modulus * s := by
    have hp := power_growth g
    omega

  let n0 := 116 + 113268140846981120 * s - g
  have cut0 : g ≤ 116 + 113268140846981120 * s := by unfold modulus at hg; omega
  have sol0 : HasSolution (10 + g) n0 := by
    exact lift_pattern (m0 := 5) (n0 := 116) (A := 61) (B := 67) (C := 171)
      (E := 8192) (K := 113268140846981120) [false, true, true, true, true, false, true] hx
      (by decide) (by decide) (by decide) (by decide)
      (fun y => by simp only [weighted, List.length_cons, List.length_nil, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero, Nat.zero_add]; omega)
      (by decide) (by decide) (by decide)

  let n1 := 125 + 123085095781007360 * s - g
  have cut1 : g ≤ 125 + 123085095781007360 * s := by unfold modulus at hg; omega
  have sol1 : HasSolution (10 + g) n1 := by
    exact lift_pattern (m0 := 6) (n0 := 125) (A := 75) (B := 1973) (C := 415)
      (E := 262144) (K := 123085095781007360) [false, false, false, false, true, false, false, true, false, true, true] hx
      (by decide) (by decide) (by decide) (by decide)
      (fun y => by simp only [weighted, List.length_cons, List.length_nil, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero, Nat.zero_add]; omega)
      (by decide) (by decide) (by decide)

  let n2 := 198 + 190617656182046720 * s - g
  have cut2 : g ≤ 198 + 190617656182046720 * s := by unfold modulus at hg; omega
  have sol2 : HasSolution (10 + g) n2 := by
    exact lift_pattern (m0 := 6) (n0 := 198) (A := 387) (B := 637) (C := 924)
      (E := 131072) (K := 190617656182046720) [false, true, true, false, false, false, false, false, true, true] hx
      (by decide) (by decide) (by decide) (by decide)
      (fun y => by simp only [weighted, List.length_cons, List.length_nil, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero, Nat.zero_add]; omega)
      (by decide) (by decide) (by decide)

  let n3 := 199 + 191519632473128960 * s - g
  have cut3 : g ≤ 199 + 191519632473128960 * s := by unfold modulus at hg; omega
  have sol3 : HasSolution (10 + g) n3 := by
    exact lift_pattern (m0 := 6) (n0 := 199) (A := 195) (B := 317) (C := 473)
      (E := 65536) (K := 191519632473128960) [false, true, true, false, false, false, false, true, true] hx
      (by decide) (by decide) (by decide) (by decide)
      (fun y => by simp only [weighted, List.length_cons, List.length_nil, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero, Nat.zero_add]; omega)
      (by decide) (by decide) (by decide)

  let n4 := 200 + 192430185400893440 * s - g
  have cut4 : g ≤ 200 + 192430185400893440 * s := by unfold modulus at hg; omega
  have sol4 : HasSolution (10 + g) n4 := by
    exact lift_pattern (m0 := 6) (n0 := 200) (A := 393) (B := 631) (C := 962)
      (E := 131072) (K := 192430185400893440) [false, true, true, false, false, false, true, false, false, true] hx
      (by decide) (by decide) (by decide) (by decide)
      (fun y => by simp only [weighted, List.length_cons, List.length_nil, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero, Nat.zero_add]; omega)
      (by decide) (by decide) (by decide)

  let n5 := 586 + 551924759036198912 * s - g
  have cut5 : g ≤ 586 + 551924759036198912 * s := by unfold modulus at hg; omega
  have sol5 : HasSolution (10 + g) n5 := by
    exact lift_pattern (m0 := 8) (n0 := 586) (A := 9) (B := 55) (C := 30)
      (E := 32768) (K := 551924759036198912) [false, false, true, false, false, true] hx
      (by decide) (by decide) (by decide) (by decide)
      (fun y => by simp only [weighted, List.length_cons, List.length_nil, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero, Nat.zero_add]; omega)
      (by decide) (by decide) (by decide)

  let n6 := 2036 + 1897241359186933760 * s - g
  have cut6 : g ≤ 2036 + 1897241359186933760 * s := by unfold modulus at hg; omega
  have sol6 : HasSolution (10 + g) n6 := by
    exact lift_pattern (m0 := 10) (n0 := 2036) (A := 0) (B := 1) (C := 0)
      (E := 2048) (K := 1897241359186933760) [] hx
      (by decide) (by decide) (by decide) (by decide)
      (fun y => by simp only [weighted, List.length_cons, List.length_nil, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero, Nat.zero_add]; omega)
      (by decide) (by decide) (by decide)

  refine ⟨[n0, n1, n2, n3, n4, n5, n6], rfl, ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
      and_true, forall_eq_or_imp, forall_eq, false_implies, implies_true]
    simp only [n0, n1, n2, n3, n4, n5, n6]
    omega
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h | h | h | h <;> subst n <;> assumption

/-- An unbounded set of term counts with at least seven solutions. -/
theorem arbitrarily_large_counts (M : Nat) :
    ∃ k : Nat, M < k ∧ ∃ ns : List Nat, ns.length = 7 ∧ ns.Pairwise (· < ·) ∧
      ∀ n ∈ ns, HasSolution k n := by
  refine ⟨10 + period * M, ?_, seven_solutions M⟩
  unfold period
  omega

#print axioms arbitrarily_large_counts


/-- Convert a selection mask back to the actual increasing list of indices. -/
def indices (n : Nat) : List Bool → List Nat
  | [] => []
  | b :: bs => if b then (n + 1) :: indices (n + 1) bs else indices (n + 1) bs

theorem indices_gt (n : Nat) (bs : List Bool) :
    ∀ a ∈ indices n bs, n < a := by
  induction bs generalizing n with
  | nil => simp [indices]
  | cons b bs ih =>
    cases b <;> simp only [indices, ↓reduceIte, Bool.false_eq_true]
    · intro a ha
      have h := ih (n+1) a ha
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · have h := ih (n+1) a ha
        omega

theorem indices_sorted (n : Nat) (bs : List Bool) :
    (indices n bs).Pairwise (· < ·) := by
  induction bs generalizing n with
  | nil => simp [indices]
  | cons b bs ih =>
    cases b
    · simpa [indices] using ih (n+1)
    · simpa [indices, List.pairwise_cons] using
        And.intro (indices_gt (n+1) bs) (ih (n+1))

theorem indices_count (n : Nat) (bs : List Bool) :
    (indices n bs).length = countTrue bs := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [indices, countTrue, ih, Nat.add_comm]

def term (a : Nat) : ℚ := (a : ℚ) / (2 : ℚ)^a

theorem rational_sum (n : Nat) (bs : List Bool) :
    ((indices n bs).map term).sum = (weighted n bs : ℚ) / (2 : ℚ)^(n + bs.length) := by
  induction bs generalizing n with
  | nil => simp [indices, weighted]
  | cons b bs ih =>
    have hlen : n + (b :: bs).length = n + 1 + bs.length := by simp; omega
    have nz (a : Nat) : (2 : ℚ)^a ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hlen]
    cases b
    · simpa [indices, weighted] using ih (n+1)
    · simp only [indices, weighted, ↓reduceIte, List.map_cons, List.sum_cons, ih,
        Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      unfold term
      rw [pow_add (2 : ℚ) (n + 1) bs.length]
      field_simp [nz]
      ring

/-- The result as a rational-number equation, rather than a cleared denominator. -/
def RationalSolution (k n : Nat) : Prop :=
  0 < n ∧ ∃ aa : List Nat, aa.length = k ∧ aa.Pairwise (· < ·) ∧
    (∀ a ∈ aa, n < a) ∧ ((aa.map term).sum = term n)

theorem toRationalSolution {k n : Nat} (h : HasSolution k n) :
    RationalSolution k n := by
  obtain ⟨hp, bs, hc, hw⟩ := h
  refine ⟨hp, indices n bs, (indices_count n bs).trans hc, indices_sorted n bs,
    indices_gt n bs, ?_⟩
  have nz (a : Nat) : (2 : ℚ)^a ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [rational_sum, hw, term, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_add (2 : ℚ) n bs.length]
  field_simp [nz]
  ring

/-- Seven distinct positive n for every k = 10 + period * t, with t arbitrary. -/
theorem rational_seven_solutions (t : Nat) :
    ∃ ns : List Nat, ns.length = 7 ∧ ns.Pairwise (· < ·) ∧
      ∀ n ∈ ns, RationalSolution (10 + period * t) n := by
  obtain ⟨ns, hlen, hord, hs⟩ := seven_solutions t
  exact ⟨ns, hlen, hord, fun n hn => toRationalSolution (hs n hn)⟩

/-- For every bound M there is a term count larger than M with seven solutions. -/
theorem rational_arbitrarily_large_counts (M : Nat) :
    ∃ k : Nat, M < k ∧ ∃ ns : List Nat, ns.length = 7 ∧ ns.Pairwise (· < ·) ∧
      ∀ n ∈ ns, RationalSolution k n := by
  obtain ⟨k, hk, ns, hlen, hord, hs⟩ := arbitrarily_large_counts M
  exact ⟨k, hk, ns, hlen, hord, fun n hn => toRationalSolution (hs n hn)⟩

#print axioms rational_seven_solutions
#print axioms rational_arbitrarily_large_counts

end ErdosGraham261
