import Std

namespace Leaper

abbrev Board := Nat → Nat → Nat

/-- Translate on and above the diagonal, as in Chakrawar's (A). -/
def Above (g : Board) (p r : Nat) : Prop :=
  ∀ x y, x ≤ y → g (x+p) (y+r) = g x y

/-- Diagonal period in the upper half of the band, as in (B). -/
def Band (g : Board) (p r : Nat) : Prop :=
  ∀ x y, p ≤ x → x ≤ y → y < x+(r-p) →
    g (x+(p+r)) (y+(p+r)) = g x y

def Symmetric (g : Board) : Prop := ∀ x y, g y x = g x y

/-- Extend (B) to one more band width using (A). -/
theorem periodAboveDoubleBand {g : Board} {p r : Nat}
    (hpr : p < r) (hA : Above g p r) (hB : Band g p r)
    {x y : Nat} (hx : 2*p ≤ x) (hxy : x ≤ y) (hband : y < x+2*(r-p)) :
    g (x+(p+r)) (y+(p+r)) = g x y := by
  by_cases h : y < x+(r-p)
  · exact hB x y (by omega) hxy h
  · have hsub : x-p ≤ y-r := by omega
    have hsubBand : y-r < x-p+(r-p) := by omega
    have hB' := hB (x-p) (y-r) (by omega) hsub hsubBand
    have h1 := hA (x-p) (y-r) hsub
    have h2 := hA (x-p+(p+r)) (y-r+(p+r)) (by omega)
    rw [show x-p+p = x by omega, show y-r+r = y by omega] at h1
    rw [show x-p+(p+r)+p = x+(p+r) by omega,
      show y-r+(p+r)+r = y+(p+r) by omega] at h2
    exact h2.trans (hB'.trans h1.symm)

/-- The extension also holds in the mirror band. -/
theorem periodDoubleBand {g : Board} {p r : Nat}
    (hpr : p < r) (hS : Symmetric g) (hA : Above g p r) (hB : Band g p r)
    {x y : Nat} (hx : 2*p ≤ x) (hy : 2*p ≤ y)
    (h1 : y < x+2*(r-p)) (h2 : x < y+2*(r-p)) :
    g (x+(p+r)) (y+(p+r)) = g x y := by
  by_cases h : x ≤ y
  · exact periodAboveDoubleBand hpr hA hB hx h h1
  · exact (hS (y+(p+r)) (x+(p+r))).trans
      ((periodAboveDoubleBand hpr hA hB hy (by omega) h2).trans (hS x y))

/-- The four exceptional local patterns are exactly those in Conjecture 2. -/
def localPrediction (z u v s : Nat) : Nat :=
  if z = 1 ∧ v = 0 ∧ ((u = 2 ∧ s = 3) ∨ (u = 3 ∧ s = 2)) then 3
  else if z = 3 ∧ u = 0 ∧ ((v = 1 ∧ s = 2) ∨ (v = 2 ∧ s = 1)) then 1
  else z

def ruleAt (g : Board) (a b p r x y : Nat) : Prop :=
  g (x+p) (y+r) =
    localPrediction (g x y) (g (x-a) (y-b)) (g (x-b) (y-a))
      (g (x-(a+b)) (y-(a+b)))

/-- Every entry used in the local rule has period `p+r` above the explicit cutoff. -/
theorem ruleAt_period {g : Board} {a b p r x y : Nat}
    (hab : a ≤ b) (hw : b-a < r-p)
    (hS : Symmetric g) (hA : Above g p r) (hB : Band g p r)
    (hy : 2*p+(a+b) ≤ y) (hd : y < x) (hb : x ≤ y+(r-p)) :
    ruleAt g a b p r (x+(p+r)) (y+(p+r)) ↔ ruleAt g a b p r x y := by
  have hpr : p < r := by omega
  have h (dx dy : Nat) (hdx : dx ≤ a+b) (hdy : dy ≤ a+b)
      (hm1 : dx ≤ dy+(b-a)) (hm2 : dy ≤ dx+(b-a)) :
      g (x+(p+r)-dx) (y+(p+r)-dy) = g (x-dx) (y-dy) := by
    rw [show x+(p+r)-dx = x-dx+(p+r) by omega,
      show y+(p+r)-dy = y-dy+(p+r) by omega]
    exact periodDoubleBand hpr hS hA hB (by omega) (by omega) (by omega) (by omega)
  have ht : g (x+(p+r)+p) (y+(p+r)+r) = g (x+p) (y+r) := by
    rw [show x+(p+r)+p = x+p+(p+r) by omega,
      show y+(p+r)+r = y+r+(p+r) by omega]
    exact periodAboveDoubleBand hpr hA hB (by omega) (by omega) (by omega)
  unfold ruleAt
  rw [ht, h a b (by omega) (by omega) (by omega) (by omega),
    h b a (by omega) (by omega) (by omega) (by omega),
    h (a+b) (a+b) (by omega) (by omega) (by omega) (by omega)]
  have hz := h 0 0 (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.sub_zero] at hz
  rw [hz]

/-- Conditional finite-window reduction of the local rule. The entire strip
    beyond any cutoff R at least 2*p+a+b is controlled by one period. -/
theorem finiteStrip_iff {g : Board} {a b p r R : Nat}
    (hab : a ≤ b) (hw : b-a < r-p)
    (hS : Symmetric g) (hA : Above g p r) (hB : Band g p r)
    (hR : 2*p+(a+b) ≤ R) :
    (∀ x y, R ≤ y → y < x → x ≤ y+(r-p) → ruleAt g a b p r x y) ↔
    (∀ x y, R ≤ y → y < R+(p+r) → y < x → x ≤ y+(r-p) →
      ruleAt g a b p r x y) := by
  constructor
  · intro h x y hy _ hxy hx
    exact h x y hy hxy hx
  · intro h x y
    induction y using Nat.strongRecOn generalizing x with
    | ind y ih =>
      intro hy hxy hx
      by_cases ht : y < R+(p+r)
      · exact h x y hy ht hxy hx
      · have h1 : 2*p+(a+b) ≤ y-(p+r) := by omega
        have h2 : y-(p+r) < x-(p+r) := by omega
        have h3 : x-(p+r) ≤ y-(p+r)+(r-p) := by omega
        have hp := (ruleAt_period hab hw hS hA hB h1 h2 h3).2
          (ih (y-(p+r)) (by omega) (x-(p+r)) (by omega) h2 h3)
        rwa [show x-(p+r)+(p+r) = x by omega,
          show y-(p+r)+(p+r) = y by omega] at hp

#print axioms finiteStrip_iff
end Leaper
