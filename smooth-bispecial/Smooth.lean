import Std

namespace SmoothBispecial

abbrev Word := List Nat

def alphabet (w : Word) : Bool := w.all (fun x => x == 1 || x == 2)

def runTail (letter len : Nat) : Word → List Nat
  | [] => [len]
  | x::xs =>
    if x = letter then runTail letter (len+1) xs else len :: runTail x 1 xs

def runs : Word → List Nat
  | [] => []
  | x::xs => runTail x 1 xs

def trim : List Nat → List Nat
  | 1::xs => xs
  | xs => xs

-- Partial finite derivative: any run longer than two makes it undefined.
-- A boundary singleton is removed, but not a boundary doubleton.
def derivative (w : Word) : Option Word :=
  let r := runs w
  if alphabet w && alphabet r then some ((trim (trim r).reverse).reverse) else none

-- First hit of the empty word at exactly h: all preceding words are nonempty.
def exactHeight (w : Word) : Nat → Bool
  | 0 => w.isEmpty
  | h+1 => !w.isEmpty && ((derivative w).map (fun v => exactHeight v h)).getD false

-- Direct finite certificate that a word reaches the empty word.
def smoothWithin (fuel : Nat) (w : Word) : Bool :=
  (List.range (fuel+1)).any (exactHeight w)

def extensions (w : Word) : List Word := [1::w, 2::w, w++[1], w++[2]]

def biextensions (w : Word) : List Word :=
  ([(1,1),(1,2),(2,1),(2,2)] : List (Nat × Nat)).map (fun (a,b) => a::w++[b])

def big : Word :=
  [1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1]

def small : Word :=
  [1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1]

def Smooth (w : Word) : Prop := ∃ h, exactHeight w h = true
def Bispecial (w : Word) : Prop := Smooth w ∧ ∀ u ∈ extensions w, Smooth u

theorem smooth_of_bounded {fuel w} (h : smoothWithin fuel w = true) : Smooth w := by
  rcases List.any_eq_true.mp h with ⟨k, _, hk⟩
  exact ⟨k,hk⟩

theorem big_height : exactHeight big 5 = true := by decide +kernel
theorem small_height : exactHeight small 6 = true := by decide +kernel

theorem big_bispecial : Bispecial big := by
  have h : (extensions big).all (smoothWithin 9) = true := by decide +kernel
  exact ⟨⟨5,big_height⟩,fun _ hu => smooth_of_bounded (List.all_eq_true.mp h _ hu)⟩

theorem small_bispecial : Bispecial small := by
  have h : (extensions small).all (smoothWithin 9) = true := by decide +kernel
  exact ⟨⟨6,small_height⟩,fun _ hu => smooth_of_bounded (List.all_eq_true.mp h _ hu)⟩

-- A certificate that a cascade runs into an undefined derivative
-- before reaching the empty word.
def failsAt (w : Word) : Nat → Bool
  | 0 => !w.isEmpty && (derivative w).isNone
  | k+1 => !w.isEmpty && ((derivative w).map (fun v => failsAt v k)).getD false

theorem failsAt_not_smooth {k w} (hf : failsAt w k = true) : ¬ Smooth w := by
  induction k generalizing w with
  | zero =>
    cases hw : derivative w with
    | some v => simp [failsAt,hw] at hf
    | none =>
      intro ⟨h, he⟩
      cases h <;> simp_all [failsAt,exactHeight]
  | succ k ih =>
    cases hw : derivative w with
    | none => simp [failsAt,hw] at hf
    | some v =>
      simp only [failsAt,hw,Option.map_some,Option.getD_some,Bool.and_eq_true] at hf
      intro ⟨h, he⟩
      cases h with
      | zero => simp_all [exactHeight]
      | succ h =>
        simp only [exactHeight,hw,Option.map_some,Option.getD_some,Bool.and_eq_true] at he
        exact ih hf.2 ⟨h,he.2⟩

def Strong (w : Word) : Prop := Bispecial w ∧ ∀ v ∈ biextensions w, Smooth v

theorem big_strong : Strong big := by
  have h : (biextensions big).all (smoothWithin 10) = true := by decide +kernel
  exact ⟨big_bispecial,fun _ hv => smooth_of_bounded (List.all_eq_true.mp h _ hv)⟩

theorem small_neutral :
    Smooth (1::small++[1]) ∧ Smooth (1::small++[2]) ∧
    Smooth (2::small++[1]) ∧ ¬ Smooth (2::small++[2]) := by
  refine ⟨smooth_of_bounded (fuel := 10) (by decide +kernel),
    smooth_of_bounded (fuel := 10) (by decide +kernel),
    smooth_of_bounded (fuel := 10) (by decide +kernel),
    failsAt_not_smooth (k := 5) (by decide +kernel)⟩

def AllBispecialSeparation : Prop :=
  ∀ (h : Nat) (u v : Word), Bispecial u → Bispecial v →
    exactHeight u h = true → exactHeight v (h+1) = true → u.length ≤ v.length

theorem literal_counterexample :
    Bispecial big ∧ Bispecial small ∧ exactHeight big 5 = true ∧
    exactHeight small 6 = true ∧ big.length = 28 ∧ small.length = 27 :=
  ⟨big_bispecial, small_bispecial, big_height, small_height, by decide, by decide⟩

theorem not_all_bispecial_separation : ¬ AllBispecialSeparation := by
  intro h
  have hle := h 5 big small big_bispecial small_bispecial big_height small_height
  exact (by decide : ¬ (28:Nat) ≤ 27) hle

#print axioms big_strong
#print axioms small_neutral
#print axioms literal_counterexample
#print axioms not_all_bispecial_separation

end SmoothBispecial
