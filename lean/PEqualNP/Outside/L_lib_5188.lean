import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5188_aux

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 7 → Bool)) (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 7 → Bool)) : Finset (Fin 7 → Bool) :=
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))

def x0 : Fin 7 → Bool := fun i => decide (i = 0)

def coef : (Fin 7 → Bool) → ZMod 4 := fun p =>
  if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then 1
  else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then 3
  else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 3 then 1
  else 0

theorem mem_hull_iff {k : Nat} {R : Finset (Fin 7 → Bool)} {x : Fin 7 → Bool} :
    x ∈ hull k R ↔ InHull k R x := by
  unfold hull
  simp

theorem inHull_x0 : InHull 4 rel x0 := by
  refine ⟨coef, ?_, ?_⟩ <;> decide +kernel

theorem x0_not_rel : x0 ∉ rel := by
  decide +kernel

theorem key : rel ≠ hull 4 rel := by
  intro h
  have hx : x0 ∈ hull 4 rel := mem_hull_iff.mpr inHull_x0
  rw [← h] at hx
  exact x0_not_rel hx

end PEqualNP.Outside.L_lib_5188_aux

theorem PEqualNP.Outside.L_lib_5188 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  show PEqualNP.Outside.L_lib_5188_aux.rel ≠ PEqualNP.Outside.L_lib_5188_aux.hull 4 PEqualNP.Outside.L_lib_5188_aux.rel
  exact PEqualNP.Outside.L_lib_5188_aux.key
