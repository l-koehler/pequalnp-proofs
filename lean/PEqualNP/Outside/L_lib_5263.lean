import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5263

theorem cert (S : Finset (Fin 6 → Bool)) (c : (Fin 6 → Bool) → ZMod 4) (x : Fin 6 → Bool)
    (a : ZMod 4) (w : Fin 6 → ZMod 4)
    (hs : (∑ p ∈ S, c p) = 1)
    (hk : ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then (1 : ZMod 4) else 0))
    (hv : ∀ p ∈ S, a + ∑ k : Fin 6, w k * (if p k then (1 : ZMod 4) else 0) = 0) :
    a + ∑ k : Fin 6, w k * (if x k then (1 : ZMod 4) else 0) = 0 := by
  have e : a + ∑ k : Fin 6, w k * (if x k then (1 : ZMod 4) else 0)
      = ∑ p ∈ S, c p * (a + ∑ k : Fin 6, w k * (if p k then (1 : ZMod 4) else 0)) := by
    simp_rw [← hk, Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e]
  exact Finset.sum_eq_zero (fun p hp => by rw [hv p hp, mul_zero])

theorem main (S : Finset (Fin 6 → Bool)) (a1 a2 : ZMod 4) (w1 w2 : Fin 6 → ZMod 4)
    (h1 : ∀ p ∈ S, a1 + ∑ k : Fin 6, w1 k * (if p k then (1 : ZMod 4) else 0) = 0)
    (h2 : ∀ p ∈ S, a2 + ∑ k : Fin 6, w2 k * (if p k then (1 : ZMod 4) else 0) = 0)
    (hc : ∀ x : Fin 6 → Bool, x ∈ S ∨ a1 + ∑ k : Fin 6, w1 k * (if x k then (1 : ZMod 4) else 0) ≠ 0
      ∨ a2 + ∑ k : Fin 6, w2 k * (if x k then (1 : ZMod 4) else 0) ≠ 0)
    (x : Fin 6 → Bool) :
    x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧
      ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then (1 : ZMod 4) else 0) := by
  constructor
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_ite_eq' S x (fun _ => (1 : ZMod 4))]
      simp [hx]
    · intro k
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' S x (fun p => if p k then (1 : ZMod 4) else 0)]
      simp [hx]
  · rintro ⟨c, hs, hk⟩
    rcases hc x with h | h | h
    · exact h
    · exact absurd (cert S c x a1 w1 hs hk h1) h
    · exact absurd (cert S c x a2 w2 hs hk h2) h

end PEqualNP.Outside.L_lib_5263

theorem PEqualNP.Outside.L_lib_5263 : (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  dsimp only
  refine ⟨0, 3, by decide, ?_⟩
  intro flag
  cases flag
  · apply PEqualNP.Outside.L_lib_5263.main _ 1 0 ![3, 1, 1, 1, 3, 1] ![0, 1, 1, 0, 3, 3]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      revert p
      decide +kernel
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      revert p
      decide +kernel
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      decide +kernel
  · apply PEqualNP.Outside.L_lib_5263.main _ 2 0 ![1, 3, 3, 1, 3, 1] ![0, 1, 1, 0, 3, 3]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      revert p
      decide +kernel
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      revert p
      decide +kernel
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      decide +kernel
