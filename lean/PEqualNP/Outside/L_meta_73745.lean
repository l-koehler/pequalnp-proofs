import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73745
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
  ⟨.or, [2, 3]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [7, 9]⟩,
  ⟨.or, [1, 13]⟩,
  ⟨.or, [4, 8]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.and, [14, 15]⟩,
  ⟨.or, [11, 17]⟩,
  ⟨.or, [16, 18]⟩], 19⟩

lemma mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_73745

open PEqualNP.Outside.L_meta_73745 in
theorem PEqualNP.Outside.L_meta_73745 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624483 (5 * i.val + j.val)) C) := by
  exact ⟨witness, mono, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
