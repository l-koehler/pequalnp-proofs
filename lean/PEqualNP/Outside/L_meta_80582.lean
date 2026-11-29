import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80582
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.and, [12, 10]⟩,
  ⟨.or, [12, 3]⟩,
  ⟨.or, [14, 4]⟩,
  ⟨.or, [15, 5]⟩,
  ⟨.and, [16, 9]⟩,
  ⟨.or, [12, 5]⟩,
  ⟨.and, [18, 6]⟩,
  ⟨.or, [0, 3]⟩,
  ⟨.or, [20, 4]⟩,
  ⟨.and, [21, 8]⟩,
  ⟨.or, [20, 5]⟩,
  ⟨.and, [23, 7]⟩,
  ⟨.or, [3, 4]⟩,
  ⟨.or, [25, 5]⟩,
  ⟨.and, [26, 11]⟩,
  ⟨.or, [13, 17]⟩,
  ⟨.or, [28, 19]⟩,
  ⟨.or, [29, 22]⟩,
  ⟨.or, [30, 24]⟩,
  ⟨.or, [31, 27]⟩], 32⟩

lemma mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_80582

open PEqualNP.Outside.L_meta_80582 in
theorem PEqualNP.Outside.L_meta_80582 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46921156191 (6 * i.val + j.val)) C) := by
  exact ⟨witness, mono, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
