import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80508
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
  ⟨.or, [6, 7]⟩,
  ⟨.or, [12, 8]⟩,
  ⟨.or, [13, 9]⟩,
  ⟨.and, [14, 4]⟩,
  ⟨.or, [12, 10]⟩,
  ⟨.and, [16, 3]⟩,
  ⟨.or, [6, 8]⟩,
  ⟨.or, [18, 9]⟩,
  ⟨.and, [19, 1]⟩,
  ⟨.or, [18, 10]⟩,
  ⟨.and, [21, 5]⟩,
  ⟨.or, [7, 10]⟩,
  ⟨.or, [23, 11]⟩,
  ⟨.and, [24, 0]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.and, [26, 2]⟩,
  ⟨.or, [15, 17]⟩,
  ⟨.or, [28, 20]⟩,
  ⟨.or, [29, 22]⟩,
  ⟨.or, [30, 25]⟩,
  ⟨.or, [31, 27]⟩], 32⟩

lemma mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_80508

open PEqualNP.Outside.L_meta_80508 in
theorem PEqualNP.Outside.L_meta_80508 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22805300082 (6 * i.val + j.val)) C) := by
  exact ⟨witness, mono, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
