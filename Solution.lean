module

public import Hilbert21

/-! Proofs of the comparison statements from the verified library. -/
@[expose] public section

namespace Hilbert21

namespace Palomar

theorem bolibrukh_noRealization : NoRealization := by
  exact Hilbert21.bolibrukh_noRealization

theorem strongRiemannHilbert_false :
    ¬ (∀ (A B C : Matrix (Fin 4) (Fin 4) ℂ), CompatibleMonodromy A B C →
      ∃ P Q X, LoopRealization P Q X B A C) := by
  exact Hilbert21.strongRiemannHilbert_false

end Palomar
end Hilbert21
