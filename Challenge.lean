module

public import Hilbert21.Problem

/-! Statements for independent comparison. -/
@[expose] public section

set_option warningAsError false

namespace Hilbert21

namespace Palomar

theorem bolibrukh_noRealization : NoRealization := by
  sorry

theorem strongRiemannHilbert_false :
    ¬ (∀ (A B C : Matrix (Fin 4) (Fin 4) ℂ), CompatibleMonodromy A B C →
      ∃ P Q X, LoopRealization P Q X B A C) := by
  sorry

end Palomar
end Hilbert21
