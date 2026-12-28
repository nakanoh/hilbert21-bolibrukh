module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Three monodromy matrices and segment transport for Hilbert's twenty-first problem

We use column solutions and act on a fundamental matrix on the right. The
loops about the finite points are traversed in the order `B`, `A` and then the
third loop has transport `C`. The resulting relation is `C * A * B = 1`.
Its cyclic permutation `A * B * C = 1` is convenient for the explicit data.

The matrices are those of Gontsov and Poberezhnyi, *Various versions of
the Riemann–Hilbert problem for linear differential equations*, Russian Math.
Surveys 63 (2008), Example 1, pp. 616–617. The ordered pair of coordinate
vectors spanning the invariant plane is indexed by 0 and 1 in this file.
-/

@[expose] public noncomputable section

namespace Hilbert21

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ

/-- Monodromy data for the three punctures in the fixed loop convention. -/
structure CompatibleMonodromy (A B C : Mat4) : Prop where
  unitA : IsUnit A
  unitB : IsUnit B
  unitC : IsUnit C
  product : A * B * C = 1

-- Keep the first use of the complex numeral 2 in the same declaration
-- as in Problem so that Lean names its auxiliary proofs consistently.
/-- Subtract the identity after twisting by the inverse scalar monodromy. -/
def T (G : Mat4) (α : ℂ) : Mat4 :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * α)) • G - 1

/-! ## The explicit triple -/

/-- First matrix in Example 1, used around 1. -/
def matA : Mat4 :=
  !![1, 1, 0, 0;
     0, 1, 1, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Second matrix in Example 1, used around 0. -/
def matB : Mat4 :=
  !![3, 1, 1, -1;
     -4, -1, 1, 2;
     0, 0, 3, 1;
     0, 0, -4, -1]

/-- Third matrix in Example 1, used around infinity. -/
def matC : Mat4 :=
  !![-1, 0, 2, -1;
     4, -1, 0, 1;
     0, 0, -1, 0;
     0, 0, 4, -1]

open scoped Matrix.Norms.Operator
open Set Filter Topology

/-! ## Paths in the complement of the finite poles -/

/-- The matrix coefficient of the Fuchsian system with finite residues P and Q. -/
def fuchs (P Q : Mat4) (z : ℂ) : Mat4 :=
  z⁻¹ • P + (z - 1)⁻¹ • Q

/-- A finite ordinary point of the prescribed system. -/
def Ordinary (z : ℂ) : Prop := z ≠ 0 ∧ z ≠ 1

/-- The real affine parameter runs from 0 to 1. -/
def segPoint (a b : ℂ) (t : ℝ) : ℂ :=
  a + t • (b - a)

/-- Both endpoints count when testing whether a segment meets either finite pole. -/
def AvoidsPoles (a b : ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, Ordinary (segPoint a b t)

/-- The pullback of the matrix-valued one-form to a directed segment. -/
def segCoeff (P Q : Mat4) (a b : ℂ) (t : ℝ) : Mat4 :=
  (b - a) • fuchs P Q (segPoint a b t)

/-- A solution on one segment. Values outside the closed interval are immaterial. -/
structure SegmentSolution (P Q : Mat4) (a b : ℂ) (Y : ℝ → Mat4) : Prop where
  avoids : AvoidsPoles a b
  continuous : ContinuousOn Y (Icc 0 1)
  ode : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Y (segCoeff P Q a b t * Y t) t

/-- X and Z are joined by an actual solution on the given directed segment. -/
def SegmentTransport (P Q : Mat4) (a b : ℂ) (X Z : Mat4) : Prop :=
  ∃ Y : ℝ → Mat4, SegmentSolution P Q a b Y ∧ Y 0 = X ∧ Y 1 = Z

/-- Interior vertices occur in traversal order. Adjacent edges share a matrix.
Even an empty list has one edge. -/
def PolygonalTransport (P Q : Mat4) (a : ℂ) : List ℂ → ℂ → Mat4 → Mat4 → Prop
  | [], b, X, Z => SegmentTransport P Q a b X Z
  | c :: cs, b, X, Z => ∃ Y, SegmentTransport P Q a c X Y ∧ PolygonalTransport P Q c cs b Y Z

/-- Common upper base point. -/
def u : ℂ := Complex.I

/-- Lower vertex. -/
def d : ℂ := -Complex.I

/-- Crossing to the left of both finite poles. -/
def l : ℂ := -1

/-- Crossing between the finite poles. -/
def m : ℂ := 1 / 2

/-- Crossing to the right of both finite poles. -/
def r : ℂ := 2

/-- Travel from u through x to d, then from d through y back to u. -/
def LoopTransport (P Q : Mat4) (x y : ℂ) (X Z : Mat4) : Prop :=
  PolygonalTransport P Q u [x, d, y] u X Z

/-- The loops enclose 0, 1 and infinity in that order. All three transports start
at the same invertible matrix. The monodromy matrices act on its right. -/
structure LoopRealization (P Q Y₀ M₀ M₁ MInf : Mat4) : Prop where
  initial : IsUnit Y₀
  aroundZero : LoopTransport P Q l m Y₀ (Y₀ * M₀)
  aroundOne : LoopTransport P Q m r Y₀ (Y₀ * M₁)
  aroundInfinity : LoopTransport P Q r l Y₀ (Y₀ * MInf)

/-- The negative realization statement for the concrete Bolibrukh tuple. -/
def NoRealization : Prop :=
  ∀ P Q Y₀, ¬ LoopRealization P Q Y₀ matB matA matC

set_option warningAsError false

namespace Palomar

theorem bolibrukh_noRealization : NoRealization := by
  sorry

theorem strongRiemannHilbert_false :
    ¬ (∀ (A B C : Matrix (Fin 4) (Fin 4) ℂ), CompatibleMonodromy A B C →
      ∃ P Q X, LoopRealization P Q X B A C) := by
  sorry

end Palomar
end Hilbert21
