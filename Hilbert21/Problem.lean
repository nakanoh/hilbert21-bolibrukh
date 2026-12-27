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

/-! ## The common invariant plane -/

/-- Membership in the coordinate plane spanned by the first two basis vectors. -/
def InPlane (x : Fin 4 → ℂ) : Prop := x 2 = 0 ∧ x 3 = 0

/-- The four entries of the lower left block vanish. -/
structure PreservesPlane (M : Mat4) : Prop where
  row20 : M 2 0 = 0
  row21 : M 2 1 = 0
  row30 : M 3 0 = 0
  row31 : M 3 1 = 0

/-- The first two columns of a plane-preserving matrix lie in the plane. -/
theorem PreservesPlane.columns {M : Mat4} (h : PreservesPlane M) :
    InPlane (fun i => M i 0) ∧ InPlane (fun i => M i 1) :=
  ⟨⟨h.row20, h.row30⟩, ⟨h.row21, h.row31⟩⟩

/-- The coordinate condition implies invariance under matrix multiplication. -/
theorem PreservesPlane.mulVec {M : Mat4} (h : PreservesPlane M)
    {x : Fin 4 → ℂ} (hx : InPlane x) : InPlane (M.mulVec x) := by
  simp [InPlane, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    h.row20, h.row21, h.row30, h.row31, hx.1, hx.2]

/-- This is precisely the condition that the plane be invariant. -/
theorem preservesPlane_iff (M : Mat4) :
    PreservesPlane M ↔ ∀ x, InPlane x → InPlane (M.mulVec x) := by
  refine ⟨fun h _ hx => h.mulVec hx, fun h => ?_⟩
  have e₀ := h ![1, 0, 0, 0] ⟨rfl, rfl⟩
  have e₁ := h ![0, 1, 0, 0] ⟨rfl, rfl⟩
  simp [InPlane, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e₀ e₁
  exact ⟨e₀.1, e₁.1, e₀.2, e₁.2⟩

theorem preservesPlane_one : PreservesPlane 1 := by
  constructor <;> simp

/-- The upper block of a right transition acts on the first pair of columns. -/
theorem PreservesPlane.col_zero {R : Mat4} (h : PreservesPlane R)
    (M : Mat4) (i : Fin 4) :
    (M * R) i 0 = M i 0 * R 0 0 + M i 1 * R 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, h.row20, h.row30]

theorem PreservesPlane.col_one {R : Mat4} (h : PreservesPlane R)
    (M : Mat4) (i : Fin 4) :
    (M * R) i 1 = M i 0 * R 0 1 + M i 1 * R 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, h.row21, h.row31]

theorem PreservesPlane.mul {M R : Mat4} (hM : PreservesPlane M)
    (hR : PreservesPlane R) : PreservesPlane (M * R) := by
  constructor <;> simp [hR.col_zero, hR.col_one,
    hM.row20, hM.row21, hM.row30, hM.row31]

/-- A two-row minor using the first two columns. The row order fixes the sign. -/
def firstMinor (M : Mat4) (i j : Fin 4) : ℂ :=
  M i 0 * M j 1 - M i 1 * M j 0

/-- Determinant of the top left block. -/
def topDet (M : Mat4) : ℂ := firstMinor M 0 1

/-- Determinant of the bottom right block. -/
def bottomDet (M : Mat4) : ℂ :=
  M 2 2 * M 3 3 - M 2 3 * M 3 2

theorem topDet_eq_det (M : Mat4) :
    topDet M = Matrix.det !![M 0 0, M 0 1; M 1 0, M 1 1] := by
  rw [Matrix.det_fin_two_of]
  rfl

theorem firstMinor_mul {R : Mat4} (h : PreservesPlane R) (M : Mat4)
    (i j : Fin 4) : firstMinor (M * R) i j = firstMinor M i j * topDet R := by
  simp only [topDet, firstMinor, h.col_zero, h.col_one]
  ring

theorem topDet_mul {R : Mat4} (h : PreservesPlane R) (M : Mat4) :
    topDet (M * R) = topDet M * topDet R :=
  firstMinor_mul h M 0 1

theorem topDet_one : topDet 1 = 1 := by
  simp [topDet, firstMinor]

/-- Only the first two cofactors of the first column can contribute. -/
theorem PreservesPlane.det_eq {M : Mat4} (h : PreservesPlane M) :
    M.det = topDet M * bottomDet M := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp only [h.row20, h.row30, mul_zero, zero_mul, add_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change
    (-1 : ℂ) ^ 0 * M 0 0 *
        (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
        M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
        M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
      (-1 : ℂ) ^ 1 * M 1 0 *
        (M 0 1 * M 2 2 * M 3 3 - M 0 1 * M 2 3 * M 3 2 -
        M 0 2 * M 2 1 * M 3 3 + M 0 2 * M 2 3 * M 3 1 +
        M 0 3 * M 2 1 * M 3 2 - M 0 3 * M 2 2 * M 3 1) = _
  rw [h.row21, h.row31]
  unfold topDet firstMinor bottomDet
  ring

/-! ## The product condition and its cyclic forms -/

/-- Monodromy data for the three punctures in the fixed loop convention. -/
structure CompatibleMonodromy (A B C : Mat4) : Prop where
  unitA : IsUnit A
  unitB : IsUnit B
  unitC : IsUnit C
  product : A * B * C = 1

namespace CompatibleMonodromy

variable {A B C : Mat4}

/-- Traversing the three loops in order returns to the starting frame. -/
theorem loopProduct (h : CompatibleMonodromy A B C) : C * A * B = 1 := by
  rw [mul_assoc]
  exact mul_eq_one_comm.mpr h.product

theorem rotate (h : CompatibleMonodromy A B C) : CompatibleMonodromy C A B :=
  ⟨h.unitC, h.unitA, h.unitB, h.loopProduct⟩

theorem invA (h : CompatibleMonodromy A B C) : A⁻¹ = B * C :=
  Matrix.inv_eq_right_inv (by rw [← mul_assoc, h.product])

theorem invB (h : CompatibleMonodromy A B C) : B⁻¹ = C * A :=
  Matrix.inv_eq_left_inv h.loopProduct

theorem invC (h : CompatibleMonodromy A B C) : C⁻¹ = A * B :=
  Matrix.inv_eq_left_inv h.product

theorem invAB (h : CompatibleMonodromy A B C) : (A * B)⁻¹ = C :=
  Matrix.inv_eq_right_inv h.product

theorem det_product (h : CompatibleMonodromy A B C) :
    A.det * B.det * C.det = 1 := by
  rw [← Matrix.det_mul, ← Matrix.det_mul, h.product, Matrix.det_one]

end CompatibleMonodromy

/-- Over a field a square matrix with a one-sided inverse is a unit. -/
theorem compatibleMonodromy_iff (A B C : Mat4) :
    CompatibleMonodromy A B C ↔ A * B * C = 1 := by
  refine ⟨fun h => h.product, fun h => ?_⟩
  have hA : A * (B * C) = 1 := by rw [← mul_assoc, h]
  have hB : C * A * B = 1 := by
    rw [mul_assoc]
    exact mul_eq_one_comm.mpr h
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_right_inverse hA),
    (Matrix.isUnit_iff_isUnit_det B).mpr (Matrix.isUnit_det_of_left_inverse hB),
    (Matrix.isUnit_iff_isUnit_det C).mpr (Matrix.isUnit_det_of_left_inverse h), h⟩

/-! ## Local exponents and exact nilpotence -/

/-- Subtract the identity after twisting by the inverse scalar monodromy. -/
def T (G : Mat4) (α : ℂ) : Mat4 :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * α)) • G - 1

theorem T_zero (G : Mat4) : T G 0 = G - 1 := by
  simp [T]

theorem T_half (G : Mat4) : T G (1 / 2) = -G - 1 := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) =
      (Real.pi : ℂ) * Complex.I := by ring
  rw [T, e, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- In dimension four this condition describes a single Jordan block.
The third power is required to be nonzero to exclude shorter chains. -/
structure SingleBlock (G : Mat4) (α : ℂ) : Prop where
  fourth : T G α ^ 4 = 0
  third_ne : T G α ^ 3 ≠ 0

theorem SingleBlock.ne_zero {G : Mat4} {α : ℂ} (h : SingleBlock G α) :
    T G α ≠ 0 := by
  intro e
  apply h.third_ne
  rw [e, zero_pow (by decide : 3 ≠ 0)]

/-- The stronger assumptions used by the obstruction argument. The bare
realizability question only requires `CompatibleMonodromy`. -/
structure CompatibleData (A B C : Mat4) : Prop extends CompatibleMonodromy A B C where
  planeA : PreservesPlane A
  planeB : PreservesPlane B
  planeC : PreservesPlane C
  detA : A.det = 1
  detB : B.det = 1
  detC : C.det = 1
  topA : topDet A = 1
  topB : topDet B = 1
  topC : topDet C = 1
  blockA : SingleBlock A 0
  blockB : SingleBlock B 0
  blockC : SingleBlock C (1 / 2)

/-! ## Constant transition matrices

With the left crossing normalized to the identity, the remaining transitions
are B and AB. The following statements keep track of their actions on the
two-plane independently of how the analytic branches are constructed. -/

/-- A change of columns preserving both the volume form and the area form
of the fixed plane. -/
structure PlaneTransition (R : Mat4) : Prop where
  plane : PreservesPlane R
  det : R.det = 1
  top : topDet R = 1

namespace PlaneTransition

variable {M R : Mat4}

theorem identity : PlaneTransition 1 :=
  ⟨preservesPlane_one, Matrix.det_one, topDet_one⟩

theorem mul (hM : PlaneTransition M) (hR : PlaneTransition R) :
    PlaneTransition (M * R) := by
  refine ⟨hM.plane.mul hR.plane, ?_, ?_⟩
  · rw [Matrix.det_mul, hM.det, hR.det, one_mul]
  · rw [topDet_mul hR.plane, hM.top, hR.top, one_mul]

theorem isUnit (h : PlaneTransition R) : IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det, h.det]
  exact isUnit_one

theorem bottom (h : PlaneTransition R) : bottomDet R = 1 := by
  simpa only [h.top, one_mul, h.det] using h.plane.det_eq.symm

theorem det_mul (h : PlaneTransition R) (Y : Mat4) : (Y * R).det = Y.det := by
  rw [Matrix.det_mul, h.det, mul_one]

theorem minor_mul (h : PlaneTransition R) (Y : Mat4) (i j : Fin 4) :
    firstMinor (Y * R) i j = firstMinor Y i j := by
  rw [firstMinor_mul h.plane, h.top, mul_one]

theorem ratio_mul (h : PlaneTransition R) (Y : Mat4) (i j : Fin 4) :
    firstMinor (Y * R) i j ^ 2 / (Y * R).det = firstMinor Y i j ^ 2 / Y.det := by
  rw [h.minor_mul, h.det_mul]

end PlaneTransition

namespace CompatibleData

variable {A B C : Mat4} (h : CompatibleData A B C)

include h

theorem transitionA : PlaneTransition A :=
  ⟨h.planeA, h.detA, h.topA⟩

theorem transitionB : PlaneTransition B :=
  ⟨h.planeB, h.detB, h.topB⟩

theorem transitionC : PlaneTransition C :=
  ⟨h.planeC, h.detC, h.topC⟩

theorem transitionAB : PlaneTransition (A * B) :=
  h.transitionA.mul h.transitionB

theorem transitionInvA : PlaneTransition A⁻¹ := by
  rw [h.toCompatibleMonodromy.invA]
  exact h.transitionB.mul h.transitionC

theorem transitionInvB : PlaneTransition B⁻¹ := by
  rw [h.toCompatibleMonodromy.invB]
  exact h.transitionC.mul h.transitionA

theorem transitionInvC : PlaneTransition C⁻¹ := by
  rw [h.toCompatibleMonodromy.invC]
  exact h.transitionAB

/-- The right-to-left quotients of the transitions at the three crossings.
The inverse in the last equality accounts for inversion of the coordinate. -/
theorem transition_products :
    B * (1 : Mat4)⁻¹ = B ∧ (A * B) * B⁻¹ = A ∧ (1 : Mat4) * (A * B)⁻¹ = C := by
  refine ⟨by simp, ?_, ?_⟩
  · exact Matrix.mul_nonsing_inv_cancel_right B A ((Matrix.isUnit_iff_isUnit_det B).mp h.unitB)
  · rw [one_mul, h.toCompatibleMonodromy.invAB]

end CompatibleData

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

theorem matA_plane : PreservesPlane matA := ⟨rfl, rfl, rfl, rfl⟩

theorem matB_plane : PreservesPlane matB := ⟨rfl, rfl, rfl, rfl⟩

theorem matC_plane : PreservesPlane matC := ⟨rfl, rfl, rfl, rfl⟩

theorem matA_topDet : topDet matA = 1 := by
  norm_num [topDet, firstMinor, matA]

theorem matB_topDet : topDet matB = 1 := by
  norm_num [topDet, firstMinor, matB]

theorem matC_topDet : topDet matC = 1 := by
  norm_num [topDet, firstMinor, matC]

theorem matA_det : matA.det = 1 := by
  rw [matA_plane.det_eq, matA_topDet]
  norm_num [bottomDet, matA]

theorem matB_det : matB.det = 1 := by
  rw [matB_plane.det_eq, matB_topDet]
  norm_num [bottomDet, matB]

theorem matC_det : matC.det = 1 := by
  rw [matC_plane.det_eq, matC_topDet]
  norm_num [bottomDet, matC]

theorem matAB :
    matA * matB =
      !![-1, 0, 2, 1;
         -4, -1, 4, 3;
         0, 0, -1, 0;
         0, 0, -4, -1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matA, matB]

theorem matABC : matA * matB * matC = 1 := by
  rw [matAB]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matC]

theorem matABC_compatible : CompatibleMonodromy matA matB matC :=
  (compatibleMonodromy_iff _ _ _).mpr matABC

theorem matCAB : matC * matA * matB = 1 := matABC_compatible.loopProduct

theorem matBCA : matB * matC * matA = 1 := matABC_compatible.rotate.loopProduct

theorem matAB_inv : (matA * matB)⁻¹ = matC := matABC_compatible.invAB

theorem matA_unit : IsUnit matA := matABC_compatible.unitA

theorem matB_unit : IsUnit matB := matABC_compatible.unitB

theorem matC_unit : IsUnit matC := matABC_compatible.unitC

/-! ## Exact powers

The intermediate powers keep every entrywise computation to a single
four-term dot product. They also exhibit the nonzero columns used for the
local cyclic bases. -/

theorem T_matA_sq : T matA 0 ^ 2 =
      !![0, 0, 1, 0;
         0, 0, 0, 1;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  rw [T_zero, pow_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matA]

theorem T_matB_sq : T matB 0 ^ 2 =
      !![0, 0, 9, 3;
         0, 0, -12, -3;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  rw [T_zero, pow_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matB]

theorem T_matC_sq : T matC (1 / 2) ^ 2 =
      !![0, 0, -4, 0;
         0, 0, 12, -4;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  rw [T_half, pow_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matC]

theorem T_matA_cube : T matA 0 ^ 3 =
      !![0, 0, 0, 1;
         0, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  rw [pow_succ _ 2, T_matA_sq, T_zero]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matA]

theorem T_matB_cube : T matB 0 ^ 3 =
      !![0, 0, 6, 3;
         0, 0, -12, -6;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  rw [pow_succ _ 2, T_matB_sq, T_zero]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matB]

theorem T_matC_cube : T matC (1 / 2) ^ 3 =
      !![0, 0, 0, 0;
         0, 0, 16, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  rw [pow_succ _ 2, T_matC_sq, T_half]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matC]

theorem T_matA_fourth : T matA 0 ^ 4 = 0 := by
  rw [pow_succ _ 3, T_matA_cube, T_zero]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matA]

theorem T_matB_fourth : T matB 0 ^ 4 = 0 := by
  rw [pow_succ _ 3, T_matB_cube, T_zero]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matB]

theorem T_matC_fourth : T matC (1 / 2) ^ 4 = 0 := by
  rw [pow_succ _ 3, T_matC_cube, T_half]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, matC]

theorem T_matA_cube_ne : T matA 0 ^ 3 ≠ 0 := by
  intro e
  have h := congrArg (fun M : Mat4 => M 0 3) e
  norm_num [T_matA_cube] at h

theorem T_matB_cube_ne : T matB 0 ^ 3 ≠ 0 := by
  intro e
  have h := congrArg (fun M : Mat4 => M 0 3) e
  norm_num [T_matB_cube] at h

theorem T_matC_cube_ne : T matC (1 / 2) ^ 3 ≠ 0 := by
  intro e
  have h := congrArg (fun M : Mat4 => M 1 2) e
  norm_num [T_matC_cube] at h

theorem matA_singleBlock : SingleBlock matA 0 :=
  ⟨T_matA_fourth, T_matA_cube_ne⟩

theorem matB_singleBlock : SingleBlock matB 0 :=
  ⟨T_matB_fourth, T_matB_cube_ne⟩

theorem matC_singleBlock : SingleBlock matC (1 / 2) :=
  ⟨T_matC_fourth, T_matC_cube_ne⟩

/-- All the algebraic inputs for the three local normalizations. -/
theorem matABC_data : CompatibleData matA matB matC where
  toCompatibleMonodromy := matABC_compatible
  planeA := matA_plane
  planeB := matB_plane
  planeC := matC_plane
  detA := matA_det
  detB := matB_det
  detC := matC_det
  topA := matA_topDet
  topB := matB_topDet
  topC := matC_topDet
  blockA := matA_singleBlock
  blockB := matB_singleBlock
  blockC := matC_singleBlock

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

variable {P Q X Y Z U V : Mat4} {a b c : ℂ} {t : ℝ}

@[simp] theorem segPoint_zero (a b : ℂ) : segPoint a b 0 = a := by
  simp [segPoint]

@[simp] theorem segPoint_one (a b : ℂ) : segPoint a b 1 = b := by
  simp [segPoint]

@[simp] theorem segPoint_self (a : ℂ) (t : ℝ) : segPoint a a t = a := by
  simp [segPoint]

theorem segPoint_def (a b : ℂ) (t : ℝ) :
    segPoint a b t = a + (t : ℂ) * (b - a) := rfl

theorem segPoint_reverse (a b : ℂ) (t : ℝ) :
    segPoint a b (1 - t) = segPoint b a t := by
  simp only [segPoint_def, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem segPoint_hasDerivAt (a b : ℂ) (t : ℝ) :
    HasDerivAt (segPoint a b) (b - a) t := by
  unfold segPoint
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (b - a)).const_add a)

theorem segPoint_continuous (a b : ℂ) : Continuous (segPoint a b) :=
  continuous_iff_continuousAt.2 fun t => (segPoint_hasDerivAt a b t).continuousAt

theorem fuchs_continuousAt (P Q : Mat4) (ha : Ordinary a) :
    ContinuousAt (fuchs P Q) a := by
  exact ((continuousAt_id.inv₀ ha.1).smul continuousAt_const).add
    (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr ha.2)).smul continuousAt_const)

theorem segCoeff_continuousAt (P Q : Mat4) (h : Ordinary (segPoint a b t)) :
    ContinuousAt (segCoeff P Q a b) t :=
  (continuousAt_const (y := b - a)).smul ((fuchs_continuousAt P Q h).comp (segPoint_continuous a b).continuousAt)

theorem AvoidsPoles.continuousOn (h : AvoidsPoles a b) (P Q : Mat4) :
    ContinuousOn (segCoeff P Q a b) (Icc (0 : ℝ) 1) :=
  fun t ht => (segCoeff_continuousAt P Q (h t ht)).continuousWithinAt

theorem AvoidsPoles.start (h : AvoidsPoles a b) : Ordinary a := by
  simpa using h 0 (left_mem_Icc.mpr zero_le_one)

theorem AvoidsPoles.finish (h : AvoidsPoles a b) : Ordinary b := by
  simpa using h 1 (right_mem_Icc.mpr zero_le_one)

theorem AvoidsPoles.reverse (h : AvoidsPoles a b) : AvoidsPoles b a := by
  intro t ht
  rw [← segPoint_reverse]
  exact h (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩

theorem avoidsPoles_comm : AvoidsPoles a b ↔ AvoidsPoles b a :=
  ⟨AvoidsPoles.reverse, AvoidsPoles.reverse⟩

@[simp] theorem avoidsPoles_self : AvoidsPoles a a ↔ Ordinary a := by
  refine ⟨AvoidsPoles.start, fun ha t _ => ?_⟩
  simpa using ha

/-- A segment joining a non-real vertex to a real ordinary point can intersect
the real line only at its terminal point. -/
theorem avoidsPoles_to_real (ha : a.im ≠ 0) (hb : b.im = 0) (h : Ordinary b) :
    AvoidsPoles a b := by
  intro t _
  by_cases ht : t = 1
  · simpa [ht] using h
  have hi : (segPoint a b t).im ≠ 0 := by
    have him : (segPoint a b t).im = (1 - t) * a.im := by
      simp only [segPoint_def, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, hb]
      ring
    rw [him]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) ha
  exact ⟨fun he => hi (by rw [he, Complex.zero_im]),
    fun he => hi (by rw [he, Complex.one_im])⟩

theorem avoids_ul : AvoidsPoles u l :=
  avoidsPoles_to_real (by simp [u]) (by simp [l]) (by norm_num [Ordinary, l])

theorem avoids_um : AvoidsPoles u m :=
  avoidsPoles_to_real (by simp [u]) (by norm_num [m]) (by norm_num [Ordinary, m])

theorem avoids_ur : AvoidsPoles u r :=
  avoidsPoles_to_real (by simp [u]) (by norm_num [r]) (by norm_num [Ordinary, r])

theorem avoids_ld : AvoidsPoles l d :=
  (avoidsPoles_to_real (a := d) (b := l) (by simp [d]) (by simp [l])
    (by norm_num [Ordinary, l])).reverse

theorem avoids_md : AvoidsPoles m d :=
  (avoidsPoles_to_real (a := d) (b := m) (by simp [d]) (by norm_num [m])
    (by norm_num [Ordinary, m])).reverse

theorem avoids_rd : AvoidsPoles r d :=
  (avoidsPoles_to_real (a := d) (b := r) (by simp [d]) (by norm_num [r])
    (by norm_num [Ordinary, r])).reverse

theorem prescribed_edges_avoid_poles :
    AvoidsPoles u l ∧ AvoidsPoles u m ∧ AvoidsPoles u r ∧
    AvoidsPoles l d ∧ AvoidsPoles m d ∧ AvoidsPoles r d :=
  ⟨avoids_ul, avoids_um, avoids_ur, avoids_ld, avoids_md, avoids_rd⟩

theorem prescribed_loops_avoid_poles :
    (AvoidsPoles u l ∧ AvoidsPoles l d ∧ AvoidsPoles d m ∧ AvoidsPoles m u) ∧
    (AvoidsPoles u m ∧ AvoidsPoles m d ∧ AvoidsPoles d r ∧ AvoidsPoles r u) ∧
    (AvoidsPoles u r ∧ AvoidsPoles r d ∧ AvoidsPoles d l ∧ AvoidsPoles l u) :=
  ⟨⟨avoids_ul, avoids_ld, avoids_md.reverse, avoids_um.reverse⟩,
   ⟨avoids_um, avoids_md, avoids_rd.reverse, avoids_ur.reverse⟩,
   ⟨avoids_ur, avoids_rd, avoids_ld.reverse, avoids_ul.reverse⟩⟩

/-! ## Endpoint regularity and uniqueness -/

namespace SegmentSolution

variable {F G : ℝ → Mat4}

theorem differentiableOn (h : SegmentSolution P Q a b F) :
    DifferentiableOn ℝ F (Ioo 0 1) :=
  fun t ht => (h.ode t ht).differentiableAt.differentiableWithinAt

theorem continuous_rhs (h : SegmentSolution P Q a b F) :
    ContinuousOn (fun t => segCoeff P Q a b t * F t) (Icc 0 1) :=
  (h.avoids.continuousOn P Q).mul h.continuous

/-- At the initial endpoint the right derivative is determined by continuity
of the pulled back system and of the solution. -/
theorem hasDeriv_start (h : SegmentSolution P Q a b F) :
    HasDerivWithinAt F (segCoeff P Q a b 0 * F 0) (Ici 0) 0 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv h.differentiableOn
    ((h.continuous 0 (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsGT zero_lt_one)
  have hlim := (h.continuous_rhs 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT zero_lt_one)
  exact hlim.tendsto.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
    fun t ht => (h.ode t ht).deriv.symm)

/-- The terminal derivative is obtained from the left. -/
theorem hasDeriv_finish (h : SegmentSolution P Q a b F) :
    HasDerivWithinAt F (segCoeff P Q a b 1 * F 1) (Iic 1) 1 := by
  apply hasDerivWithinAt_Iic_of_tendsto_deriv h.differentiableOn
    ((h.continuous 1 (right_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsLT zero_lt_one)
  have hlim := (h.continuous_rhs 1 (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)
  exact hlim.tendsto.congr' (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
    fun t ht => (h.ode t ht).deriv.symm)

/-- The differential equation extends to both endpoints in the relative sense. -/
theorem hasDerivWithinAt (h : SegmentSolution P Q a b F) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt F (segCoeff P Q a b t * F t) (Icc 0 1) t := by
  rcases ht.1.eq_or_lt with h₀ | h₀
  · subst t
    exact h.hasDeriv_start.mono Icc_subset_Ici_self
  rcases ht.2.eq_or_lt with h₁ | h₁
  · subst t
    exact h.hasDeriv_finish.mono Icc_subset_Iic_self
  exact (h.ode t ⟨h₀, h₁⟩).hasDerivWithinAt

theorem of_hasDerivWithinAt (ha : AvoidsPoles a b)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (segCoeff P Q a b t * F t) (Icc 0 1) t) :
    SegmentSolution P Q a b F where
  avoids := ha
  continuous t ht := (hd t ht).continuousWithinAt
  ode t ht := (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Agreement on the time interval suffices, including at the endpoints. -/
theorem congr (h : SegmentSolution P Q a b F) (he : EqOn G F (Icc 0 1)) :
    SegmentSolution P Q a b G := by
  apply of_hasDerivWithinAt h.avoids
  intro t ht
  rw [he ht]
  exact (h.hasDerivWithinAt ht).congr_of_mem (fun _ hv => he hv) ht

theorem mul_const (h : SegmentSolution P Q a b F) (D : Mat4) :
    SegmentSolution P Q a b (fun t => F t * D) where
  avoids := h.avoids
  continuous := h.continuous.mul_const D
  ode t ht := ((h.ode t ht).mul_const D).congr_deriv (mul_assoc _ _ _)

theorem add (h : SegmentSolution P Q a b F) (k : SegmentSolution P Q a b G) :
    SegmentSolution P Q a b (fun t => F t + G t) where
  avoids := h.avoids
  continuous := h.continuous.add k.continuous
  ode t ht := ((h.ode t ht).add (k.ode t ht)).congr_deriv (mul_add _ _ _).symm

theorem sub (h : SegmentSolution P Q a b F) (k : SegmentSolution P Q a b G) :
    SegmentSolution P Q a b (fun t => F t - G t) where
  avoids := h.avoids
  continuous := h.continuous.sub k.continuous
  ode t ht := ((h.ode t ht).sub (k.ode t ht)).congr_deriv (mul_sub _ _ _).symm

/-- Gronwall applies on a compact time interval because the segment stays off the poles. -/
theorem vanishes_of_start_eq_zero (h : SegmentSolution P Q a b F) (h₀ : F 0 = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, F t = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.avoids.continuousOn P Q)
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (f' := fun t => segCoeff P Q a b t * F t) h.continuous _ h₀
  · intro t ht
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hK t (Ico_subset_Icc_self ht)) (norm_nonneg _))
  · intro t ht
    have hder := h.hasDerivWithinAt (Ico_subset_Icc_self ht)
    apply hder.mono_of_mem_nhdsWithin
    exact mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

/-- Uniqueness on a segment with prescribed initial data. -/
theorem eqOn (h : SegmentSolution P Q a b F) (k : SegmentSolution P Q a b G)
    (h₀ : F 0 = G 0) : EqOn F G (Icc 0 1) :=
  fun t ht => sub_eq_zero.mp ((h.sub k).vanishes_of_start_eq_zero (sub_eq_zero.mpr h₀) t ht)

theorem transport (h : SegmentSolution P Q a b F) :
    SegmentTransport P Q a b (F 0) (F 1) :=
  ⟨F, h, rfl, rfl⟩

/-- Restrict a holomorphic solution of the complex system to a straight edge. -/
theorem of_complex {W : ℂ → Mat4} (ha : AvoidsPoles a b)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt W (fuchs P Q (segPoint a b t) * W (segPoint a b t)) (segPoint a b t)) :
    SegmentSolution P Q a b (W ∘ segPoint a b) := by
  apply of_hasDerivWithinAt ha
  intro t ht
  apply ((hw t ht).scomp t (segPoint_hasDerivAt a b t)).hasDerivWithinAt.congr_deriv
  rw [segCoeff, smul_mul_assoc]
  rfl

end SegmentSolution

namespace SegmentTransport

theorem avoids (h : SegmentTransport P Q a b X Z) : AvoidsPoles a b := by
  obtain ⟨_, hF, _⟩ := h
  exact hF.avoids

theorem unique (h : SegmentTransport P Q a b X Y) (k : SegmentTransport P Q a b X Z) :
    Y = Z := by
  obtain ⟨F, hF, h₀, rfl⟩ := h
  obtain ⟨G, hG, k₀, rfl⟩ := k
  exact hF.eqOn hG (h₀.trans k₀.symm) (right_mem_Icc.mpr zero_le_one)

theorem mul_const (h : SegmentTransport P Q a b X Y) (D : Mat4) :
    SegmentTransport P Q a b (X * D) (Y * D) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact (hF.mul_const D).transport

theorem add (h : SegmentTransport P Q a b X Y) (k : SegmentTransport P Q a b U V) :
    SegmentTransport P Q a b (X + U) (Y + V) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨G, hG, rfl, rfl⟩ := k
  exact (hF.add hG).transport

theorem sub (h : SegmentTransport P Q a b X Y) (k : SegmentTransport P Q a b U V) :
    SegmentTransport P Q a b (X - U) (Y - V) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨G, hG, rfl, rfl⟩ := k
  exact (hF.sub hG).transport

theorem stationary (P Q X : Mat4) (ha : Ordinary a) :
    SegmentTransport P Q a a X X := by
  refine ⟨fun _ => X, ⟨avoidsPoles_self.mpr ha, continuousOn_const, ?_⟩, rfl, rfl⟩
  intro t _
  simpa [segCoeff] using! (hasDerivAt_const t X)

theorem of_complex {W : ℂ → Mat4} (ha : AvoidsPoles a b)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt W (fuchs P Q (segPoint a b t) * W (segPoint a b t)) (segPoint a b t)) :
    SegmentTransport P Q a b (W a) (W b) := by
  simpa using (SegmentSolution.of_complex ha hw).transport

end SegmentTransport

/-! ## Affine changes of parameter -/

namespace SegmentSolution

variable {F : ℝ → Mat4}

/-- Change time on a subinterval. The velocity is real and the edge vectors are
complex. Their compatibility is precisely what is needed by the chain rule. -/
theorem reparam_deriv (h : SegmentSolution P Q a b F)
    {s : Set ℝ} {ρ : ℝ → ℝ} {v : ℝ} {a' b' : ℂ}
    (hρ : MapsTo ρ s (Icc 0 1)) (ht : t ∈ s) (hd : HasDerivAt ρ v t)
    (hp : segPoint a b (ρ t) = segPoint a' b' t)
    (hv : v • (b - a) = b' - a') :
    HasDerivWithinAt (F ∘ ρ) (segCoeff P Q a' b' t * (F ∘ ρ) t) s t := by
  apply ((h.hasDerivWithinAt (hρ ht)).scomp t hd.hasDerivWithinAt hρ).congr_deriv
  simp only [Function.comp_apply, segCoeff, hp]
  rw [← smul_mul_assoc, ← smul_assoc, hv]

/-- Reparametrization on the entire unit interval. This includes velocity zero. -/
theorem reparam (h : SegmentSolution P Q a b F)
    {ρ : ℝ → ℝ} {v : ℝ} {a' b' : ℂ}
    (hρ : MapsTo ρ (Icc 0 1) (Icc 0 1)) (hd : ∀ t, HasDerivAt ρ v t)
    (hp : ∀ t, segPoint a b (ρ t) = segPoint a' b' t)
    (hv : v • (b - a) = b' - a') :
    SegmentSolution P Q a' b' (F ∘ ρ) := by
  apply of_hasDerivWithinAt
  · intro t ht
    rw [← hp]
    exact h.avoids _ (hρ ht)
  · exact fun t ht => h.reparam_deriv hρ ht (hd t) (hp t) hv

/-- Time reversal reverses the tangent as well as the endpoints. -/
theorem reverse (h : SegmentSolution P Q a b F) :
    SegmentSolution P Q b a (fun t => F (1 - t)) := by
  apply h.reparam (ρ := fun t => 1 - t) (v := -1)
  · exact fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  · exact fun t => (hasDerivAt_id' t).const_sub 1
  · exact segPoint_reverse a b
  · simp

/-- Restrict to any two times p and q. The resulting directed subsegment can
have either orientation, and p and q may coincide. -/
theorem restrict (h : SegmentSolution P Q a b F) {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    SegmentSolution P Q (segPoint a b p) (segPoint a b q)
      (fun t => F (p + t * (q - p))) := by
  apply h.reparam (ρ := fun t => p + t * (q - p)) (v := q - p)
  · intro t ht
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hp.1, mul_nonneg ht.1 hq.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hq.2)]
  · intro t
    simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (q - p)).const_add p)
  · intro t
    simp only [segPoint_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  · simp only [segPoint_def, Complex.real_smul, Complex.ofReal_sub]
    ring

theorem transport_between (h : SegmentSolution P Q a b F) {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    SegmentTransport P Q (segPoint a b p) (segPoint a b q) (F p) (F q) := by
  simpa using (h.restrict hp hq).transport

end SegmentSolution

namespace SegmentTransport

theorem reverse (h : SegmentTransport P Q a b X Y) :
    SegmentTransport P Q b a Y X := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  simpa using hF.reverse.transport

theorem reverse_iff : SegmentTransport P Q a b X Y ↔ SegmentTransport P Q b a Y X :=
  ⟨reverse, reverse⟩

theorem unique_start (h : SegmentTransport P Q a b X Z) (k : SegmentTransport P Q a b Y Z) :
    X = Y :=
  h.reverse.unique k.reverse

theorem split (h : SegmentTransport P Q a b X Y) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ Z, SegmentTransport P Q a (segPoint a b t) X Z ∧
      SegmentTransport P Q (segPoint a b t) b Z Y := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  refine ⟨F t, ?_, ?_⟩
  · simpa using hF.transport_between (left_mem_Icc.mpr zero_le_one) ht
  · simpa using hF.transport_between ht (right_mem_Icc.mpr zero_le_one)

/-- On a stationary segment every solution has the same endpoint as its initial value. -/
theorem stationary_iff : SegmentTransport P Q a a X Y ↔ Ordinary a ∧ Y = X := by
  constructor
  · intro h
    exact ⟨h.avoids.start, h.unique (stationary P Q X h.avoids.start)⟩
  · rintro ⟨ha, rfl⟩
    exact stationary P Q _ ha

end SegmentTransport

/-! ## Joining two pieces of the same segment -/

namespace SegmentSolution

/-- Glue two trajectories in the original time coordinate. The derivatives on both
sides of the join are the same because both use the same pulled-back coefficient
and the same matrix there. -/
theorem glue {p : ℝ} {F G : ℝ → Mat4} (hp : p ∈ Icc (0 : ℝ) 1)
    (ha : AvoidsPoles a b) (he : F p = G p)
    (hF : ∀ t ∈ Icc 0 p, HasDerivWithinAt F (segCoeff P Q a b t * F t) (Icc 0 p) t)
    (hG : ∀ t ∈ Icc p 1, HasDerivWithinAt G (segCoeff P Q a b t * G t) (Icc p 1) t) :
    SegmentTransport P Q a b (F 0) (G 1) := by
  let W (t : ℝ) := if t ≤ p then F t else G t
  have eF : EqOn W F (Icc 0 p) := fun _ ht => ite_eq_left ht.2
  have eG : EqOn W G (Icc p 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact (ite_eq_left le_rfl).trans he
    · exact ite_eq_right h.not_ge
  have dF : ∀ t ∈ Icc 0 p, HasDerivWithinAt W (segCoeff P Q a b t * W t) (Icc 0 p) t := by
    intro t ht
    rw [eF ht]
    exact (hF t ht).congr_of_mem (fun _ hx => eF hx) ht
  have dG : ∀ t ∈ Icc p 1, HasDerivWithinAt W (segCoeff P Q a b t * W t) (Icc p 1) t := by
    intro t ht
    rw [eG ht]
    exact (hG t ht).congr_of_mem (fun _ hx => eG hx) ht
  refine ⟨W, ⟨ha, ?_, ?_⟩, eF (left_mem_Icc.mpr hp.1), eG (right_mem_Icc.mpr hp.2)⟩
  · rw [← Icc_union_Icc_eq_Icc hp.1 hp.2, continuousOn_union_iff_of_isClosed
      isClosed_Icc isClosed_Icc]
    exact ⟨fun t ht => (dF t ht).continuousWithinAt, fun t ht => (dG t ht).continuousWithinAt⟩
  · intro t ht
    rcases lt_trichotomy t p with h | h | h
    · exact (dF t ⟨ht.1.le, h.le⟩).hasDerivAt (Icc_mem_nhds ht.1 h)
    · subst t
      have hu := (dF p (right_mem_Icc.mpr hp.1)).union (dG p (left_mem_Icc.mpr hp.2))
      rw [Icc_union_Icc_eq_Icc hp.1 hp.2] at hu
      exact hu.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · exact (dG t ⟨h.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds h ht.2)

end SegmentSolution

namespace SegmentTransport

/-- Reversing the subdivision at an interior time gives genuine segment
transport, including differentiability at the join. -/
theorem join_interior {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (h : SegmentTransport P Q a (segPoint a b p) X Y)
    (k : SegmentTransport P Q (segPoint a b p) b Y Z) :
    SegmentTransport P Q a b X Z := by
  obtain ⟨F, hF, rfl, h₁⟩ := h
  obtain ⟨G, hG, h₀, rfl⟩ := k
  let σ (t : ℝ) := t / p
  let τ (t : ℝ) := (t - p) / (1 - p)
  have hs : 0 < p := hp.1
  have ht : 0 < 1 - p := sub_pos.mpr hp.2
  have ms : MapsTo σ (Icc 0 p) (Icc 0 1) := by
    intro t h
    exact ⟨div_nonneg h.1 hs.le, (div_le_one hs).mpr h.2⟩
  have mt : MapsTo τ (Icc p 1) (Icc 0 1) := by
    intro t h
    exact ⟨div_nonneg (sub_nonneg.mpr h.1) ht.le,
      (div_le_one ht).mpr (sub_le_sub h.2 le_rfl)⟩
  have ds : ∀ t, HasDerivAt σ (1 / p) t :=
    fun t => (hasDerivAt_id' t).div_const p
  have dt : ∀ t, HasDerivAt τ (1 / (1 - p)) t :=
    fun t => ((hasDerivAt_id' t).sub_const p).div_const (1 - p)
  have ps (t : ℝ) : segPoint a (segPoint a b p) (σ t) = segPoint a b t := by
    have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    simp only [segPoint_def, σ, Complex.ofReal_div]
    field_simp
    ring
  have pt (t : ℝ) : segPoint (segPoint a b p) b (τ t) = segPoint a b t := by
    have hpc : (1 : ℂ) - p ≠ 0 := by
      simpa using (Complex.ofReal_ne_zero.mpr ht.ne')
    simp only [segPoint_def, τ, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp
    ring
  have vs : (1 / p) • (segPoint a b p - a) = b - a := by
    simp only [segPoint, add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hs.ne', one_smul]
  have vt : (1 / (1 - p)) • (b - segPoint a b p) = b - a := by
    have he : b - segPoint a b p = (1 - p) • (b - a) := by
      simp only [segPoint_def, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [he, smul_smul, one_div, inv_mul_cancel₀ ht.ne', one_smul]
  have ha : AvoidsPoles a b := by
    intro t h
    rcases le_total t p with htp | hpt
    · rw [← ps]
      exact hF.avoids _ (ms ⟨h.1, htp⟩)
    · rw [← pt]
      exact hG.avoids _ (mt ⟨hpt, h.2⟩)
  have join : (F ∘ σ) p = (G ∘ τ) p := by
    simpa [σ, τ, hs.ne'] using (h₁.trans h₀.symm)
  have whole := SegmentSolution.glue (Ioo_subset_Icc_self hp) ha join
    (fun t hm => hF.reparam_deriv ms hm (ds t) (ps t) vs)
    (fun t hm => hG.reparam_deriv mt hm (dt t) (pt t) vt)
  simpa [σ, τ, ht.ne'] using whole

/-- The segment may also be cut at an endpoint. -/
theorem join (ht : t ∈ Icc (0 : ℝ) 1)
    (h : SegmentTransport P Q a (segPoint a b t) X Y)
    (k : SegmentTransport P Q (segPoint a b t) b Y Z) :
    SegmentTransport P Q a b X Z := by
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · subst t
    rw [segPoint_zero] at h k
    rw [(stationary_iff.mp h).2] at k
    exact k
  rcases ht.2.eq_or_lt with ht₁ | ht₁
  · subst t
    rw [segPoint_one] at h k
    rw [(stationary_iff.mp k).2]
    exact h
  exact join_interior ⟨ht₀, ht₁⟩ h k

theorem split_iff (ht : t ∈ Icc (0 : ℝ) 1) :
    SegmentTransport P Q a b X Y ↔
      ∃ Z, SegmentTransport P Q a (segPoint a b t) X Z ∧
        SegmentTransport P Q (segPoint a b t) b Z Y :=
  ⟨fun h => h.split ht, fun ⟨_, h, k⟩ => join ht h k⟩

end SegmentTransport

/-! ## Polygonal composition and reversal -/

namespace PolygonalTransport

variable {as bs : List ℂ}

theorem nil_iff :
    PolygonalTransport P Q a [] b X Y ↔ SegmentTransport P Q a b X Y := by
  rw [PolygonalTransport]

theorem cons_iff :
    PolygonalTransport P Q a (c :: as) b X Y ↔
      ∃ V, SegmentTransport P Q a c X V ∧ PolygonalTransport P Q c as b V Y := by
  rw [PolygonalTransport]

/-- Concatenation retains the join as an interior vertex. -/
theorem append (h : PolygonalTransport P Q a as b X Y)
    (k : PolygonalTransport P Q b bs c Y Z) :
    PolygonalTransport P Q a (as ++ b :: bs) c X Z := by
  induction as generalizing a X with
  | nil =>
    exact cons_iff.mpr ⟨Y, nil_iff.mp h, k⟩
  | cons w ws ih =>
    obtain ⟨W, hw, hws⟩ := cons_iff.mp h
    exact cons_iff.mpr ⟨W, hw, ih hws⟩

/-- Every realization of a concatenation has a value at its join. -/
theorem decompose (h : PolygonalTransport P Q a (as ++ b :: bs) c X Z) :
    ∃ Y, PolygonalTransport P Q a as b X Y ∧ PolygonalTransport P Q b bs c Y Z := by
  induction as generalizing a X with
  | nil =>
    obtain ⟨Y, h₁, h₂⟩ := cons_iff.mp h
    exact ⟨Y, nil_iff.mpr h₁, h₂⟩
  | cons w ws ih =>
    obtain ⟨W, hw, hws⟩ := cons_iff.mp h
    obtain ⟨Y, h₁, h₂⟩ := ih hws
    exact ⟨Y, cons_iff.mpr ⟨W, hw, h₁⟩, h₂⟩

theorem append_iff :
    PolygonalTransport P Q a (as ++ b :: bs) c X Z ↔
      ∃ Y, PolygonalTransport P Q a as b X Y ∧ PolygonalTransport P Q b bs c Y Z :=
  ⟨decompose, fun ⟨_, h, k⟩ => h.append k⟩

theorem reverse (h : PolygonalTransport P Q a as b X Y) :
    PolygonalTransport P Q b as.reverse a Y X := by
  induction as generalizing a X with
  | nil => exact nil_iff.mpr (nil_iff.mp h).reverse
  | cons w ws ih =>
    obtain ⟨W, hw, hws⟩ := cons_iff.mp h
    rw [List.reverse_cons]
    exact (ih hws).append (nil_iff.mpr hw.reverse)

theorem reverse_iff :
    PolygonalTransport P Q a as b X Y ↔ PolygonalTransport P Q b as.reverse a Y X :=
  ⟨reverse, fun h => by simpa using h.reverse⟩

theorem unique (h : PolygonalTransport P Q a as b X Y)
    (k : PolygonalTransport P Q a as b X Z) : Y = Z := by
  induction as generalizing a X with
  | nil => exact (nil_iff.mp h).unique (nil_iff.mp k)
  | cons w ws ih =>
    obtain ⟨W, hw, hws⟩ := cons_iff.mp h
    obtain ⟨W', kw, kws⟩ := cons_iff.mp k
    obtain rfl := hw.unique kw
    exact ih hws kws

theorem unique_start (h : PolygonalTransport P Q a as b X Z)
    (k : PolygonalTransport P Q a as b Y Z) : X = Y :=
  h.reverse.unique k.reverse

theorem mul_const (h : PolygonalTransport P Q a as b X Y) (D : Mat4) :
    PolygonalTransport P Q a as b (X * D) (Y * D) := by
  induction as generalizing a X with
  | nil => exact nil_iff.mpr ((nil_iff.mp h).mul_const D)
  | cons w ws ih =>
    obtain ⟨W, hw, hws⟩ := cons_iff.mp h
    exact cons_iff.mpr ⟨W * D, hw.mul_const D, ih hws⟩

theorem add (h : PolygonalTransport P Q a as b X Y)
    (k : PolygonalTransport P Q a as b U V) :
    PolygonalTransport P Q a as b (X + U) (Y + V) := by
  induction as generalizing a X U with
  | nil => exact nil_iff.mpr ((nil_iff.mp h).add (nil_iff.mp k))
  | cons w ws ih =>
    obtain ⟨W, hw, hws⟩ := cons_iff.mp h
    obtain ⟨W', kw, kws⟩ := cons_iff.mp k
    exact cons_iff.mpr ⟨W + W', hw.add kw, ih hws kws⟩

/-- Reversing a path with an admissible initial matrix and immediately
retracing it returns that matrix. -/
theorem backtrack (h : PolygonalTransport P Q a as b X Y) :
    PolygonalTransport P Q a (as ++ b :: as.reverse) a X X :=
  h.append h.reverse

theorem backtrack_unique (h : PolygonalTransport P Q a (as ++ b :: as.reverse) a X Y) :
    X = Y := by
  obtain ⟨W, h₁, h₂⟩ := decompose h
  exact h₁.reverse.unique h₂

/-- The two transports through an adjoining backtrack can be shortened. -/
theorem cancel_middle {w : ℂ} {cs : List ℂ}
    (h : PolygonalTransport P Q a (as ++ b :: bs.reverse) w X Y)
    (k : PolygonalTransport P Q w (bs ++ b :: cs) c Y Z) :
    PolygonalTransport P Q a (as ++ b :: cs) c X Z := by
  obtain ⟨H, h₁, h₂⟩ := decompose h
  obtain ⟨K, k₁, k₂⟩ := decompose k
  obtain rfl := h₂.unique_start k₁.reverse
  exact h₁.append k₂

end PolygonalTransport

/-- Two arbitrary consecutive segments compose to a path with one interior vertex. -/
theorem SegmentTransport.comp (h : SegmentTransport P Q a b X Y)
    (k : SegmentTransport P Q b c Y Z) :
    PolygonalTransport P Q a [b] c X Z :=
  PolygonalTransport.cons_iff.mpr ⟨Y, h, PolygonalTransport.nil_iff.mpr k⟩

theorem SegmentTransport.comp_iff :
    PolygonalTransport P Q a [b] c X Z ↔
      ∃ Y, SegmentTransport P Q a b X Y ∧ SegmentTransport P Q b c Y Z := by
  simp only [PolygonalTransport]

/-- Inserting a vertex on a segment does not change the transport relation. -/
theorem SegmentTransport.subdivision_iff (ht : t ∈ Icc (0 : ℝ) 1) :
    PolygonalTransport P Q a [segPoint a b t] b X Y ↔ SegmentTransport P Q a b X Y := by
  rw [SegmentTransport.comp_iff, SegmentTransport.split_iff ht]

/-! ## Loop transport and the product relation -/

namespace LoopTransport

variable {x y z : ℂ}

/-- Expand a loop into its four directed edges and three internal values. -/
theorem edges_iff :
    LoopTransport P Q x y X Y ↔
      ∃ L D R, SegmentTransport P Q u x X L ∧ SegmentTransport P Q x d L D ∧
        SegmentTransport P Q d y D R ∧ SegmentTransport P Q y u R Y := by
  unfold LoopTransport
  simp only [PolygonalTransport]
  constructor
  · rintro ⟨L, hL, D, hD, R, hR, hY⟩
    exact ⟨L, D, R, hL, hD, hR, hY⟩
  · rintro ⟨L, D, R, hL, hD, hR, hY⟩
    exact ⟨L, hL, D, hD, R, hR, hY⟩

/-- Comparison of two upper-to-lower paths with the same terminal matrix. -/
theorem comparison_iff :
    LoopTransport P Q x y X Y ↔
      ∃ D, PolygonalTransport P Q u [x] d X D ∧ PolygonalTransport P Q u [y] d Y D := by
  unfold LoopTransport
  rw [show [x,d,y] = [x] ++ d :: [y] by rfl, PolygonalTransport.append_iff]
  exact exists_congr fun D => and_congr_right fun _ => PolygonalTransport.reverse_iff

theorem reverse (h : LoopTransport P Q x y X Y) : LoopTransport P Q y x Y X := by
  obtain ⟨D, h₁, h₂⟩ := comparison_iff.mp h
  exact comparison_iff.mpr ⟨D, h₂, h₁⟩

theorem unique (h : LoopTransport P Q x y X Y) (k : LoopTransport P Q x y X Z) :
    Y = Z :=
  PolygonalTransport.unique h k

theorem unique_start (h : LoopTransport P Q x y X Z) (k : LoopTransport P Q x y Y Z) :
    X = Y :=
  h.reverse.unique k.reverse

theorem mul_const (h : LoopTransport P Q x y X Y) (D : Mat4) :
    LoopTransport P Q x y (X * D) (Y * D) :=
  PolygonalTransport.mul_const h D

/-- The two middle paths traverse the same edges in opposite directions.
Uniqueness allows us to cancel them. -/
theorem trans (h : LoopTransport P Q x y X Y) (k : LoopTransport P Q y z Y Z) :
    LoopTransport P Q x z X Z :=
  PolygonalTransport.cancel_middle (as := [x]) (bs := [y]) (cs := [z]) (b := d) h k

theorem self_eq (h : LoopTransport P Q x x X Y) : X = Y := by
  obtain ⟨D, h₁, h₂⟩ := comparison_iff.mp h
  exact h₁.unique_start h₂

/-- For right monodromy, the endomorphism of the second loop appears on the left
of the first one. This follows by changing the second trajectory's initial data. -/
theorem compose_right {M N : Mat4} (h : LoopTransport P Q x y X (X * M))
    (k : LoopTransport P Q y z X (X * N)) : LoopTransport P Q x z X (X * (N * M)) := by
  rw [← mul_assoc]
  exact h.trans (k.mul_const M)

end LoopTransport

namespace LoopRealization

variable {M₀ M₁ MInf : Mat4}

/-- The cyclic product identity follows from the ODE transports alone. -/
theorem product (h : LoopRealization P Q X M₀ M₁ MInf) :
    MInf * (M₁ * M₀) = 1 := by
  have he := ((h.aroundZero.compose_right h.aroundOne).compose_right h.aroundInfinity).self_eq
  apply h.initial.mul_left_cancel
  rw [mul_one]
  exact he.symm

/-- Equivalent product in the ordering A, B, C of the explicit matrices. -/
theorem product_cyclic (h : LoopRealization P Q X M₀ M₁ MInf) :
    M₁ * M₀ * MInf = 1 :=
  mul_eq_one_comm.mp h.product

/-- All three monodromy matrices are invertible without building this fact into
the realization predicate. -/
theorem units (h : LoopRealization P Q X M₀ M₁ MInf) :
    IsUnit M₀ ∧ IsUnit M₁ ∧ IsUnit MInf := by
  have hunit : IsUnit (MInf * (M₁ * M₀)) := h.product.symm ▸ isUnit_one
  obtain ⟨hI, h'⟩ := IsUnit.mul_iff.mp hunit
  obtain ⟨h₁, h₀⟩ := IsUnit.mul_iff.mp h'
  exact ⟨h₀, h₁, hI⟩

theorem unique (h : LoopRealization P Q X M₀ M₁ MInf)
    (k : LoopRealization P Q X U V Z) :
    M₀ = U ∧ M₁ = V ∧ MInf = Z :=
  ⟨h.initial.mul_left_cancel (h.aroundZero.unique k.aroundZero),
   h.initial.mul_left_cancel (h.aroundOne.unique k.aroundOne),
   h.initial.mul_left_cancel (h.aroundInfinity.unique k.aroundInfinity)⟩

/-- Right multiplication of the initial frame realizes simultaneous conjugation. -/
theorem changeBasis (h : LoopRealization P Q X M₀ M₁ MInf) (D : Mat4ˣ) :
    LoopRealization P Q (X * D.val)
      ((D⁻¹).val * M₀ * D.val) ((D⁻¹).val * M₁ * D.val) ((D⁻¹).val * MInf * D.val) := by
  have aux {S : Mat4} {x y : ℂ} (hs : LoopTransport P Q x y X (X * S)) :
      LoopTransport P Q x y (X * D.val) (X * D.val * ((D⁻¹).val * S * D.val)) := by
    simpa only [mul_assoc, Units.mul_inv_cancel_left] using hs.mul_const D.val
  exact ⟨h.initial.mul D.isUnit, aux h.aroundZero, aux h.aroundOne, aux h.aroundInfinity⟩

end LoopRealization

/-! ## Invertibility and the three crossing matrices -/

/-- The right kernels at the two endpoints agree. A vector can equivalently
be tested by the matrix whose columns all equal that vector. -/
theorem PolygonalTransport.right_eq_iff {as : List ℂ}
    (h : PolygonalTransport P Q a as b X Y) (D E : Mat4) :
    X * D = X * E ↔ Y * D = Y * E := by
  constructor
  · intro he
    have hD := h.mul_const D
    rw [he] at hD
    exact hD.unique (h.mul_const E)
  · intro he
    have hD := h.mul_const D
    rw [he] at hD
    exact hD.unique_start (h.mul_const E)

/-- Left regularity is equivalent to invertibility for finite square matrices
over a field. Uniqueness in both directions transfers it between endpoints. -/
theorem PolygonalTransport.isUnit_iff {as : List ℂ}
    (h : PolygonalTransport P Q a as b X Y) : IsUnit X ↔ IsUnit Y := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.mulVec_injective_iff_isUnit,
    ← Matrix.isLeftRegular_iff_mulVec_injective, ← Matrix.isLeftRegular_iff_mulVec_injective]
  exact ⟨fun hx _ _ he => hx ((h.right_eq_iff _ _).mpr he),
    fun hy _ _ he => hy ((h.right_eq_iff _ _).mp he)⟩

theorem SegmentTransport.isUnit_iff (h : SegmentTransport P Q a b X Y) :
    IsUnit X ↔ IsUnit Y :=
  (PolygonalTransport.nil_iff.mpr h).isUnit_iff

theorem SegmentSolution.isUnit_at {F : ℝ → Mat4} (h : SegmentSolution P Q a b F)
    (hi : IsUnit (F 0)) (ht : t ∈ Icc (0 : ℝ) 1) : IsUnit (F t) :=
  (h.transport_between (left_mem_Icc.mpr zero_le_one) ht).isUnit_iff.mp hi

/-- Three upper-to-lower paths with a common endpoint determine the jumps.
The first crossing is normalized to the identity. -/
structure CrossingData (P Q X D Jm Jr : Mat4) : Prop where
  initial : IsUnit X
  terminal : IsUnit D
  left : PolygonalTransport P Q u [l] d X D
  middle : PolygonalTransport P Q u [m] d (X * Jm) D
  right : PolygonalTransport P Q u [r] d (X * Jr) D

variable {M₀ M₁ MInf : Mat4}

/-- Cancellation at the lower vertex gives the two jumps in the chosen frame.
The order of the factors in the last jump comes from composition of paths. -/
theorem LoopRealization.crossings (h : LoopRealization P Q X M₀ M₁ MInf) :
    ∃ D, CrossingData P Q X D M₀ (M₁ * M₀) := by
  obtain ⟨D, hL, hM⟩ := LoopTransport.comparison_iff.mp h.aroundZero
  obtain ⟨D', hL', hR⟩ := LoopTransport.comparison_iff.mp
    (h.aroundZero.compose_right h.aroundOne)
  obtain rfl := hL.unique hL'
  exact ⟨D, h.initial, hL.isUnit_iff.mp h.initial, hL, hM, hR⟩

/-- The three path conditions suffice for the original loops whenever the
matrices satisfy their cyclic product identity. -/
theorem CrossingData.realizes (h : CrossingData P Q X Y M₀ (M₁ * M₀))
    (hprod : MInf * (M₁ * M₀) = 1) : LoopRealization P Q X M₀ M₁ MInf := by
  have h₀ := h.left.isUnit_iff.mpr h.terminal
  have hM := (IsUnit.mul_iff.mp (h.middle.isUnit_iff.mpr h.terminal)).2
  have hI := mul_eq_one_comm.mp hprod
  have hs : (X * M₀) * (hM.unit⁻¹).val = X := by
    rw [mul_assoc, hM.mul_val_inv, mul_one]
  have ht : X * (M₁ * M₀) * (hM.unit⁻¹).val = X * M₁ := by
    rw [mul_assoc, mul_assoc, hM.mul_val_inv, mul_one]
  have hu : X * (M₁ * M₀) * MInf = X := by
    rw [mul_assoc, hI, mul_one]
  have hm := h.middle.mul_const (hM.unit⁻¹).val
  have hr := h.right.mul_const (hM.unit⁻¹).val
  have hi := h.right.mul_const MInf
  rw [hs] at hm
  rw [ht] at hr
  rw [hu] at hi
  exact ⟨h₀, LoopTransport.comparison_iff.mpr ⟨Y, h.left, h.middle⟩,
    LoopTransport.comparison_iff.mpr ⟨_, hm, hr⟩,
    LoopTransport.comparison_iff.mpr ⟨_, hi, h.left.mul_const MInf⟩⟩

theorem realization_iff_crossings :
    LoopRealization P Q X M₀ M₁ MInf ↔
      MInf * (M₁ * M₀) = 1 ∧ ∃ D, CrossingData P Q X D M₀ (M₁ * M₀) :=
  ⟨fun h => ⟨h.product, h.crossings⟩, fun ⟨hprod, _, h⟩ => h.realizes hprod⟩

/-- If two analytic frames agree with the upper and lower initial values,
their comparison at a crossing is forced by transport on that two-edge path. -/
theorem crossing_of_frames {x : ℂ} {D J : Mat4} {Wup Wdn : ℂ → Mat4}
    (h : PolygonalTransport P Q u [x] d (X * J) D)
    (hup : Wup u = X) (hdn : Wdn d = D)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Wup
      (fuchs P Q (segPoint u x t) * Wup (segPoint u x t)) (segPoint u x t))
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Wdn
      (fuchs P Q (segPoint d x t) * Wdn (segPoint d x t)) (segPoint d x t)) :
    Wdn x = Wup x * J := by
  obtain ⟨Z, hz, hd⟩ := SegmentTransport.comp_iff.mp h
  have h₁ := (SegmentTransport.of_complex hz.avoids hU).mul_const J
  have h₂ := SegmentTransport.of_complex hd.avoids.reverse hD
  rw [hup] at h₁
  rw [hdn] at h₂
  exact (h₂.unique hd.reverse).trans (hz.unique h₁)

/-- Necessary compatibility in the cyclic order fixed by the three loops. -/
theorem LoopRealization.compatible
    (h : LoopRealization P Q X M₀ M₁ MInf) : CompatibleMonodromy M₁ M₀ MInf :=
  ⟨h.units.2.1, h.units.1, h.units.2.2, h.product_cyclic⟩

end Hilbert21
