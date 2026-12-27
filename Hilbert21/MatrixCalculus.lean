module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Calculus of rank-four fundamental matrices

The variable can be real (transport) or complex (local holomorphic frames).
The matrix norm is the maximum absolute row sum. The column norm is the
supremum of the component norms. No particular residues are assumed.
-/

@[expose] public noncomputable section

namespace Hilbert21

open scoped Matrix Matrix.Norms.Operator

/-- Matrices of the rank-four system, acting on the left. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- A single column of a fundamental matrix. -/
abbrev Vec := Fin 4 → ℂ

/-! ### Matrices, columns and entries

The operator norm on matrices and the product norm on families of columns
give the same topology. A continuous linear equivalence transports the
derivative between these two normed spaces.
-/

/-- Assemble a matrix from its columns in the supplied order. -/
def matOfCols (v : Fin 4 → Vec) : Mat := Matrix.of (fun i j => v j i)

@[simp] theorem matOfCols_apply (v : Fin 4 → Vec) (i j : Fin 4) :
    matOfCols v i j = v j i := rfl

@[simp] theorem col_matOfCols (v : Fin 4 → Vec) (j : Fin 4) :
    (matOfCols v).col j = v j := rfl

@[simp] theorem matOfCols_col (A : Mat) : matOfCols A.col = A := rfl

/-- View a matrix with the operator norm as a family of columns. -/
def matColsEquiv (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] :
    Mat ≃L[𝕜] (Fin 4 → Vec) where
  toLinearEquiv := Matrix.colLinearEquiv (Fin 4) (Fin 4) 𝕜 ℂ
  continuous_toFun := (continuous_id : Continuous (fun A : Mat => A)).matrixCol
  continuous_invFun := continuous_matrix fun i j => continuous_apply_apply j i

@[simp] theorem matColsEquiv_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (A : Mat) : matColsEquiv 𝕜 A = A.col := rfl

@[simp] theorem matColsEquiv_symm_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (v : Fin 4 → Vec) :
    (matColsEquiv 𝕜).symm v = matOfCols v := rfl

section MatContinuity

variable {X : Type*} [TopologicalSpace X] {A B : X → Mat} {s : Set X} {x : X}

theorem continuousOn_mat_entry_iff :
    ContinuousOn A s ↔ ∀ i j, ContinuousOn (fun t => A t i j) s := by
  change ContinuousOn (fun t i j => A t i j) s ↔ _
  simp only [continuousOn_pi]

theorem continuousOn_mat_col_iff :
    ContinuousOn A s ↔ ∀ j, ContinuousOn (fun t => (A t).col j) s := by
  rw [continuousOn_mat_entry_iff, forall_comm]
  exact forall_congr' fun _ => continuousOn_pi.symm

theorem continuousAt_mat_entry_iff :
    ContinuousAt A x ↔ ∀ i j, ContinuousAt (fun t => A t i j) x := by
  change ContinuousAt (fun t i j => A t i j) x ↔ _
  simp only [continuousAt_pi]

theorem continuousAt_mat_col_iff :
    ContinuousAt A x ↔ ∀ j, ContinuousAt (fun t => (A t).col j) x := by
  rw [continuousAt_mat_entry_iff, forall_comm]
  exact forall_congr' fun _ => continuousAt_pi.symm

theorem continuousWithinAt_mat_entry_iff :
    ContinuousWithinAt A s x ↔ ∀ i j, ContinuousWithinAt (fun t => A t i j) s x := by
  change ContinuousWithinAt (fun t i j => A t i j) s x ↔ _
  simp only [continuousWithinAt_pi]

theorem continuousWithinAt_mat_col_iff :
    ContinuousWithinAt A s x ↔ ∀ j, ContinuousWithinAt (fun t => (A t).col j) s x := by
  rw [continuousWithinAt_mat_entry_iff, forall_comm]
  exact forall_congr' fun _ => continuousWithinAt_pi.symm

theorem continuousOn_mat_col (hA : ContinuousOn A s) (j : Fin 4) :
    ContinuousOn (fun t => (A t).col j) s :=
  continuousOn_mat_col_iff.mp hA j

theorem continuousOn_mat_entry (hA : ContinuousOn A s) (i j : Fin 4) :
    ContinuousOn (fun t => A t i j) s :=
  continuousOn_mat_entry_iff.mp hA i j

theorem continuousOn_matOfCols {v : Fin 4 → X → Vec} (hv : ∀ j, ContinuousOn (v j) s) :
    ContinuousOn (fun t => matOfCols (fun j => v j t)) s :=
  continuousOn_mat_col_iff.mpr hv

theorem continuousOn_mat_mul (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun t => A t * B t) s :=
  hA.mul hB

theorem continuousOn_mat_mulVec {v : X → Vec} (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t => A t *ᵥ v t) s := by
  have hB : ContinuousOn (fun t => matOfCols (fun _ => v t)) s :=
    continuousOn_mat_col_iff.mpr (fun _ => hv)
  exact continuousOn_mat_col (continuousOn_mat_mul hA hB) 0

end MatContinuity

section MatDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {s : Set 𝕜} {x : 𝕜} {A B : 𝕜 → Mat} {A' B' : Mat}
variable {u : 𝕜 → Vec} {u' : Vec} {c : 𝕜 → ℂ} {c' : ℂ}

/-- Columnwise differentiation on an arbitrary subset, including boundary points. -/
theorem hasDerivWithinAt_mat_col_iff :
    HasDerivWithinAt A A' s x ↔
      ∀ j, HasDerivWithinAt (fun t => (A t).col j) (A'.col j) s x := by
  constructor
  · intro h
    exact hasDerivWithinAt_pi.mp ((matColsEquiv 𝕜).hasFDerivAt.comp_hasDerivWithinAt x h)
  · intro h
    have hc : HasDerivWithinAt (fun t => (A t).col) A'.col s x := hasDerivWithinAt_pi.mpr h
    exact (matColsEquiv 𝕜).symm.hasFDerivAt.comp_hasDerivWithinAt x hc

theorem hasDerivAt_mat_col_iff :
    HasDerivAt A A' x ↔ ∀ j, HasDerivAt (fun t => (A t).col j) (A'.col j) x := by
  simpa only [hasDerivWithinAt_univ] using
    (hasDerivWithinAt_mat_col_iff (A := A) (A' := A') (s := Set.univ) (x := x))

theorem hasDerivWithinAt_mat_entry_iff :
    HasDerivWithinAt A A' s x ↔ ∀ i j, HasDerivWithinAt (fun t => A t i j) (A' i j) s x := by
  rw [hasDerivWithinAt_mat_col_iff, forall_comm]
  exact forall_congr' fun _ => hasDerivWithinAt_pi

theorem hasDerivWithinAt_mat_entry (hA : HasDerivWithinAt A A' s x) (i j : Fin 4) :
    HasDerivWithinAt (fun t => A t i j) (A' i j) s x :=
  hasDerivWithinAt_mat_entry_iff.mp hA i j

theorem hasDerivWithinAt_mat_col (hA : HasDerivWithinAt A A' s x) (j : Fin 4) :
    HasDerivWithinAt (fun t => (A t).col j) (A'.col j) s x :=
  hasDerivWithinAt_mat_col_iff.mp hA j

theorem hasDerivWithinAt_matOfCols {v : Fin 4 → 𝕜 → Vec} {w : Fin 4 → Vec}
    (hv : ∀ j, HasDerivWithinAt (v j) (w j) s x) :
    HasDerivWithinAt (fun t => matOfCols (fun j => v j t)) (matOfCols w) s x :=
  hasDerivWithinAt_mat_col_iff.mpr hv

theorem hasDerivAt_mat_entry_iff :
    HasDerivAt A A' x ↔ ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) x := by
  rw [hasDerivAt_mat_col_iff, forall_comm]
  exact forall_congr' fun _ => hasDerivAt_pi

theorem hasDerivAt_mat_entry (hA : HasDerivAt A A' x) (i j : Fin 4) :
    HasDerivAt (fun t => A t i j) (A' i j) x :=
  hasDerivAt_mat_entry_iff.mp hA i j

theorem hasDerivAt_mat_col (hA : HasDerivAt A A' x) (j : Fin 4) :
    HasDerivAt (fun t => (A t).col j) (A'.col j) x :=
  hasDerivAt_mat_col_iff.mp hA j

theorem hasDerivAt_matOfCols {v : Fin 4 → 𝕜 → Vec} {w : Fin 4 → Vec}
    (hv : ∀ j, HasDerivAt (v j) (w j) x) :
    HasDerivAt (fun t => matOfCols (fun j => v j t)) (matOfCols w) x :=
  hasDerivAt_mat_col_iff.mpr hv

theorem differentiableAt_mat_col_iff :
    DifferentiableAt 𝕜 A x ↔ ∀ j, DifferentiableAt 𝕜 (fun t => (A t).col j) x :=
  ((matColsEquiv 𝕜).comp_differentiableAt_iff (f := A)).symm.trans
    differentiableAt_pi

theorem differentiableAt_mat_entry_iff :
    DifferentiableAt 𝕜 A x ↔ ∀ i j, DifferentiableAt 𝕜 (fun t => A t i j) x := by
  rw [differentiableAt_mat_col_iff, forall_comm]
  exact forall_congr' fun _ => differentiableAt_pi

theorem differentiableWithinAt_mat_col_iff :
    DifferentiableWithinAt 𝕜 A s x ↔ ∀ j, DifferentiableWithinAt 𝕜 (fun t => (A t).col j) s x :=
  ((matColsEquiv 𝕜).comp_differentiableWithinAt_iff (f := A)).symm.trans
    differentiableWithinAt_pi

theorem differentiableWithinAt_mat_entry_iff :
    DifferentiableWithinAt 𝕜 A s x ↔ ∀ i j, DifferentiableWithinAt 𝕜 (fun t => A t i j) s x := by
  rw [differentiableWithinAt_mat_col_iff, forall_comm]
  exact forall_congr' fun _ => differentiableWithinAt_pi

theorem differentiableOn_mat_col_iff :
    DifferentiableOn 𝕜 A s ↔ ∀ j, DifferentiableOn 𝕜 (fun t => (A t).col j) s :=
  ((matColsEquiv 𝕜).comp_differentiableOn_iff (f := A)).symm.trans
    differentiableOn_pi

theorem differentiableOn_mat_entry_iff :
    DifferentiableOn 𝕜 A s ↔ ∀ i j, DifferentiableOn 𝕜 (fun t => A t i j) s := by
  rw [differentiableOn_mat_col_iff, forall_comm]
  exact forall_congr' fun _ => differentiableOn_pi

theorem differentiableOn_mat_entry (hA : DifferentiableOn 𝕜 A s) (i j : Fin 4) :
    DifferentiableOn 𝕜 (fun t => A t i j) s :=
  differentiableOn_mat_entry_iff.mp hA i j

theorem differentiableOn_mat_col (hA : DifferentiableOn 𝕜 A s) (j : Fin 4) :
    DifferentiableOn 𝕜 (fun t => (A t).col j) s :=
  differentiableOn_mat_col_iff.mp hA j

theorem differentiableOn_matOfCols {v : Fin 4 → 𝕜 → Vec}
    (hv : ∀ j, DifferentiableOn 𝕜 (v j) s) :
    DifferentiableOn 𝕜 (fun t => matOfCols (fun j => v j t)) s :=
  differentiableOn_mat_col_iff.mpr hv

theorem deriv_mat_col (hA : DifferentiableAt 𝕜 A x) (j : Fin 4) :
    deriv (fun t => (A t).col j) x = (deriv A x).col j :=
  (hasDerivAt_mat_col hA.hasDerivAt j).deriv

theorem deriv_mat_entry (hA : DifferentiableAt 𝕜 A x) (i j : Fin 4) :
    deriv (fun t => A t i j) x = deriv A x i j :=
  (hasDerivAt_mat_entry hA.hasDerivAt i j).deriv

theorem derivWithin_mat_col (hA : DifferentiableWithinAt 𝕜 A s x)
    (hs : UniqueDiffWithinAt 𝕜 s x) (j : Fin 4) :
    derivWithin (fun t => (A t).col j) s x = (derivWithin A s x).col j :=
  (hasDerivWithinAt_mat_col hA.hasDerivWithinAt j).derivWithin hs

theorem derivWithin_mat_entry (hA : DifferentiableWithinAt 𝕜 A s x)
    (hs : UniqueDiffWithinAt 𝕜 s x) (i j : Fin 4) :
    derivWithin (fun t => A t i j) s x = derivWithin A s x i j :=
  (hasDerivWithinAt_mat_entry hA.hasDerivWithinAt i j).derivWithin hs

/-! ### Algebra rules for matrix curves

The scalar coefficient may be complex even when the variable is real.
In a product the order of the factors is retained in both summands.
-/

theorem hasDerivAt_mat_add (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun t => A t + B t) (A' + B') x :=
  hA.add hB

theorem hasDerivWithinAt_mat_add
    (hA : HasDerivWithinAt A A' s x) (hB : HasDerivWithinAt B B' s x) :
    HasDerivWithinAt (fun t => A t + B t) (A' + B') s x :=
  hA.add hB

theorem differentiableOn_mat_add (hA : DifferentiableOn 𝕜 A s) (hB : DifferentiableOn 𝕜 B s) :
    DifferentiableOn 𝕜 (fun t => A t + B t) s :=
  hA.add hB

theorem hasDerivAt_mat_sub (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun t => A t - B t) (A' - B') x :=
  hA.sub hB

theorem hasDerivWithinAt_mat_sub
    (hA : HasDerivWithinAt A A' s x) (hB : HasDerivWithinAt B B' s x) :
    HasDerivWithinAt (fun t => A t - B t) (A' - B') s x :=
  hA.sub hB

theorem differentiableOn_mat_sub (hA : DifferentiableOn 𝕜 A s) (hB : DifferentiableOn 𝕜 B s) :
    DifferentiableOn 𝕜 (fun t => A t - B t) s :=
  hA.sub hB

theorem hasDerivAt_mat_smul (hc : HasDerivAt c c' x) (hA : HasDerivAt A A' x) :
    HasDerivAt (fun t => c t • A t) (c x • A' + c' • A x) x :=
  hc.smul hA

theorem hasDerivWithinAt_mat_smul
    (hc : HasDerivWithinAt c c' s x) (hA : HasDerivWithinAt A A' s x) :
    HasDerivWithinAt (fun t => c t • A t) (c x • A' + c' • A x) s x :=
  hc.smul hA

theorem differentiableOn_mat_smul (hc : DifferentiableOn 𝕜 c s) (hA : DifferentiableOn 𝕜 A s) :
    DifferentiableOn 𝕜 (fun t => c t • A t) s :=
  hc.smul hA

theorem hasDerivAt_mat_smul_const (hc : HasDerivAt c c' x) (M : Mat) :
    HasDerivAt (fun t => c t • M) (c' • M) x :=
  hc.smul_const M

theorem hasDerivWithinAt_mat_smul_const (hc : HasDerivWithinAt c c' s x) (M : Mat) :
    HasDerivWithinAt (fun t => c t • M) (c' • M) s x :=
  hc.smul_const M

theorem differentiableOn_mat_smul_const (hc : DifferentiableOn 𝕜 c s) (M : Mat) :
    DifferentiableOn 𝕜 (fun t => c t • M) s :=
  hc.smul_const M

theorem hasDerivAt_mat_const_smul (z : ℂ) (hA : HasDerivAt A A' x) :
    HasDerivAt (fun t => z • A t) (z • A') x :=
  hA.const_smul z

theorem hasDerivWithinAt_mat_const_smul (z : ℂ) (hA : HasDerivWithinAt A A' s x) :
    HasDerivWithinAt (fun t => z • A t) (z • A') s x :=
  hA.const_smul z

theorem differentiableOn_mat_const_smul (z : ℂ) (hA : DifferentiableOn 𝕜 A s) :
    DifferentiableOn 𝕜 (fun t => z • A t) s :=
  hA.const_smul z

theorem hasDerivAt_mat_mul (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun t => A t * B t) (A' * B x + A x * B') x :=
  hA.mul hB

theorem hasDerivWithinAt_mat_mul
    (hA : HasDerivWithinAt A A' s x) (hB : HasDerivWithinAt B B' s x) :
    HasDerivWithinAt (fun t => A t * B t) (A' * B x + A x * B') s x :=
  hA.mul hB

theorem differentiableOn_mat_mul (hA : DifferentiableOn 𝕜 A s) (hB : DifferentiableOn 𝕜 B s) :
    DifferentiableOn 𝕜 (fun t => A t * B t) s :=
  hA.mul hB

theorem hasDerivAt_mat_const_mul (M : Mat) (hA : HasDerivAt A A' x) :
    HasDerivAt (fun t => M * A t) (M * A') x :=
  hA.const_mul M

theorem hasDerivWithinAt_mat_const_mul (M : Mat) (hA : HasDerivWithinAt A A' s x) :
    HasDerivWithinAt (fun t => M * A t) (M * A') s x :=
  hA.const_mul M

theorem differentiableOn_mat_const_mul (M : Mat) (hA : DifferentiableOn 𝕜 A s) :
    DifferentiableOn 𝕜 (fun t => M * A t) s :=
  hA.const_mul M

theorem hasDerivAt_mat_mul_const (hA : HasDerivAt A A' x) (M : Mat) :
    HasDerivAt (fun t => A t * M) (A' * M) x :=
  hA.mul_const M

theorem hasDerivWithinAt_mat_mul_const (hA : HasDerivWithinAt A A' s x) (M : Mat) :
    HasDerivWithinAt (fun t => A t * M) (A' * M) s x :=
  hA.mul_const M

theorem differentiableOn_mat_mul_const (hA : DifferentiableOn 𝕜 A s) (M : Mat) :
    DifferentiableOn 𝕜 (fun t => A t * M) s :=
  hA.mul_const M

/-! ### Matrix-vector products and column equations -/

/-- Repeating one vector as all four columns allows us to use the matrix
product rule without choosing a basis of continuous linear maps. -/
theorem hasDerivWithinAt_mat_mulVec (hA : HasDerivWithinAt A A' s x)
    (hu : HasDerivWithinAt u u' s x) :
    HasDerivWithinAt (fun t => A t *ᵥ u t) (A' *ᵥ u x + A x *ᵥ u') s x := by
  have hB : HasDerivWithinAt (fun t => matOfCols (fun _ => u t)) (matOfCols (fun _ => u')) s x :=
    hasDerivWithinAt_mat_col_iff.mpr (fun _ => hu)
  exact hasDerivWithinAt_mat_col (hasDerivWithinAt_mat_mul hA hB) 0

theorem hasDerivAt_mat_mulVec (hA : HasDerivAt A A' x) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun t => A t *ᵥ u t) (A' *ᵥ u x + A x *ᵥ u') x :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_mat_mulVec hA.hasDerivWithinAt hu.hasDerivWithinAt)

theorem differentiableOn_mat_mulVec (hA : DifferentiableOn 𝕜 A s) (hu : DifferentiableOn 𝕜 u s) :
    DifferentiableOn 𝕜 (fun t => A t *ᵥ u t) s :=
  fun t ht => (hasDerivWithinAt_mat_mulVec (hA t ht).hasDerivWithinAt
    (hu t ht).hasDerivWithinAt).differentiableWithinAt

theorem hasDerivAt_mat_mulVec_const (hA : HasDerivAt A A' x) (v : Vec) :
    HasDerivAt (fun t => A t *ᵥ v) (A' *ᵥ v) x := by
  simpa only [Matrix.mulVec_zero, add_zero] using
    hasDerivAt_mat_mulVec hA (hasDerivAt_const x v)

theorem hasDerivAt_mat_const_mulVec (M : Mat) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun t => M *ᵥ u t) (M *ᵥ u') x := by
  simpa only [Matrix.zero_mulVec, zero_add] using
    hasDerivAt_mat_mulVec (hasDerivAt_const x M) hu

theorem hasDerivWithinAt_mat_mulVec_const (hA : HasDerivWithinAt A A' s x) (v : Vec) :
    HasDerivWithinAt (fun t => A t *ᵥ v) (A' *ᵥ v) s x := by
  simpa only [Matrix.mulVec_zero, add_zero] using
    hasDerivWithinAt_mat_mulVec hA (hasDerivWithinAt_const x s v)

theorem hasDerivWithinAt_mat_const_mulVec (M : Mat) (hu : HasDerivWithinAt u u' s x) :
    HasDerivWithinAt (fun t => M *ᵥ u t) (M *ᵥ u') s x := by
  simpa only [Matrix.zero_mulVec, zero_add] using
    hasDerivWithinAt_mat_mulVec (hasDerivWithinAt_const x s M) hu

/-- A matrix solves the linear equation exactly when its columns do. -/
theorem hasDerivAt_mat_ode_iff (F : Mat) :
    HasDerivAt A (F * A x) x ↔
      ∀ j, HasDerivAt (fun t => (A t).col j) (F *ᵥ (A x).col j) x :=
  hasDerivAt_mat_col_iff

theorem hasDerivWithinAt_mat_ode_iff (F : Mat) :
    HasDerivWithinAt A (F * A x) s x ↔
      ∀ j, HasDerivWithinAt (fun t => (A t).col j) (F *ᵥ (A x).col j) s x :=
  hasDerivWithinAt_mat_col_iff

/-- Form a solution matrix from four independently constructed solution curves. -/
theorem hasDerivAt_matOfCols_ode {F : Mat} {v : Fin 4 → 𝕜 → Vec}
    (hv : ∀ j, HasDerivAt (v j) (F *ᵥ v j x) x) :
    HasDerivAt (fun t => matOfCols (fun j => v j t)) (F * matOfCols (fun j => v j x)) x :=
  (hasDerivAt_mat_ode_iff F).mpr hv

/-- Evaluation on any fixed initial vector also gives a solution. -/
theorem hasDerivAt_mat_ode_mulVec {F : Mat} (hA : HasDerivAt A (F * A x) x) (v : Vec) :
    HasDerivAt (fun t => A t *ᵥ v) (F *ᵥ A x *ᵥ v) x := by
  rw [Matrix.mulVec_mulVec]
  exact hasDerivAt_mat_mulVec_const hA v

/-- Right multiplication changes the initial frame without changing the coefficient. -/
theorem hasDerivAt_mat_ode_mul_const {F : Mat} (hA : HasDerivAt A (F * A x) x) (M : Mat) :
    HasDerivAt (fun t => A t * M) (F * (A x * M)) x := by
  rw [← mul_assoc]
  exact hA.mul_const M

theorem hasDerivWithinAt_mat_ode_mul_const {F : Mat} (hA : HasDerivWithinAt A (F * A x) s x)
    (M : Mat) : HasDerivWithinAt (fun t => A t * M) (F * (A x * M)) s x := by
  rw [← mul_assoc]
  exact hA.mul_const M

/-! ### Differentiation along a path

A complex solution is composed with a path whose parameter can be real.
The factor on the left of the solution is multiplied by the velocity.
-/

variable {Y : ℂ → Mat} {Y' : Mat}

theorem hasDerivAt_mat_comp (hY : HasDerivAt Y Y' (c x)) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun t => Y (c t)) (c' • Y') x :=
  hY.scomp x hc

theorem hasDerivWithinAt_mat_comp (hY : HasDerivAt Y Y' (c x))
    (hc : HasDerivWithinAt c c' s x) :
    HasDerivWithinAt (fun t => Y (c t)) (c' • Y') s x :=
  hY.scomp_hasDerivWithinAt x hc

theorem hasDerivWithinAt_mat_comp_of_mapsTo {U : Set ℂ}
    (hY : HasDerivWithinAt Y Y' U (c x))
    (hc : HasDerivWithinAt c c' s x) (hU : Set.MapsTo c s U) :
    HasDerivWithinAt (fun t => Y (c t)) (c' • Y') s x :=
  hY.scomp x hc hU

theorem hasDerivAt_mat_ode_comp {F : Mat}
    (hY : HasDerivAt Y (F * Y (c x)) (c x)) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun t => Y (c t)) ((c' • F) * Y (c x)) x := by
  rw [smul_mul_assoc]
  exact hasDerivAt_mat_comp hY hc

theorem hasDerivWithinAt_mat_ode_comp {F : Mat}
    (hY : HasDerivAt Y (F * Y (c x)) (c x)) (hc : HasDerivWithinAt c c' s x) :
    HasDerivWithinAt (fun t => Y (c t)) ((c' • F) * Y (c x)) s x := by
  rw [smul_mul_assoc]
  exact hasDerivWithinAt_mat_comp hY hc

/-- Pull back an equation with the factor z on the derivative. No division
by the coordinate is needed when the velocity is proportional to z. -/
theorem hasDerivAt_mat_comp_scaled {b : ℂ} {R : Mat}
    (hY : HasDerivAt Y Y' (c x)) (hR : c x • Y' = R) (hc : HasDerivAt c (b * c x) x) :
    HasDerivAt (fun t => Y (c t)) (b • R) x := by
  rw [← hR, ← mul_smul]
  exact hasDerivAt_mat_comp hY hc

/-- Exponential contraction of a ray reverses the logarithmic derivative. -/
theorem hasDerivAt_mat_comp_radial {F G : Mat}
    (hY : HasDerivAt Y Y' (c x)) (heq : c x • Y' = F * Y (c x) - Y (c x) * G)
    (hc : HasDerivAt c (-c x) x) :
    HasDerivAt (fun t => Y (c t)) (Y (c x) * G - F * Y (c x)) x := by
  simpa only [neg_smul, heq, neg_sub] using hasDerivAt_mat_comp hY hc

/-! ### Products with two-sided differential equations -/

/-- The intermediate terms cancel when the two equations have a common
middle coefficient. This is the product rule used for changes of frame. -/
theorem hasDerivAt_mat_intertwine {F G H : Mat}
    (hA : HasDerivAt A (F * A x - A x * G) x)
    (hB : HasDerivAt B (G * B x - B x * H) x) :
    HasDerivAt (fun t => A t * B t) (F * (A x * B x) - A x * B x * H) x := by
  have h := hasDerivAt_mat_mul hA hB
  rw [sub_mul, mul_sub, mul_assoc F, mul_assoc (A x) G, sub_add_sub_cancel,
    ← mul_assoc (A x) (B x)] at h
  exact h

/-- A product with a right gauge factor. Its logarithmic derivative is
written without inverses, so the identity also works at removable points. -/
theorem deriv_mat_gauge {z : ℂ} {F G : Mat}
    (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x)
    (hF : z • A' = F * A x) (hG : z • B' = -(B x * G)) :
    z • deriv (fun t => A t * B t) x = F * (A x * B x) - A x * B x * G := by
  rw [(hasDerivAt_mat_mul hA hB).deriv, smul_add, ← smul_mul_assoc, ← mul_smul_comm, hF, hG,
    mul_neg, mul_assoc F, ← mul_assoc (A x), sub_eq_add_neg]

/-- Extract the equation of a single column after removing the logarithmic factor. -/
theorem deriv_mat_gauge_col {z : ℂ} {F G : Mat}
    (hA : DifferentiableAt 𝕜 A x) (heq : z • deriv A x = F * A x - A x * G) (j : Fin 4) :
    z • deriv (fun t => (A t).col j) x = F *ᵥ (A x).col j - A x *ᵥ G.col j := by
  rw [deriv_mat_col hA j]
  exact congrArg (fun M : Mat => M.col j) heq

end MatDeriv

open Set

/-! ### Nonsingular inverse and transport identities -/

theorem mat_isUnit_iff {A : Mat} : IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem mat_inv_mul {A : Mat} (h : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem mat_mul_inv {A : Mat} (h : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

/-- A left inverse is enough in finite rank. -/
theorem mat_left_inverse {A B : Mat} (h : B * A = 1) :
    IsUnit A ∧ IsUnit B ∧ A⁻¹ = B ∧ A * B = 1 := by
  have hdet : B.det * A.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have ha : IsUnit A := mat_isUnit_iff.mpr fun hz => by simp [hz] at hdet
  have hb : IsUnit B := mat_isUnit_iff.mpr fun hz => by simp [hz] at hdet
  have hi := Matrix.inv_eq_left_inv h
  exact ⟨ha, hb, hi, hi ▸ mat_mul_inv ha⟩

theorem mat_inv_isUnit {A : Mat} (h : IsUnit A) : IsUnit A⁻¹ :=
  (mat_left_inverse (mat_mul_inv h)).1

theorem mat_det_inv {A : Mat} (h : IsUnit A) : (A⁻¹).det = A.det⁻¹ := by
  have he : (A⁻¹).det * A.det = 1 := by
    rw [← Matrix.det_mul, mat_inv_mul h, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_left he

section Inverse
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {Y : 𝕜 → Mat} {Y' : Mat} {z : 𝕜} {s : Set 𝕜}

/-- The derivative here uses the total matrix inverse, restricted at a unit. -/
theorem hasFDerivAt_mat_inv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {A : Mat} (h : IsUnit A) :
    HasFDerivAt (fun X : Mat => X⁻¹)
      (-(ContinuousLinearMap.mulLeftRight 𝕜 Mat A⁻¹ A⁻¹)) A := by
  obtain ⟨a, rfl⟩ := h
  have he : (fun X : Mat => X⁻¹) = Ring.inverse := funext Matrix.nonsing_inv_eq_ringInverse
  rw [he]
  simpa only [Matrix.coe_units_inv] using hasFDerivAt_ringInverse (𝕜 := 𝕜) a

theorem hasDerivAt_mat_inv (hd : HasDerivAt Y Y' z) (hu : IsUnit (Y z)) :
    HasDerivAt (fun w => (Y w)⁻¹) (-((Y z)⁻¹ * Y' * (Y z)⁻¹)) z := by
  exact (hasFDerivAt_mat_inv 𝕜 hu).comp_hasDerivAt z hd

theorem hasDerivWithinAt_mat_inv (hd : HasDerivWithinAt Y Y' s z) (hu : IsUnit (Y z)) :
    HasDerivWithinAt (fun w => (Y w)⁻¹) (-((Y z)⁻¹ * Y' * (Y z)⁻¹)) s z := by
  exact (hasFDerivAt_mat_inv 𝕜 hu).comp_hasDerivWithinAt z hd

theorem differentiableOn_mat_inv (hd : DifferentiableOn 𝕜 Y s)
    (hu : ∀ w ∈ s, IsUnit (Y w)) : DifferentiableOn 𝕜 (fun w => (Y w)⁻¹) s :=
  fun w hw => (hasDerivWithinAt_mat_inv (hd w hw).hasDerivWithinAt (hu w hw)).differentiableWithinAt

theorem hasDerivAt_inverse_solution {K : Mat}
    (hd : HasDerivAt Y (K * Y z) z) (hu : IsUnit (Y z)) :
    HasDerivAt (fun w => (Y w)⁻¹) (-((Y z)⁻¹ * K)) z := by
  simpa only [mul_assoc, mat_mul_inv hu, mul_one] using hasDerivAt_mat_inv hd hu

/-- Pair a dual solution with a column system, in the indicated order. -/
theorem hasDerivAt_dual_mul {U V : 𝕜 → Mat} {K : Mat}
    (hv : HasDerivAt V (-(V z * K)) z) (hu : HasDerivAt U (K * U z) z) :
    HasDerivAt (fun w => V w * U w) 0 z := by
  simpa only [neg_mul, mul_assoc, neg_add_cancel] using! hv.fun_mul hu

theorem hasDerivAt_solution_ratio {U V : 𝕜 → Mat} {K : Mat}
    (hv : HasDerivAt V (K * V z) z) (hu : HasDerivAt U (K * U z) z)
    (hi : IsUnit (V z)) : HasDerivAt (fun w => (V w)⁻¹ * U w) 0 z :=
  hasDerivAt_dual_mul (hasDerivAt_inverse_solution hv hi) hu

end Inverse

theorem continuousOn_mat_inv {X : Type*} [TopologicalSpace X] {s : Set X} {Y : X → Mat}
    (hc : ContinuousOn Y s) (hu : ∀ w ∈ s, IsUnit (Y w)) :
    ContinuousOn (fun w => (Y w)⁻¹) s :=
  fun w hw => (hasFDerivAt_mat_inv ℂ (hu w hw)).continuousAt.comp_continuousWithinAt (hc w hw)

section Domain
variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {s : Set 𝕜} {x y : 𝕜} {K U V : 𝕜 → Mat}

/-- Constancy on the whole overlap, without choosing polygonal paths. -/
theorem mat_const_of_deriv_zero (hs : IsOpen s) (hc : IsPreconnected s)
    (hd : ∀ z ∈ s, HasDerivAt U 0 z) (hx : x ∈ s) (hy : y ∈ s) :
    U x = U y := by
  exact hs.is_const_of_deriv_eq_zero hc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hx hy

/-- The fundamental identity does not require invertibility as input. -/
theorem dual_mul_const (hs : IsOpen s) (hc : IsPreconnected s)
    (hv : ∀ z ∈ s, HasDerivAt V (-(V z * K z)) z)
    (hu : ∀ z ∈ s, HasDerivAt U (K z * U z) z)
    (hx : x ∈ s) (hy : y ∈ s) : V x * U x = V y * U y :=
  mat_const_of_deriv_zero (U := fun w => V w * U w) hs hc
    (fun z hz => hasDerivAt_dual_mul (hv z hz) (hu z hz)) hx hy

theorem dual_mul_one (hs : IsOpen s) (hc : IsPreconnected s)
    (hv : ∀ z ∈ s, HasDerivAt V (-(V z * K z)) z)
    (hu : ∀ z ∈ s, HasDerivAt U (K z * U z) z)
    (hx : x ∈ s) (hi : V x * U x = 1) (hy : y ∈ s) : V y * U y = 1 :=
  (dual_mul_const hs hc hv hu hy hx).trans hi

theorem dual_solution_isUnit (hs : IsOpen s) (hc : IsPreconnected s)
    (hv : ∀ z ∈ s, HasDerivAt V (-(V z * K z)) z)
    (hu : ∀ z ∈ s, HasDerivAt U (K z * U z) z)
    (hx : x ∈ s) (hi : V x * U x = 1) (hy : y ∈ s) :
    IsUnit (U y) ∧ IsUnit (V y) ∧ (U y)⁻¹ = V y ∧ U y * V y = 1 :=
  mat_left_inverse (dual_mul_one hs hc hv hu hx hi hy)

theorem solution_ratio_const (hs : IsOpen s) (hc : IsPreconnected s)
    (hv : ∀ z ∈ s, HasDerivAt V (K z * V z) z)
    (hu : ∀ z ∈ s, HasDerivAt U (K z * U z) z)
    (hi : ∀ z ∈ s, IsUnit (V z))
    (hx : x ∈ s) (hy : y ∈ s) : (V x)⁻¹ * U x = (V y)⁻¹ * U y :=
  mat_const_of_deriv_zero (U := fun w => (V w)⁻¹ * U w) hs hc
    (fun z hz => hasDerivAt_solution_ratio (hv z hz) (hu z hz) (hi z hz)) hx hy

/-- Initial right multipliers propagate even for a singular second solution. -/
theorem solution_eq_mul (hs : IsOpen s) (hc : IsPreconnected s)
    (hv : ∀ z ∈ s, HasDerivAt V (K z * V z) z)
    (hu : ∀ z ∈ s, HasDerivAt U (K z * U z) z)
    (hi : ∀ z ∈ s, IsUnit (V z)) {D : Mat}
    (hx : x ∈ s) (he : U x = V x * D) (hy : y ∈ s) : U y = V y * D := by
  have h := solution_ratio_const hs hc hv hu hi hy hx
  rw [he, ← mul_assoc, mat_inv_mul (hi x hx), one_mul] at h
  rw [← h, ← mul_assoc, mat_mul_inv (hi y hy), one_mul]

theorem solution_eqOn (hs : IsOpen s) (hc : IsPreconnected s)
    (hv : ∀ z ∈ s, HasDerivAt V (K z * V z) z)
    (hu : ∀ z ∈ s, HasDerivAt U (K z * U z) z)
    (hi : ∀ z ∈ s, IsUnit (V z)) (hx : x ∈ s) (he : U x = V x) : EqOn U V s := by
  intro y hy
  simpa using solution_eq_mul hs hc hv hu hi (D := 1) hx (by simpa using he) hy

end Domain

section Interval
variable {a b : ℝ} {K U V : ℝ → Mat}

/-- Interior differentiability suffices. No endpoint derivative is assumed. -/
theorem mat_const_on_Icc (hab : a < b) (hu : ContinuousOn U (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt U 0 t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : U x = U y := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have eq : EqOn U (fun _ => U c) (Ioo a b) :=
    fun _ ht => mat_const_of_deriv_zero isOpen_Ioo isPreconnected_Ioo hd ht ⟨hac, hcb⟩
  have ext := eq.of_subset_closure hu continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo hab.ne).symm.subset
  exact (ext hx).trans (ext hy).symm

theorem dual_mul_Icc (hab : a < b)
    (cv : ContinuousOn V (Icc a b)) (cu : ContinuousOn U (Icc a b))
    (hv : ∀ z ∈ Ioo a b, HasDerivAt V (-(V z * K z)) z)
    (hu : ∀ z ∈ Ioo a b, HasDerivAt U (K z * U z) z)
    {t : ℝ} (ht : t ∈ Icc a b) : V t * U t = V a * U a :=
  mat_const_on_Icc (U := fun w => V w * U w) hab (cv.mul cu)
    (fun z hz => hasDerivAt_dual_mul (hv z hz) (hu z hz)) ht (left_mem_Icc.mpr hab.le)

/-- Explicit propagation from a frame along an interval, for use on a segment. -/
theorem solution_in_frame_Icc (hab : a < b)
    (cv : ContinuousOn V (Icc a b)) (cu : ContinuousOn U (Icc a b))
    (hv : ∀ z ∈ Ioo a b, HasDerivAt V (K z * V z) z)
    (hu : ∀ z ∈ Ioo a b, HasDerivAt U (K z * U z) z)
    (hi : ∀ z ∈ Icc a b, IsUnit (V z)) {t : ℝ} (ht : t ∈ Icc a b) :
    U t = V t * ((V a)⁻¹ * U a) := by
  have h := dual_mul_Icc hab (continuousOn_mat_inv cv hi) cu
    (fun z hz => hasDerivAt_inverse_solution (hv z hz) (hi z (Ioo_subset_Icc_self hz))) hu ht
  rw [← h, ← mul_assoc, mat_mul_inv (hi t ht), one_mul]

end Interval

/-! ### Row-sum norm and the sup norm of a column -/

theorem mat_norm_one : ‖(1 : Mat)‖ = 1 := norm_one

theorem mat_norm_mul_le (A B : Mat) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  norm_mul_le A B

theorem mat_norm_pow_le (A : Mat) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n :=
  norm_pow_le A n

theorem mat_norm_smul (c : ℂ) (A : Mat) : ‖c • A‖ = ‖c‖ * ‖A‖ :=
  norm_smul c A

theorem mat_norm_mulVec_le (A : Mat) (v : Vec) : ‖A.mulVec v‖ ≤ ‖A‖ * ‖v‖ :=
  Matrix.linfty_opNorm_mulVec A v

theorem mat_norm_entry_le (A : Mat) (i j : Fin 4) : ‖A i j‖ ≤ ‖A‖ :=
  Matrix.norm_apply_le_linfty_opNorm A i j

theorem vec_norm_entry_le (v : Vec) (i : Fin 4) : ‖v i‖ ≤ ‖v‖ :=
  norm_le_pi_norm v i

theorem vec_norm_le_iff (v : Vec) {r : ℝ} (hr : 0 ≤ r) :
    ‖v‖ ≤ r ↔ ∀ i, ‖v i‖ ≤ r := pi_norm_le_iff_of_nonneg hr

theorem mat_norm_col_le (A : Mat) (j : Fin 4) : ‖A.col j‖ ≤ ‖A‖ :=
  (vec_norm_le_iff _ (norm_nonneg A)).mpr fun i => mat_norm_entry_le A i j

theorem mat_norm_le_of_entries (A : Mat) {r : ℝ} (hr : 0 ≤ r)
    (he : ∀ i j, ‖A i j‖ ≤ r) : ‖A‖ ≤ 4 * r := by
  refine (Matrix.linfty_opNorm_le_card_nsmul_norm A).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hr).mpr he) (by norm_num)

theorem mat_norm_le_of_cols (A : Mat) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ j, ‖A.col j‖ ≤ r) : ‖A‖ ≤ 4 * r :=
  mat_norm_le_of_entries A hr fun i j => (vec_norm_entry_le (A.col j) i).trans (hc j)

theorem mat_norm_mul_sub_le (A X Y : Mat) :
    ‖A * X - A * Y‖ ≤ ‖A‖ * ‖X - Y‖ := by
  rw [← mul_sub]
  exact mat_norm_mul_le _ _

theorem mat_norm_sub_mul_le (A X Y : Mat) :
    ‖X * A - Y * A‖ ≤ ‖A‖ * ‖X - Y‖ := by
  rw [← sub_mul, mul_comm ‖A‖]
  exact mat_norm_mul_le _ _

/-- Gronwall coefficient for left and right multiplication. -/
theorem mat_norm_gauge_le (A X B : Mat) :
    ‖A * X - X * B‖ ≤ (‖A‖ + ‖B‖) * ‖X‖ := by
  rw [add_mul, mul_comm ‖B‖]
  exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem mat_norm_gauge_diff_le (A B X Y : Mat) :
    ‖(A * X - X * B) - (A * Y - Y * B)‖ ≤ (‖A‖ + ‖B‖) * ‖X - Y‖ := by
  rw [sub_sub_sub_comm, ← mul_sub, ← sub_mul]
  exact mat_norm_gauge_le _ _ _

theorem mat_norm_log_deriv_le {z : ℂ} {A B W W' : Mat}
    (he : z • W' = A * W - W * B) :
    ‖z‖ * ‖W'‖ ≤ (‖A‖ + ‖B‖) * ‖W‖ := by
  rw [← mat_norm_smul, he]
  exact mat_norm_gauge_le _ _ _

theorem mat_norm_deriv_le {z : ℂ} (hz : z ≠ 0) {A B W W' : Mat}
    (he : z • W' = A * W - W * B) :
    ‖W'‖ ≤ ((‖A‖ + ‖B‖) * ‖W‖) / ‖z‖ := by
  rw [le_div_iff₀ (norm_pos_iff.mpr hz), mul_comm]
  exact mat_norm_log_deriv_le he

/-! ### Uniform estimates for the coefficient

This module can be imported without the geometric definition of transport.
Here the formula for the coefficient is definitionally equal to that in Problem.
No derivative across a pole is used.
-/

section Bounds

theorem mat_bounded_on_compact {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsCompact s) {U : X → Mat} (hu : ContinuousOn U s) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ s, ‖U z‖ ≤ K := by
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuousOn hu
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun z hz => (hc z hz).trans (le_max_right _ _)⟩

theorem mat_bounded_on_closed {s : Set ℂ} (hc : IsClosed s) (hb : Bornology.IsBounded s)
    {U : ℂ → Mat} (hu : ContinuousOn U s) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ s, ‖U z‖ ≤ K :=
  mat_bounded_on_compact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩) hu

theorem mat_inv_bounded_on_compact {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {U : X → Mat} (hu : ContinuousOn U s) (hi : ∀ z ∈ s, IsUnit (U z)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ s, ‖(U z)⁻¹‖ ≤ K :=
  mat_bounded_on_compact hs (continuousOn_mat_inv hu hi)

/-- A common iteration bound for the direct and dual Picard sequences. -/
theorem mat_two_sided_bound {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {U : X → Mat} (hu : ContinuousOn U s) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ s, ∀ M : Mat,
      ‖U z * M‖ ≤ K * ‖M‖ ∧ ‖-(M * U z)‖ ≤ K * ‖M‖ := by
  obtain ⟨K, hk, h⟩ := mat_bounded_on_compact hs hu
  refine ⟨K, hk, fun z hz M => ?_⟩
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h z hz) (norm_nonneg _))
  · rw [norm_neg, mul_comm K]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _))

def coefficient (P Q : Mat) (z : ℂ) : Mat :=
  z⁻¹ • P + (z - 1)⁻¹ • Q

variable (P Q : Mat) {z : ℂ} {s : Set ℂ}

theorem coefficient_deriv (hz : z ≠ 0) (ho : z ≠ 1) :
    HasDerivAt (coefficient P Q)
      ((-1 / z ^ 2) • P + (-1 / (z - 1) ^ 2) • Q) z := by
  have hx := (hasDerivAt_id' z).inv hz
  have hy := ((hasDerivAt_id' z).sub_const 1).inv (sub_ne_zero.mpr ho)
  exact (hx.smul_const P).add (hy.smul_const Q)

theorem coefficient_differentiableOn (h : ∀ w ∈ s, w ≠ 0 ∧ w ≠ 1) :
    DifferentiableOn ℂ (coefficient P Q) s :=
  fun w hw => (coefficient_deriv P Q (h w hw).1 (h w hw).2).differentiableAt.differentiableWithinAt

theorem coefficient_continuousOn (h : ∀ w ∈ s, w ≠ 0 ∧ w ≠ 1) :
    ContinuousOn (coefficient P Q) s :=
  (coefficient_differentiableOn P Q h).continuousOn

theorem coefficient_bound (hc : IsClosed s) (hb : Bornology.IsBounded s)
    (h : ∀ w ∈ s, w ≠ 0 ∧ w ≠ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ w ∈ s, ‖coefficient P Q w‖ ≤ K :=
  mat_bounded_on_closed hc hb (coefficient_continuousOn P Q h)

theorem coefficient_bound_closedBall (c : ℂ) (r : ℝ)
    (h : ∀ w ∈ Metric.closedBall c r, w ≠ 0 ∧ w ≠ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ w ∈ Metric.closedBall c r, ‖coefficient P Q w‖ ≤ K :=
  coefficient_bound P Q Metric.isClosed_closedBall Metric.isBounded_closedBall h

theorem coefficient_bound_ball (c : ℂ) (r : ℝ)
    (h : ∀ w ∈ Metric.closedBall c r, w ≠ 0 ∧ w ≠ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ w ∈ Metric.ball c r, ‖coefficient P Q w‖ ≤ K := by
  obtain ⟨K, hk, hb⟩ := coefficient_bound_closedBall P Q c r h
  exact ⟨K, hk, fun w hw => hb w (Metric.ball_subset_closedBall hw)⟩

theorem coefficient_norm_le (w : ℂ) :
    ‖coefficient P Q w‖ ≤ ‖w‖⁻¹ * ‖P‖ + ‖w - 1‖⁻¹ * ‖Q‖ := by
  unfold coefficient
  refine (norm_add_le _ _).trans ?_
  rw [mat_norm_smul, mat_norm_smul, norm_inv, norm_inv]

/-- Explicit bound in terms of separate lower distances to the two poles. -/
theorem coefficient_norm_le_of_separated {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h₀ : r₀ ≤ ‖z‖) (h₁ : r₁ ≤ ‖z - 1‖) :
    ‖coefficient P Q z‖ ≤ r₀⁻¹ * ‖P‖ + r₁⁻¹ * ‖Q‖ :=
  (coefficient_norm_le P Q z).trans
    (add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ hr₀ h₀) (norm_nonneg P))
      (mul_le_mul_of_nonneg_right (inv_anti₀ hr₁ h₁) (norm_nonneg Q)))

theorem coefficient_norm_le_of_margin {r : ℝ} {c : ℂ}
    (hr₀ : r < ‖c‖) (hr₁ : r < ‖c - 1‖) (hz : z ∈ Metric.closedBall c r) :
    ‖coefficient P Q z‖ ≤ (‖c‖ - r)⁻¹ * ‖P‖ + (‖c - 1‖ - r)⁻¹ * ‖Q‖ := by
  have hdist : ‖c - z‖ ≤ r := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_closedBall.mp hz
  apply coefficient_norm_le_of_separated P Q (sub_pos.mpr hr₀) (sub_pos.mpr hr₁)
  · rw [sub_le_iff_le_add, add_comm]
    exact (norm_le_insert' c z).trans (by rw [add_comm ‖z‖]; exact add_le_add_left hdist _)
  · rw [sub_le_iff_le_add, add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub c z 1).trans (add_le_add_left hdist _)

end Bounds

/-! ### Two-row minors, determinant and trace

The row order of the minor is significant. Its columns are always the first
two. The determinant derivative below is expressed by row replacement, so it
also applies to curves whose value at the point of differentiation is singular.
-/

/-- Minor on the ordered rows i, j and columns 0, 1. -/
def minor2 (Y : Mat) (i j : Fin 4) : ℂ := Y i 0 * Y j 1 - Y i 1 * Y j 0

/-- Determinant of the leading two-by-two block. -/
def leadingMinor (Y : Mat) : ℂ := minor2 Y 0 1

theorem minor2_eq_det (Y : Mat) (i j : Fin 4) :
    minor2 Y i j = Matrix.det !![Y i 0, Y i 1; Y j 0, Y j 1] :=
  (Matrix.det_fin_two_of _ _ _ _).symm

@[simp] theorem minor2_self (Y : Mat) (i : Fin 4) : minor2 Y i i = 0 := by
  simp [minor2, mul_comm]

theorem minor2_swap (Y : Mat) (i j : Fin 4) : minor2 Y j i = -minor2 Y i j := by
  unfold minor2
  ring

@[simp] theorem leadingMinor_one : leadingMinor 1 = 1 := by
  simp [leadingMinor, minor2]

theorem minor2_smul (c : ℂ) (Y : Mat) (i j : Fin 4) :
    minor2 (c • Y) i j = c ^ 2 * minor2 Y i j := by
  simp only [minor2, Matrix.smul_apply, smul_eq_mul]
  ring

theorem leadingMinor_smul (c : ℂ) (Y : Mat) :
    leadingMinor (c • Y) = c ^ 2 * leadingMinor Y :=
  minor2_smul c Y 0 1

theorem mat_det_smul (c : ℂ) (Y : Mat) : (c • Y).det = c ^ 4 * Y.det := by
  rw [Matrix.det_smul, Fintype.card_fin]

/-- Independent rescaling of the columns multiplies a minor by two factors. -/
theorem minor2_matOfCols_smul (c : Fin 4 → ℂ) (v : Fin 4 → Vec) (i j : Fin 4) :
    minor2 (matOfCols fun k => c k • v k) i j =
      c 0 * c 1 * minor2 (matOfCols v) i j := by
  simp only [minor2, matOfCols_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem det_matOfCols_smul (c : Fin 4 → ℂ) (v : Fin 4 → Vec) :
    (matOfCols fun k => c k • v k).det = (∏ k, c k) * (matOfCols v).det :=
  Matrix.det_mul_row c (matOfCols v)

/-- Expand both columns against a change of row coordinates. -/
theorem minor2_mul_left (L Y : Mat) (i j : Fin 4) :
    minor2 (L * Y) i j = ∑ a, ∑ b, L i a * L j b * minor2 Y a b := by
  simp only [minor2, Matrix.mul_apply, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- At a nonsingular frame at least one row pair detects the first two columns. -/
theorem exists_minor2_ne_zero {Y : Mat} (hY : IsUnit Y) :
    ∃ i j, minor2 Y i j ≠ 0 := by
  obtain ⟨L, hL⟩ : ∃ L : Mat, L * Y = 1 := ⟨↑(hY.unit⁻¹), hY.unit.inv_val⟩
  by_contra! h
  have hzero := minor2_mul_left L Y 0 1
  rw [hL, ← leadingMinor, leadingMinor_one] at hzero
  simp [h] at hzero

theorem mat_trace_four (Y : Mat) :
    Y.trace = Y 0 0 + Y 1 1 + Y 2 2 + Y 3 3 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]

/-- A change of basis leaves the trace unchanged. -/
theorem mat_trace_intertwine {X Y S : Mat} (hS : IsUnit S) (h : X * S = S * Y) :
    X.trace = Y.trace := by
  obtain ⟨U, rfl⟩ := hS
  calc
    X.trace = (X * (U : Mat) * U.inv).trace := by
      rw [mul_assoc, U.val_inv, mul_one]
    _ = Y.trace := by
      rw [h, Matrix.trace_mul_cycle, U.inv_val, one_mul]

section MinorContinuity

variable {X : Type*} [TopologicalSpace X] {A : X → Mat} {s : Set X} {x : X}

theorem continuousOn_minor2 (h : ContinuousOn A s) (i j : Fin 4) :
    ContinuousOn (fun t => minor2 (A t) i j) s := by
  have e := continuousOn_mat_entry_iff.mp h
  exact ((e i 0).mul (e j 1)).sub ((e i 1).mul (e j 0))

theorem continuousOn_leadingMinor (h : ContinuousOn A s) :
    ContinuousOn (fun t => leadingMinor (A t)) s :=
  continuousOn_minor2 h 0 1

theorem continuousAt_minor2 (h : ContinuousAt A x) (i j : Fin 4) :
    ContinuousAt (fun t => minor2 (A t) i j) x := by
  have e := continuousAt_mat_entry_iff.mp h
  exact ((e i 0).mul (e j 1)).sub ((e i 1).mul (e j 0))

theorem continuousAt_leadingMinor (h : ContinuousAt A x) :
    ContinuousAt (fun t => leadingMinor (A t)) x :=
  continuousAt_minor2 h 0 1

theorem continuousOn_mat_trace (h : ContinuousOn A s) :
    ContinuousOn (fun t => (A t).trace) s :=
  (continuous_id : Continuous (fun Y : Mat => Y)).matrix_trace.comp_continuousOn h

theorem continuousOn_mat_det (h : ContinuousOn A s) :
    ContinuousOn (fun t => (A t).det) s :=
  (continuous_id : Continuous (fun Y : Mat => Y)).matrix_det.comp_continuousOn h

theorem continuousAt_mat_trace (h : ContinuousAt A x) :
    ContinuousAt (fun t => (A t).trace) x :=
  (continuous_id : Continuous (fun Y : Mat => Y)).matrix_trace.continuousAt.comp h

theorem continuousAt_mat_det (h : ContinuousAt A x) :
    ContinuousAt (fun t => (A t).det) x :=
  (continuous_id : Continuous (fun Y : Mat => Y)).matrix_det.continuousAt.comp h

end MinorContinuity

/-- Differential of a two-row minor in the matrix direction D. -/
def minor2Direction (Y D : Mat) (i j : Fin 4) : ℂ :=
  D i 0 * Y j 1 + Y i 0 * D j 1 - (D i 1 * Y j 0 + Y i 1 * D j 0)

/-- Row-by-row polarization of the determinant. -/
def detDirection (Y D : Mat) : ℂ := ∑ i, (Y.updateRow i (D i)).det

/-- In a linear system only the diagonal terms of the coefficient survive. -/
theorem detDirection_mul (Y F : Mat) : detDirection Y (F * Y) = F.trace * Y.det := by
  unfold detDirection Matrix.trace
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : (F * Y) i = ∑ k, F i k • Y k := by
    funext j
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hr]
  exact Matrix.det_updateRow_sum Y i (F i)

section MinorDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {s : Set 𝕜} {x : 𝕜} {A : 𝕜 → Mat} {A' : Mat}

theorem hasDerivWithinAt_minor2 (h : HasDerivWithinAt A A' s x) (i j : Fin 4) :
    HasDerivWithinAt (fun t => minor2 (A t) i j) (minor2Direction (A x) A' i j) s x := by
  have e := hasDerivWithinAt_mat_entry h
  exact ((e i 0).mul (e j 1)).sub ((e i 1).mul (e j 0))

theorem hasDerivAt_minor2 (h : HasDerivAt A A' x) (i j : Fin 4) :
    HasDerivAt (fun t => minor2 (A t) i j) (minor2Direction (A x) A' i j) x :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_minor2 h.hasDerivWithinAt i j)

theorem hasDerivWithinAt_leadingMinor (h : HasDerivWithinAt A A' s x) :
    HasDerivWithinAt (fun t => leadingMinor (A t)) (minor2Direction (A x) A' 0 1) s x :=
  hasDerivWithinAt_minor2 h 0 1

theorem hasDerivAt_leadingMinor (h : HasDerivAt A A' x) :
    HasDerivAt (fun t => leadingMinor (A t)) (minor2Direction (A x) A' 0 1) x :=
  hasDerivAt_minor2 h 0 1

theorem differentiableOn_minor2 (h : DifferentiableOn 𝕜 A s) (i j : Fin 4) :
    DifferentiableOn 𝕜 (fun t => minor2 (A t) i j) s :=
  fun t ht => (hasDerivWithinAt_minor2 (h t ht).hasDerivWithinAt i j).differentiableWithinAt

theorem differentiableOn_leadingMinor (h : DifferentiableOn 𝕜 A s) :
    DifferentiableOn 𝕜 (fun t => leadingMinor (A t)) s :=
  differentiableOn_minor2 h 0 1

theorem hasDerivWithinAt_mat_trace (h : HasDerivWithinAt A A' s x) :
    HasDerivWithinAt (fun t => (A t).trace) A'.trace s x := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivWithinAt.fun_sum fun i _ => hasDerivWithinAt_mat_entry h i i

theorem hasDerivAt_mat_trace (h : HasDerivAt A A' x) :
    HasDerivAt (fun t => (A t).trace) A'.trace x :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_mat_trace h.hasDerivWithinAt)

theorem differentiableOn_mat_trace (h : DifferentiableOn 𝕜 A s) :
    DifferentiableOn 𝕜 (fun t => (A t).trace) s :=
  fun t ht => (hasDerivWithinAt_mat_trace (h t ht).hasDerivWithinAt).differentiableWithinAt

theorem det_by_rows (Y : Mat) :
    Y.det = ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, Y i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- Differentiate each permutation term by replacing one row at a time. -/
theorem hasDerivWithinAt_mat_det (h : HasDerivWithinAt A A' s x) :
    HasDerivWithinAt (fun t => (A t).det) (detDirection (A x) A') s x := by
  simp only [detDirection, det_by_rows]
  rw [Finset.sum_comm]
  refine HasDerivWithinAt.fun_sum fun σ _ => ?_
  rw [← Finset.mul_sum]
  refine HasDerivWithinAt.const_mul _ ?_
  have e (i : Fin 4) := hasDerivWithinAt_mat_entry h i (σ i)
  simp only [Fin.prod_univ_four, Fin.sum_univ_four]
  convert (((e 0).fun_mul (e 1)).fun_mul (e 2)).fun_mul (e 3) using 1
  simp [Matrix.updateRow_apply]
  ring

theorem hasDerivAt_mat_det (h : HasDerivAt A A' x) :
    HasDerivAt (fun t => (A t).det) (detDirection (A x) A') x :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_mat_det h.hasDerivWithinAt)

theorem differentiableOn_mat_det (h : DifferentiableOn 𝕜 A s) :
    DifferentiableOn 𝕜 (fun t => (A t).det) s :=
  fun t ht => (hasDerivWithinAt_mat_det (h t ht).hasDerivWithinAt).differentiableWithinAt

/-- The scalar determinant equation also holds at a singular value of A. -/
theorem hasDerivWithinAt_mat_det_ode {F : Mat} (h : HasDerivWithinAt A (F * A x) s x) :
    HasDerivWithinAt (fun t => (A t).det) (F.trace * (A x).det) s x := by
  rw [← detDirection_mul]
  exact hasDerivWithinAt_mat_det h

theorem hasDerivAt_mat_det_ode {F : Mat} (h : HasDerivAt A (F * A x) x) :
    HasDerivAt (fun t => (A t).det) (F.trace * (A x).det) x :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_mat_det_ode h.hasDerivWithinAt)

/-- Holomorphy of the scalar quotient on any set of nonsingular frames. -/
theorem differentiableOn_minor2_ratio (h : DifferentiableOn 𝕜 A s)
    (hne : ∀ t ∈ s, (A t).det ≠ 0) (i j : Fin 4) :
    DifferentiableOn 𝕜 (fun t => minor2 (A t) i j ^ 2 / (A t).det) s := by
  simp only [pow_two]
  have hm := differentiableOn_minor2 h i j
  exact (hm.mul hm).div (differentiableOn_mat_det h) hne

theorem deriv_minor2 (h : DifferentiableAt 𝕜 A x) (i j : Fin 4) :
    deriv (fun t => minor2 (A t) i j) x = minor2Direction (A x) (deriv A x) i j :=
  (hasDerivAt_minor2 h.hasDerivAt i j).deriv

theorem deriv_leadingMinor (h : DifferentiableAt 𝕜 A x) :
    deriv (fun t => leadingMinor (A t)) x = minor2Direction (A x) (deriv A x) 0 1 :=
  deriv_minor2 h 0 1

theorem deriv_mat_trace (h : DifferentiableAt 𝕜 A x) :
    deriv (fun t => (A t).trace) x = (deriv A x).trace :=
  (hasDerivAt_mat_trace h.hasDerivAt).deriv

theorem deriv_mat_det (h : DifferentiableAt 𝕜 A x) :
    deriv (fun t => (A t).det) x = detDirection (A x) (deriv A x) :=
  (hasDerivAt_mat_det h.hasDerivAt).deriv

end MinorDeriv

end Hilbert21
