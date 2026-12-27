module

public import Hilbert21.MatrixCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

@[expose] public noncomputable section
namespace Hilbert21
open Set Filter Topology
open scoped Matrix.Norms.Operator

def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

def J : Mat := !![0,1,0,0; 0,0,1,0; 0,0,0,1; 0,0,0,0]

def nilExp (s : ℂ) : Mat :=
  !![1,s,s^2/2,s^3/6; 0,1,s,s^2/2; 0,0,1,s; 0,0,0,1]

def H (α : ℂ) : Mat := α • (1 : Mat) + period⁻¹ • J

def E (α t : ℂ) : Mat := Complex.exp (-(α*t)) • nilExp (-t / period)

theorem nilExp_zero : nilExp 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [nilExp, Matrix.one_apply]

theorem nilExp_add (x y : ℂ) : nilExp (x+y) = nilExp x * nilExp y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilExp, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem nilExp_det (s : ℂ) : (nilExp s).det = 1 := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [nilExp, Matrix.det_fin_three, Matrix.submatrix_apply]

theorem logFactor_zero (α : ℂ) : E α 0 = 1 := by simp [E, nilExp_zero]

theorem logFactor_add (α x y : ℂ) : E α (x+y) = E α x * E α y := by
  unfold E
  rw [mul_add, neg_add, Complex.exp_add, neg_add, add_div, nilExp_add,
    smul_mul_assoc, mul_smul_comm, smul_smul]

theorem logFactor_inv (α t : ℂ) : IsUnit (E α t) ∧ (E α t)⁻¹ = E α (-t) := by
  have h : E α (-t) * E α t = 1 := by
    rw [← logFactor_add, neg_add_cancel, logFactor_zero]
  exact ⟨(mat_left_inverse h).1, Matrix.inv_eq_left_inv h⟩

theorem logFactor_shift (α t : ℂ) :
    E α (t+period) = Complex.exp (-(period*α)) • (nilExp (-1) * E α t) := by
  rw [add_comm, logFactor_add]
  unfold E
  rw [neg_div, div_self period_ne, mul_comm α period, smul_mul_assoc]

theorem logFactor_det (α t : ℂ) :
    leadingMinor (E α t) ^ 2 = (E α t).det ∧ (E α t).det ≠ 0 := by
  refine ⟨?_, mat_isUnit_iff.mp (logFactor_inv α t).1⟩
  rw [E, mat_det_smul, nilExp_det, leadingMinor, minor2_smul]
  simp [minor2, nilExp]
  ring

theorem logFactor_plane (α t : ℂ) (i j : Fin 4) (hi : 2 ≤ i.val) (hj : j.val < 2) :
    E α t i j = 0 := by
  have hi' : i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp [E, nilExp]

/-- Derivative of the truncated exponential, with the generator on the right. -/
theorem nilExp_deriv (s : ℂ) : HasDerivAt nilExp (nilExp s * J) s := by
  have h₂ : HasDerivAt (fun x : ℂ => x ^ 2 / 2) s s := by
    convert (hasDerivAt_pow 2 s).div_const 2 using 1
    norm_num
  have h₃ : HasDerivAt (fun x : ℂ => x ^ 3 / 6) (s ^ 2 / 2) s := by
    convert (hasDerivAt_pow 3 s).div_const 6 using 1
    norm_num
    ring
  apply hasDerivAt_mat_entry_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [nilExp, J, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | exact hasDerivAt_const s _ | exact hasDerivAt_id' s | exact h₂ | exact h₃

/-- Both factors contribute to the constant right residue. -/
theorem logFactor_deriv (α t : ℂ) : HasDerivAt (E α) (-(E α t * H α)) t := by
  have hx := ((hasDerivAt_id' t).const_mul α).neg.cexp
  have ht := (hasDerivAt_id' t).neg.div_const period
  have hn := hasDerivAt_mat_comp (c := fun x : ℂ => -x / period) (nilExp_deriv (-t / period)) ht
  convert hasDerivAt_mat_smul hx hn using 1
  · rfl
  simp only [E, H, Pi.neg_apply, mul_add, mul_smul_comm, mul_one, smul_mul_assoc, div_eq_mul_inv]
  module

/-! ### Continuation of the two logarithm branches across the negative real axis -/

/-- Principal logarithm on the upper side, including the cut itself. -/
theorem logBranchUpper {z : ℂ} (hr : z.re < 0) (hi : 0 ≤ z.im) :
    Complex.log z = Complex.log (-z) + (Real.pi : ℂ) * Complex.I := by
  have ha : Complex.arg (-z) = Complex.arg z - Real.pi :=
    Complex.arg_neg_eq_arg_sub_pi_iff.mpr
      (hi.eq_or_lt.elim (fun e => Or.inr ⟨e.symm, hr⟩) Or.inl)
  simp only [Complex.log, norm_neg, ha, Complex.ofReal_sub]
  ring

/-- Principal logarithm approaching the cut from the lower half-plane. -/
theorem logBranchLower {z : ℂ} (hi : z.im < 0) :
    Complex.log z = Complex.log (-z) - (Real.pi : ℂ) * Complex.I := by
  simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hi,
    Complex.ofReal_add]
  ring

theorem logBranchJump (z : ℂ) :
    Complex.log (-z) + (Real.pi : ℂ) * Complex.I =
      (Complex.log (-z) - (Real.pi : ℂ) * Complex.I) + period := by
  unfold period
  ring

theorem logBranchRight_deriv {z : ℂ} (hr : 0 < z.re) :
    HasDerivAt Complex.log z⁻¹ z :=
  Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hr))

theorem logBranchNeg_deriv {z : ℂ} (hr : z.re < 0) :
    HasDerivAt (fun w => Complex.log (-w)) z⁻¹ z := by
  have hs : -z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hr))
  simpa using! (hasDerivAt_id' z).neg.clog hs

theorem logBranchUpper_deriv {z : ℂ} (hr : z.re < 0) :
    HasDerivAt (fun w => Complex.log (-w) + (Real.pi : ℂ) * Complex.I) z⁻¹ z :=
  (logBranchNeg_deriv hr).add_const _

theorem logBranchLower_deriv {z : ℂ} (hr : z.re < 0) :
    HasDerivAt (fun w => Complex.log (-w) - (Real.pi : ℂ) * Complex.I) z⁻¹ z :=
  (logBranchNeg_deriv hr).sub_const _

end Hilbert21
