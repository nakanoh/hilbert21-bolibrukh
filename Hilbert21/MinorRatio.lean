module

public import Hilbert21.MatrixCalculus
public import Hilbert21.RationalData
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace Hilbert21
open scoped Matrix.Norms.Operator

def ratio (Y : Mat) (i j : Fin 4) : ℂ := firstMinor Y i j ^ 2 / Y.det

theorem ratio_mul_right (Y R : Mat) (i j : Fin 4) (hr : PreservesPlane R) :
    ratio (Y * R) i j = topDet R ^ 2 / R.det * ratio Y i j := by
  rw [ratio, ratio, firstMinor_mul hr, Matrix.det_mul, mul_pow, mul_div_mul_comm]
  exact mul_comm _ _

theorem ratio_nonzero (Y : Mat) (hy : IsUnit Y) : ∃ i j, ratio Y i j ≠ 0 := by
  obtain ⟨i,j,h⟩ := exists_minor2_ne_zero hy
  exact ⟨i,j,div_ne_zero (pow_ne_zero 2 h) (mat_isUnit_iff.mp hy)⟩

theorem ratio_diff {Y : ℂ → Mat} {s : Set ℂ} (h : DifferentiableOn ℂ Y s)
    (hu : ∀ w ∈ s, IsUnit (Y w)) (i j : Fin 4) :
    DifferentiableOn ℂ (fun w => ratio (Y w) i j) s :=
  differentiableOn_minor2_ratio h (fun w hw => mat_isUnit_iff.mp (hu w hw)) i j

theorem ratio_cont {U : ℂ → Mat} {z : ℂ} (hu : ContinuousAt U z) (hi : IsUnit (U z))
    (i j : Fin 4) : ContinuousAt (fun w => ratio (U w) i j) z :=
  ((continuousAt_minor2 hu i j).pow 2).div (continuousAt_mat_det hu) (mat_isUnit_iff.mp hi)

/-- Factor all four integer powers before taking a limit at a pole. -/
theorem ratio_factor (Y U : Mat) (m : Fin 4 → ℤ) (w : ℂ) (hw : w ≠ 0)
    (hc : ∀ j, Y.col j = w ^ (m j) • U.col j) (i j : Fin 4) :
    ratio Y i j = w ^ (m 0 + m 1 - m 2 - m 3) * ratio U i j := by
  let D : Mat := Matrix.diagonal fun k => w ^ (m k)
  have hD : Y = U * D := by
    ext l k
    rw [show Y l k = w ^ (m k) * U l k from congrFun (hc k) l, mul_comm]
    simp [D]
  have hp : PreservesPlane D := by constructor <;> simp [D]
  rw [hD, ratio_mul_right U D i j hp]
  congr 1
  have hd : topDet D = w ^ m 0 * w ^ m 1 := by simp [D, topDet, firstMinor]
  rw [hd, zpow_sub₀ hw, zpow_sub₀ hw, zpow_add₀ hw]
  unfold D
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  have h0 := zpow_ne_zero (m 0) hw
  have h1 := zpow_ne_zero (m 1) hw
  field_simp

end Hilbert21
