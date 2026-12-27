module

public import Hilbert21.Problem

@[expose] public noncomputable section
namespace Hilbert21
local notation "M₄" => Matrix (Fin 4) (Fin 4) ℂ

/-- Value at one of the exponential of the standard nilpotent block. -/
def expJ1 : M₄ :=
  !![1,1,1/2,1/6; 0,1,1,1/2; 0,0,1,1; 0,0,0,1]

/-- δ and τ track the two volume factors independently. -/
structure BasisData (G : M₄) (α : ℂ) (S : M₄) (δ τ : ℂ) : Prop where
  plane : PreservesPlane S
  unit : IsUnit S
  det : S.det = δ
  top : topDet S = τ
  nonzero : τ ≠ 0
  change : G * S = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * α) • (S * expJ1)

/-- Columns of the Jordan chain from the truncated logarithm for A. -/
def SA : M₄ :=
  !![1, -1, 1/3, 0;
     0, 1, -1/2, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem basisA : BasisData matA 0 SA 1 1 := by
  have hp : PreservesPlane SA := ⟨rfl, rfl, rfl, rfl⟩
  have hd : SA.det = 1 := by
    rw [hp.det_eq]
    norm_num [topDet, firstMinor, bottomDet, SA]
  refine ⟨hp, (Matrix.isUnit_iff_isUnit_det _).mpr ?_, hd, ?_, ?_, ?_⟩
  · rw [hd, isUnit_iff_ne_zero]
    norm_num
  · norm_num [topDet, firstMinor, SA]
  · norm_num
  · rw [mul_zero, Complex.exp_zero]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, expJ1, SA, matA]

/-- Columns of the Jordan chain from the truncated logarithm for B. -/
def SB : M₄ :=
  !![3, 0, -3/2, 0;
     -6, 3, 3/2, 0;
     0, 0, 1, 0;
     0, 0, -2, 1]

theorem basisB : BasisData matB 0 SB 9 9 := by
  have hp : PreservesPlane SB := ⟨rfl, rfl, rfl, rfl⟩
  have hd : SB.det = 9 := by
    rw [hp.det_eq]
    norm_num [topDet, firstMinor, bottomDet, SB]
  refine ⟨hp, (Matrix.isUnit_iff_isUnit_det _).mpr ?_, hd, ?_, ?_, ?_⟩
  · rw [hd, isUnit_iff_ne_zero]
    norm_num
  · norm_num [topDet, firstMinor, SB]
  · norm_num
  · rw [mul_zero, Complex.exp_zero]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, expJ1, SB, matB]

/-- Columns of the Jordan chain from the truncated logarithm for C. -/
def SC : M₄ :=
  !![0, -4, 0, 0;
     16, -4, -2/3, 0;
     0, 0, 0, 1;
     0, 0, -4, 0]

theorem basisC : BasisData matC (1/2) SC 256 64 := by
  have hp : PreservesPlane SC := ⟨rfl, rfl, rfl, rfl⟩
  have hd : SC.det = 256 := by
    rw [hp.det_eq]
    norm_num [topDet, firstMinor, bottomDet, SC]
  refine ⟨hp, (Matrix.isUnit_iff_isUnit_det _).mpr ?_, hd, ?_, ?_, ?_⟩
  · rw [hd, isUnit_iff_ne_zero]
    norm_num
  · norm_num [topDet, firstMinor, SC]
  · norm_num
  · rw [show 2 * (Real.pi : ℂ) * Complex.I * (1/2) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, expJ1, SC, matC]

end Hilbert21
