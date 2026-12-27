module
public import Hilbert21.RationalData
public import Hilbert21.LogFactor

@[expose] public noncomputable section
namespace Hilbert21
open Set Filter Metric Topology
open scoped Matrix.Norms.Operator

def Pd (R : ℝ) := ball (0:ℂ) R \ {0}

def ScaledAt (L Y : ℂ → Mat) (w : ℂ) : Prop :=
  IsUnit (Y w) ∧ HasDerivAt Y (w⁻¹ • (L w * Y w)) w

structure LocalJump (R : ℝ) (L Zp Zm : ℂ → Mat) (DL DR : Mat) : Prop where
  leftUnit : IsUnit DL
  rightUnit : IsUnit DR
  pos : ∀ w ∈ Pd R, 0 ≤ w.im → ScaledAt L Zp w
  neg : ∀ w ∈ Pd R, w.im ≤ 0 → ScaledAt L Zm w
  left : ∀ w ∈ Pd R, w.im = 0 → w.re < 0 → ∀ᶠ v in 𝓝 w, Zm v = Zp v * DL
  right : ∀ w ∈ Pd R, w.im = 0 → 0 < w.re → ∀ᶠ v in 𝓝 w, Zm v = Zp v * DR

def patched (Zp Zm : ℂ → Mat) (DR S : Mat) (α : ℂ) (w : ℂ) : Mat :=
  if 0 ≤ w.im then Zp w * S * E α (Complex.log w)
  else Zm w * DR⁻¹ * S * E α (Complex.log w)

structure GaugeFrame (R : ℝ) (L W : ℂ → Mat) (D : Mat) : Prop where
  unit : ∀ w ∈ Pd R, IsUnit (W w)
  diff : DifferentiableOn ℂ W (Pd R)
  eqn : ∀ w ∈ Pd R, w • deriv W w = L w * W w - W w * D

theorem jump_shift {DL DR G S : Mat} {α δ τ : ℂ}
    (hl : IsUnit DL) (hr : IsUnit DR) (hg : G = DR * DL⁻¹)
    (hs : BasisData G α S δ τ) (Y : Mat) (t : ℂ) :
    Y * DL * DR⁻¹ * S * E α t = Y * S * E α (t + period) := by
  have hJ : expJ1 = nilExp 1 := by simp [expJ1, nilExp]
  have hGS : G * S = Complex.exp (period * α) • (S * nilExp 1) := by
    rw [hs.change, hJ]
    rfl
  have hE : G * S * E α (t + period) = S * E α t := by
    rw [hGS, logFactor_shift, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul,
      ← mul_assoc, mul_assoc S, ← nilExp_add, add_neg_cancel, nilExp_zero, mul_one]
  have hD : Y * DL * DR⁻¹ * G = Y := by
    rw [hg, ← mul_assoc, mul_assoc (Y * DL), mat_inv_mul hr, mul_one,
      mul_assoc Y, mat_mul_inv hl, mul_one]
  calc
    _ = Y * DL * DR⁻¹ * (S * E α t) := mul_assoc _ _ _
    _ = Y * DL * DR⁻¹ * (G * S * E α (t + period)) := by rw [hE]
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hD]


/-- At a cut point the upper analytic branch agrees on a full neighbourhood
with the patched formula, via the prescribed comparison on the lower side. -/
theorem patchLocal {R : ℝ} {L Zp Zm : ℂ → Mat} {DL DR S : Mat} {α : ℂ}
    (hj : LocalJump R L Zp Zm DL DR) (hs : IsUnit S)
    (shift : ∀ Y : Mat, ∀ t : ℂ, Y * DL * DR⁻¹ * S * E α t = Y * S * E α (t + period))
    {w : ℂ} (hw : w ∈ Pd R) :
    ∃ (Z : ℂ → Mat) (C : Mat) (g : ℂ → ℂ), ScaledAt L Z w ∧ IsUnit C ∧
      HasDerivAt g w⁻¹ w ∧ ∀ᶠ v in 𝓝 w, patched Zp Zm DR S α v = Z v * C * E α (g v) := by
  rcases lt_trichotomy w.im 0 with h | h | h
  · refine ⟨Zm, DR⁻¹ * S, Complex.log, hj.neg w hw h.le,
      (mat_inv_isUnit hj.rightUnit).mul hs,
      Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inr h.ne)), ?_⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)] with v hv
    rw [patched, ite_eq_right (not_le.mpr (show v.im < 0 from hv)), mul_assoc (Zm v) DR⁻¹ S]
  · have hr : w.re ≠ 0 := fun he => hw.2 (Complex.ext he h)
    rcases hr.lt_or_gt with hn | hp
    · refine ⟨Zp, S, fun z => Complex.log (-z) + (Real.pi : ℂ) * Complex.I,
        hj.pos w hw h.ge, hs, logBranchUpper_deriv hn, ?_⟩
      filter_upwards [hj.left w hw h hn,
        Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hn)] with v hv hvr
      by_cases hi : 0 ≤ v.im
      · rw [patched, ite_eq_left hi, logBranchUpper hvr hi]
      · rw [patched, ite_eq_right hi, hv, logBranchLower (lt_of_not_ge hi), shift, logBranchJump]
    · refine ⟨Zp, S, Complex.log, hj.pos w hw h.ge, hs, logBranchRight_deriv hp, ?_⟩
      filter_upwards [hj.right w hw h hp] with v hv
      by_cases hi : 0 ≤ v.im
      · rw [patched, ite_eq_left hi]
      · rw [patched, ite_eq_right hi, hv, mul_assoc (Zp v) DR DR⁻¹,
          mat_mul_inv hj.rightUnit, mul_one]
  · refine ⟨Zp, S, Complex.log, hj.pos w hw h.le, hs,
      Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inr h.ne')), ?_⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)] with v hv
    rw [patched, ite_eq_left (show 0 < v.im from hv).le]


theorem gauge_derivative {L Z : ℂ → Mat} {w α : ℂ} {g : ℂ → ℂ}
    (hw : w ≠ 0) (hz : ScaledAt L Z w) (C : Mat) (hlog : HasDerivAt g w⁻¹ w) :
    HasDerivAt (fun v => Z v * C * E α (g v))
      (w⁻¹ • (L w * (Z w * C * E α (g w)) - Z w * C * E α (g w) * H α)) w := by
  have hZ := hasDerivAt_mat_mul_const hz.2 C
  have hE := hasDerivAt_mat_comp (logFactor_deriv α _) hlog
  have h := hasDerivAt_mat_mul hZ hE
  have hd := deriv_mat_gauge hZ hE (z := w) (F := L w) (G := H α)
    (by rw [smul_mul_assoc, smul_inv_smul₀ hw, mul_assoc])
    (by rw [smul_inv_smul₀ hw])
  rw [← hd, inv_smul_smul₀ hw]
  exact h.differentiableAt.hasDerivAt

theorem localGauge {R : ℝ} {L Zp Zm : ℂ → Mat} {DL DR G S : Mat} {α δ τ : ℂ}
    (hj : LocalJump R L Zp Zm DL DR)
    (hg : G = DR * DL⁻¹) (hs : BasisData G α S δ τ) :
    GaugeFrame R L (patched Zp Zm DR S α) (H α) := by
  let W := patched Zp Zm DR S α
  have h (w : ℂ) (hw : w ∈ Pd R) : IsUnit (W w) ∧
      HasDerivAt W (w⁻¹ • (L w * W w - W w * H α)) w := by
    obtain ⟨Z,C,g,hz,hc,hlog,he⟩ := patchLocal hj hs.unit
      (jump_shift hj.leftUnit hj.rightUnit hg hs) hw
    have e : W w = Z w * C * E α (g w) := he.self_of_nhds
    rw [e]
    exact ⟨(hz.1.mul hc).mul (logFactor_inv _ _).1,
      (gauge_derivative hw.2 hz C hlog).congr_of_eventuallyEq he⟩
  refine ⟨fun w hw => (h w hw).1,
    fun w hw => (h w hw).2.differentiableAt.differentiableWithinAt, ?_⟩
  intro w hw
  rw [(h w hw).2.deriv, smul_inv_smul₀ (show w ≠ 0 from hw.2)]

end Hilbert21
