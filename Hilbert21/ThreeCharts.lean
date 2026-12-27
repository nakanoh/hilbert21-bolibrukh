module
public import Hilbert21.Transport
public import Hilbert21.LocalGauge
public import Hilbert21.MinorRatio
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace Hilbert21
open Filter Metric Set Topology
open scoped Matrix.Norms.Operator

def zeroChart (w : ℂ) : ℂ := w
def oneChart (w : ℂ) : ℂ := 1 + w
def infinityChart (w : ℂ) : ℂ := w⁻¹

def chartRadius : ℝ := 1/4

theorem rad_pos : 0 < chartRadius := by norm_num [chartRadius]

def flipJump (rev : Bool) (x : ℝ) : Mat :=
  if rev then (RealJump x)⁻¹ else RealJump x

structure ChartCalc (P Q : Mat) (φ : ℂ → ℂ) (rev : Bool) (R₀ DL DR : Mat)
    (L : ℂ → Mat) : Prop where
  diff : DifferentiableOn ℂ L (ball 0 chartRadius)
  res : L 0 = R₀
  pos : ∀ w ∈ Pd chartRadius, 0 ≤ w.im → φ w ∈ Side (!rev)
  neg : ∀ w ∈ Pd chartRadius, w.im ≤ 0 → φ w ∈ Side rev
  ode : ∀ w ∈ Pd chartRadius, ∃ d : ℂ, HasDerivAt φ d w ∧
    d • fuchs P Q (φ w) = w⁻¹ • L w
  left : ∀ w ∈ Pd chartRadius, w.im = 0 → w.re < 0 →
    ∃ x : ℝ, φ w = (x:ℂ) ∧ x ≠ 0 ∧ x ≠ 1 ∧ flipJump rev x = DL
  right : ∀ w ∈ Pd chartRadius, w.im = 0 → 0 < w.re →
    ∃ x : ℝ, φ w = (x:ℂ) ∧ x ≠ 0 ∧ x ≠ 1 ∧ flipJump rev x = DR

def selectFrame (U V : ℂ → Mat) (up : Bool) := if up then U else V

theorem chart_side {P Q X : Mat} {s t : Set ℂ} {U V : ℂ → Mat}
    (h : NormalizedFrames P Q X s t U V) {φ : ℂ → ℂ} {rev : Bool} {R₀ DL DR : Mat}
    {L : ℂ → Mat} (hc : ChartCalc P Q φ rev R₀ DL DR L) {w : ℂ} (hw : w ∈ Pd chartRadius)
    (up : Bool) (hz : φ w ∈ Side up) : ScaledAt L (selectFrame U V up ∘ φ) w := by
  obtain ⟨d,hd,he⟩ := hc.ode w hw
  have hsol : IsUnit (selectFrame U V up (φ w)) ∧
      HasDerivAt (selectFrame U V up) (fuchs P Q (φ w) * selectFrame U V up (φ w)) (φ w) := by
    cases up
    · exact ⟨h.bot.unit _ (h.lower hz), h.bot.ode _ (h.lower hz)⟩
    · exact ⟨h.top.unit _ (h.upper hz), h.top.ode _ (h.upper hz)⟩
  refine ⟨hsol.1, ?_⟩
  have hh := hasDerivAt_mat_ode_comp hsol.2 hd
  rw [he, smul_mul_assoc] at hh
  exact hh

theorem chart_compare {P Q X : Mat} {s t : Set ℂ} {U V : ℂ → Mat}
    (h : NormalizedFrames P Q X s t U V) {φ : ℂ → ℂ} {w : ℂ} (hp : ContinuousAt φ w)
    {D : Mat} (rev : Bool) (hd : ∃ x : ℝ, φ w = (x:ℂ) ∧ x ≠ 0 ∧ x ≠ 1 ∧ flipJump rev x = D) :
    ∀ᶠ v in 𝓝 w, (selectFrame U V rev ∘ φ) v = (selectFrame U V (!rev) ∘ φ) v * D := by
  obtain ⟨x,he,hx,hy,rfl⟩ := hd
  have hu : IsUnit (RealJump x) := by
    unfold RealJump
    split
    · exact isUnit_one
    split
    · exact matB_unit
    · exact matA_unit.mul matB_unit
  have hh := hp.tendsto
  rw [he] at hh
  filter_upwards [hh.eventually (h.jump x hx hy)] with v hv
  cases rev
  · exact hv
  · change U (φ v) = V (φ v) * (RealJump x)⁻¹
    rw [hv, mul_assoc, mat_mul_inv hu, mul_one]

def ChartWitness (φ : ℂ → ℂ) (R₀ : Mat) (α c : ℂ) (i j : Fin 4) (f : ℂ → ℂ) : Prop :=
  ∃ L W : ℂ → Mat, DifferentiableOn ℂ L (ball 0 chartRadius) ∧ L 0 = R₀ ∧
    GaugeFrame chartRadius L W (H α) ∧
    ∀ w ∈ Pd chartRadius, f (φ w) = c * ratio (W w) i j

theorem ratio_gauged (Y S : Mat) (hs : PreservesPlane S) (α t : ℂ) (i j : Fin 4) :
    ratio (Y * S * E α t) i j = (topDet S ^ 2 / S.det) * ratio Y i j := by
  have hp : PreservesPlane (E α t) := by
    constructor <;> apply logFactor_plane <;> decide
  have he : topDet (E α t) ^ 2 = (E α t).det := (logFactor_det α t).1
  rw [ratio_mul_right _ _ _ _ hp, he, div_self (logFactor_det α t).2, one_mul,
    ratio_mul_right _ _ _ _ hs]

theorem assembleChart {P Q X : Mat} {s t : Set ℂ} {U V : ℂ → Mat}
    (h : NormalizedFrames P Q X s t U V)
    {φ : ℂ → ℂ} {rev : Bool} {R₀ DL DR G S : Mat} {α δ τ c : ℂ}
    {L : ℂ → Mat} (hc : ChartCalc P Q φ rev R₀ DL DR L)
    (hl : PlaneTransition DL) (hr : PlaneTransition DR) (hi : PlaneTransition DR⁻¹)
    (hg : G = DR * DL⁻¹) (hs : BasisData G α S δ τ) (hδ : c * (τ^2 / δ) = 1)
    {f : ℂ → ℂ} {i j : Fin 4}
    (hf : ∀ (up : Bool), ∀ z ∈ Side up, f z = ratio (selectFrame U V up z) i j) :
    ChartWitness φ R₀ α c i j f := by
  have hj : LocalJump chartRadius L (selectFrame U V (!rev) ∘ φ) (selectFrame U V rev ∘ φ) DL DR :=
    ⟨hl.isUnit, hr.isUnit, fun _ hw h' => chart_side h hc hw _ (hc.pos _ hw h'),
     fun _ hw h' => chart_side h hc hw _ (hc.neg _ hw h'),
     fun _ hw e hh => chart_compare h (hc.ode _ hw).choose_spec.1.continuousAt rev (hc.left _ hw e hh),
     fun _ hw e hh => chart_compare h (hc.ode _ hw).choose_spec.1.continuousAt rev (hc.right _ hw e hh)⟩
  refine ⟨L,_,hc.diff,hc.res,localGauge hj hg hs,?_⟩
  intro w hw
  unfold patched
  split
  · rename_i hw'
    rw [ratio_gauged _ _ hs.plane, hs.det, hs.top, ← mul_assoc, hδ, one_mul]
    exact hf _ _ (hc.pos _ hw hw')
  · rename_i hw'
    rw [ratio_gauged _ _ hs.plane, hs.det, hs.top, ← mul_assoc, hδ, one_mul]
    exact (hf _ _ (hc.neg _ hw (le_of_not_ge hw'))).trans (hi.ratio_mul _ i j).symm

/-- Pullback at the first finite pole. -/
theorem calcZero (P Q : Mat) : ∃ L, ChartCalc P Q zeroChart false P 1 matB L := by
  have hsmall (w : ℂ) (hw : w ∈ ball (0:ℂ) chartRadius) : w.re < 1 := by
    have h : ‖w‖ < 1/4 := by simpa [chartRadius] using hw
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).2]
  have hne (w : ℂ) (hw : w ∈ ball (0:ℂ) chartRadius) : w ≠ 1 := by
    intro e
    simpa [e] using hsmall w hw
  refine ⟨fun w => P + (w/(w-1)) • Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (differentiableOn_const _).add
      ((differentiableOn_id.div (differentiableOn_id.sub (differentiableOn_const 1))
        (fun w hw => sub_ne_zero.mpr (hne w hw))).smul (differentiableOn_const _))
  · simp
  · intro w hw hi
    exact ⟨hi, hw.2, hne w hw.1⟩
  · intro w hw hi
    exact ⟨hi, hw.2, hne w hw.1⟩
  · intro w hw
    refine ⟨1, hasDerivAt_id' w, ?_⟩
    have h : w ≠ 0 := hw.2
    rw [zeroChart, one_smul, fuchs, smul_add, div_eq_mul_inv, mul_smul, inv_smul_smul₀ h]
  · intro w _ hi hr
    exact ⟨w.re, Complex.ext rfl hi, hr.ne, (hr.trans zero_lt_one).ne,
      by simp [flipJump, RealJump, hr]⟩
  · intro w hw hi hr
    have h := hsmall w hw.1
    exact ⟨w.re, Complex.ext rfl hi, hr.ne', h.ne,
      by simp [flipJump, RealJump, not_lt.mpr hr.le, h]⟩

/-- Translation at the second finite pole. -/
theorem calcOne (P Q : Mat) :
    ∃ L, ChartCalc P Q oneChart false Q matB (matA * matB) L := by
  have hsmall (w : ℂ) (hw : w ∈ ball (0:ℂ) chartRadius) : 0 < 1 + w.re := by
    have h : ‖w‖ < 1/4 := by simpa [chartRadius] using hw
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have hne (w : ℂ) (hw : w ∈ ball (0:ℂ) chartRadius) : 1 + w ≠ 0 := by
    intro e
    apply (hsmall w hw).ne'
    simpa using congrArg Complex.re e
  refine ⟨fun w => Q + (w/(1+w)) • P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (differentiableOn_const _).add
      ((differentiableOn_id.div ((differentiableOn_const 1).add differentiableOn_id)
        hne).smul (differentiableOn_const _))
  · simp
  · intro w hw hi
    have h : w ≠ 0 := hw.2
    simpa [Side,oneChart,hne w hw.1,h] using hi
  · intro w hw hi
    have h : w ≠ 0 := hw.2
    simpa [Side,oneChart,hne w hw.1,h] using hi
  · intro w hw
    refine ⟨1, (hasDerivAt_id' w).const_add 1, ?_⟩
    have h : w ≠ 0 := hw.2
    rw [oneChart, one_smul, fuchs, add_sub_cancel_left, smul_add, div_eq_mul_inv,
      mul_smul, inv_smul_smul₀ h, add_comm]
  · intro w hw hi hr
    have hp := hsmall w hw.1
    have h : 1 + w.re < 1 := by linarith
    exact ⟨1 + w.re, by simp [oneChart, show (w.re:ℂ) = w from Complex.ext rfl hi.symm],
      hp.ne', h.ne, by simp [flipJump,RealJump,not_lt.mpr hp.le,h]⟩
  · intro w hw hi hr
    have hp := hsmall w hw.1
    have h : 1 < 1 + w.re := by linarith
    exact ⟨1 + w.re, by simp [oneChart, show (w.re:ℂ) = w from Complex.ext rfl hi.symm],
      hp.ne', h.ne', by simp [flipJump,RealJump,not_lt.mpr hp.le,not_lt.mpr h.le]⟩


/-- Inversion switches the two sides of the real axis and reverses the
jump at the right crossing. The residue in this coordinate is minus the sum. -/
theorem calcInf (P Q : Mat) :
    ∃ L, ChartCalc P Q infinityChart true (-P-Q) 1 matC L := by
  have hlt {w : ℂ} (hw : w ∈ ball (0:ℂ) chartRadius) : w.re < 1 := by
    have hb := (Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.mp hw)
    exact (le_abs_self w.re).trans_lt (hb.trans (by norm_num [chartRadius]))
  have ho {w : ℂ} (hw : w ∈ ball (0:ℂ) chartRadius) : w ≠ 1 := by
    intro he
    have hi := hlt hw
    simp [he] at hi
  have hc {w : ℂ} (hw : w ∈ Pd chartRadius) : w⁻¹ ≠ 0 ∧ w⁻¹ ≠ 1 :=
    ⟨inv_ne_zero hw.2, fun he => ho hw.1 (by simpa using congrArg Inv.inv he)⟩
  have hr {w : ℂ} (hi : w.im = 0) : infinityChart w = ((w.re⁻¹ : ℝ) : ℂ) := by
    have h : (w.re : ℂ) = w := Complex.ext rfl (by simp [hi])
    rw [infinityChart, Complex.ofReal_inv, h]
  refine ⟨fun w => -P - (1 - w)⁻¹ • Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply differentiableOn_mat_sub (differentiableOn_const (-P))
    exact differentiableOn_mat_smul_const
      (((differentiableOn_const (1:ℂ)).sub differentiableOn_id).inv
        (fun w hw => sub_ne_zero.mpr (ho hw).symm)) Q
  · simp
  · intro w hw hi
    refine ⟨?_, hc hw⟩
    change (w⁻¹).im ≤ 0
    rw [Complex.inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi) (Complex.normSq_nonneg _)
  · intro w hw hi
    refine ⟨?_, hc hw⟩
    change 0 ≤ (w⁻¹).im
    rw [Complex.inv_im]
    exact div_nonneg (neg_nonneg.mpr hi) (Complex.normSq_nonneg _)
  · intro w hw
    have hn : w ≠ 0 := hw.2
    have hp : 1 - w ≠ 0 := sub_ne_zero.mpr (ho hw.1).symm
    refine ⟨-1 / w^2, (hasDerivAt_id' w).inv hn, ?_⟩
    have hrew : w⁻¹ - 1 = (1 - w) / w := by field_simp
    have hP : -1 / w^2 * w = -w⁻¹ := by field_simp
    have hQ : -1 / w^2 * (w⁻¹ - 1)⁻¹ = -(w⁻¹ * (1 - w)⁻¹) := by
      rw [hrew, inv_div]
      field_simp
    rw [fuchs, infinityChart, inv_inv, smul_add, smul_smul, smul_smul, hP, hQ]
    module
  · intro w _ hi hs
    have hn : w.re⁻¹ < 0 := inv_lt_zero.mpr hs
    refine ⟨w.re⁻¹, hr hi, hn.ne, (hn.trans zero_lt_one).ne, ?_⟩
    simp [flipJump, RealJump, hn]
  · intro w hw hi hs
    have hn : 1 < w.re⁻¹ := (one_lt_inv₀ hs).mpr (hlt hw.1)
    refine ⟨w.re⁻¹, hr hi, (zero_lt_one.trans hn).ne', hn.ne', ?_⟩
    simp [flipJump, RealJump, not_lt.mpr (zero_lt_one.trans hn).le, not_lt.mpr hn.le,
      matAB_inv]


def ordinarySet : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}

/-- The determinant-one jumps preserve the minor ratio on an open
neighborhood of each ordinary real point. -/
theorem globalRatio {P Q X : Mat} {s t : Set ℂ} {U V : ℂ → Mat}
    (h : NormalizedFrames P Q X s t U V) (i j : Fin 4) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ordinarySet ∧
      (∀ z ∈ Side true, f z = ratio (U z) i j) ∧
      (∀ z ∈ Side false, f z = ratio (V z) i j) := by
  have hj {z : ℂ} (hz : z ∈ ordinarySet) (hi : z.im = 0) :
      ∀ᶠ w in 𝓝 z, ratio (V w) i j = ratio (U w) i j := by
    have hx : (z.re : ℂ) = z := Complex.ext rfl (by simp [hi])
    have h0 : z.re ≠ 0 := fun e => hz.1 (hx.symm.trans (by simp [e]))
    have h1 : z.re ≠ 1 := fun e => hz.2 (hx.symm.trans (by simp [e]))
    have ht : PlaneTransition (RealJump z.re) := by
      unfold RealJump
      split
      · exact PlaneTransition.identity
      split
      · exact matABC_data.transitionB
      · exact matABC_data.transitionAB
    have he := h.jump z.re h0 h1
    rw [hx] at he
    filter_upwards [he] with w hw
    rw [hw]
    exact ht.ratio_mul _ _ _
  let f (w : ℂ) := if 0 ≤ w.im then ratio (U w) i j else ratio (V w) i j
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_trichotomy z.im 0 with hl | he | hu
    · have hm : z ∈ t := h.lower ⟨by simpa using hl.le, hz⟩
      apply ((ratio_diff h.bot.diff h.bot.unit i j).differentiableAt (h.ot.mem_nhds hm)).congr_of_eventuallyEq
      filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hl)] with w hw
      exact ite_eq_right (not_le.mpr hw)
    · have hm : z ∈ s := h.upper ⟨by simpa using he.ge, hz⟩
      apply ((ratio_diff h.top.diff h.top.unit i j).differentiableAt (h.os.mem_nhds hm)).congr_of_eventuallyEq
      filter_upwards [hj hz he] with w hw
      simp [f, hw]
    · have hm : z ∈ s := h.upper ⟨by simpa using hu.le, hz⟩
      apply ((ratio_diff h.top.diff h.top.unit i j).differentiableAt (h.os.mem_nhds hm)).congr_of_eventuallyEq
      filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hu)] with w hw
      exact ite_eq_left (le_of_lt hw)
  · intro z hz
    have hi : 0 ≤ z.im := by simpa using hz.1
    exact ite_eq_left hi
  · intro z hz
    have hi : z.im ≤ 0 := by simpa using hz.1
    by_cases ho : 0 ≤ z.im
    · exact (ite_eq_left ho).trans (hj hz.2 (le_antisymm hi ho)).self_of_nhds.symm
    exact ite_eq_right ho


/-- A single pair of rows works for all three coordinates. -/
theorem threeCharts (P Q X : Mat) (h : LoopRealization P Q X matB matA matC) :
    ∃ (i j : Fin 4) (f : ℂ → ℂ), DifferentiableOn ℂ f ordinarySet ∧
      f u = ratio X i j ∧ f u ≠ 0 ∧
      ChartWitness zeroChart P 0 (1/9) i j f ∧
      ChartWitness oneChart Q 0 1 i j f ∧
      ChartWitness infinityChart (-P-Q) (1/2) (1/16) i j f := by
  obtain ⟨s,t,U,V,hf⟩ := normalizedFrames P Q X h
  obtain ⟨i,j,hij⟩ := ratio_nonzero X h.initial
  obtain ⟨f,hd,hu,hv⟩ := globalRatio hf i j
  have h0 : f u = ratio X i j := by
    rw [hu u (by simp [Side,u,Complex.ext_iff]),hf.init]
  have he : ∀ b, ∀ z ∈ Side b, f z = ratio (selectFrame U V b z) i j := by
    intro b
    cases b
    · exact hv
    · exact hu
  obtain ⟨_,hc0⟩ := calcZero P Q
  obtain ⟨_,hc1⟩ := calcOne P Q
  obtain ⟨_,hci⟩ := calcInf P Q
  have hB := matABC_data.transitionB
  have hAB := matABC_data.transitionAB
  have hC := matABC_data.transitionC
  obtain ⟨e0,e1,_⟩ := matABC_data.transition_products
  refine ⟨i,j,f,hd,h0,h0.symm ▸ hij,?_,?_,?_⟩
  · exact assembleChart hf hc0 PlaneTransition.identity hB matABC_data.transitionInvB
      e0.symm basisB (by norm_num) he
  · exact assembleChart hf hc1 hB hAB (by rw [matAB_inv]; exact hC)
      e1.symm basisA (by norm_num) he
  · exact assembleChart hf hci PlaneTransition.identity hC matABC_data.transitionInvC
      (by simp) basisC (by norm_num) he

end Hilbert21
