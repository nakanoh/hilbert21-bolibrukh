module
public import Hilbert21.MatrixCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace Hilbert21
open Filter Set Metric Topology
open scoped Matrix.Norms.Operator

def punct (R : ℝ) := ball (0:ℂ) R \ {0}

structure ScaledSystem (R : ℝ) (L W : ℂ → Mat) (D : Mat) : Prop where
  diff : DifferentiableOn ℂ W (punct R)
  eqn : ∀ w ∈ punct R, w • deriv W w = L w * W w - W w * D

theorem punct_open (R : ℝ) : IsOpen (punct R) := isOpen_ball.sdiff isClosed_singleton

/-- A common bound for all inward exponential paths, parametrized by time. -/
theorem timeBound {R r M K : ℝ} {L W : ℂ → Mat} {D : Mat}
    (hw : ScaledSystem R L W D) (hlt : r < R)
    (hk : ∀ w ∈ closedBall (0 : ℂ) r, ‖L w‖ + ‖D‖ ≤ K)
    {g : ℝ → ℂ} (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (-g t) t)
    (hmem : ∀ t : ℝ, 0 ≤ t → g t ≠ 0 ∧ ‖g t‖ ≤ r)
    (hm : ‖W (g 0)‖ ≤ M) {T : ℝ} (ht : 0 ≤ T) :
    ‖W (g T)‖ ≤ M * Real.exp (K * T) := by
  let f := fun t => W (g t)
  let df := fun t => W (g t) * D - L (g t) * W (g t)
  have hd (t : ℝ) (ht' : 0 ≤ t) : HasDerivAt f (df t) t := by
    obtain ⟨hne, hle⟩ := hmem t ht'
    have hx : g t ∈ punct R :=
      ⟨mem_ball_zero_iff.mpr (hle.trans_lt hlt), hne⟩
    exact hasDerivAt_mat_comp_radial (c := g)
      (hw.diff.differentiableAt ((punct_open R).mem_nhds hx)).hasDerivAt
      (hw.eqn (g t) hx) (hg t ht')
  have hb (t : ℝ) (ht' : t ∈ Ico 0 T) : ‖df t‖ ≤ K * ‖f t‖ + 0 := by
    have hc := hk (g t) (mem_closedBall_zero_iff.mpr (hmem t ht'.1).2)
    unfold df f
    rw [add_zero, norm_sub_rev]
    exact (mat_norm_gauge_le _ _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := df)
    (fun t h => (hd t h.1).continuousAt.continuousWithinAt)
    (fun t h => (hd t h.1).hasDerivWithinAt) hm hb T (right_mem_Icc.mpr ht)
  rwa [gronwallBound_ε0, sub_zero] at he


/-- A ray parametrized by logarithmic time. Its start lies on the fixed
circle and the final time gives the desired real power in the growth bound. -/
theorem radialPath {z : ℂ} {r : ℝ} (hz : z ≠ 0) (hd : ‖z‖ < r) :
    ∃ (g : ℝ → ℂ) (T : ℝ), 0 ≤ T ∧ (∀ t : ℝ, 0 ≤ t → HasDerivAt g (-g t) t) ∧
      (∀ t : ℝ, 0 ≤ t → g t ≠ 0 ∧ ‖g t‖ ≤ r) ∧ ‖g 0‖ = r ∧ g T = z ∧
      ∀ K : ℝ, Real.exp (K*T) = (r / ‖z‖) ^ K := by
  have hn := norm_pos_iff.mpr hz
  have hp : 0 < r / ‖z‖ := div_pos (hn.trans hd) hn
  let T := Real.log (r / ‖z‖)
  let g (t : ℝ) := Real.exp (T - t) • z
  have hT : Real.exp T * ‖z‖ = r := by
    rw [show Real.exp T = r / ‖z‖ from Real.exp_log hp, div_mul_cancel₀ _ hn.ne']
  have hg (t : ℝ) : ‖g t‖ = Real.exp (T - t) * ‖z‖ := by
    unfold g
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨g, T, Real.log_nonneg ((one_le_div hn).mpr hd.le), ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    simpa [g] using! ((((hasDerivAt_id' t).const_sub T).exp).smul_const z)
  · intro t ht
    refine ⟨smul_ne_zero (Real.exp_pos _).ne' hz, ?_⟩
    rw [hg]
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_self T ht)) hn.le).trans_eq hT
  · rw [hg, sub_zero, hT]
  · simp [g]
  · intro K
    rw [mul_comm K, Real.rpow_def_of_pos hp]

theorem punct_mem {R : ℝ} (hr : 0 < R) : punct R ∈ 𝓝[≠] (0:ℂ) :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin

/-- The constants come from a whole circle and a closed disk. -/
theorem radialBound (R r : ℝ) (L W : ℂ → Mat) (D : Mat)
    (hr : 0 < r) (hlt : r < R) (hl : ContinuousOn L (ball 0 R))
    (hw : ScaledSystem R L W D) :
    ∃ M K : ℝ, 0 < M ∧ 0 ≤ K ∧ ∀ z ∈ punct r, ‖W z‖ ≤ M * (r / ‖z‖) ^ K := by
  have hs : sphere (0:ℂ) r ⊆ punct R := by
    intro z hz
    refine ⟨sphere_subset_ball hlt hz, ?_⟩
    rintro (rfl : z = 0)
    exact hr.ne (by simpa using hz)
  obtain ⟨M, hm, hM⟩ := mat_bounded_on_compact (isCompact_sphere _ _)
    (hw.diff.continuousOn.mono hs)
  obtain ⟨A, ha, hA⟩ := mat_bounded_on_compact (isCompact_closedBall _ _)
    (hl.mono (closedBall_subset_ball hlt))
  refine ⟨M, A + ‖D‖, hm, add_nonneg ha.le (norm_nonneg _), ?_⟩
  intro z hz
  obtain ⟨g, T, ht, hg, hmem, h0, he, hpow⟩ :=
    radialPath (z := z) (r := r) hz.2 (by simpa using hz.1)
  have bound := timeBound hw hlt (fun w h => add_le_add_left (hA w h) ‖D‖)
    hg hmem (hM _ (by simpa [mem_sphere] using h0)) ht
  rw [he, hpow] at bound
  exact bound

/-- A single positive integer cancels the possible poles in all columns. -/
theorem regularize (R : ℝ) (L W : ℂ → Mat) (D : Mat) (hr : 0 < R)
    (hl : ContinuousOn L (ball 0 R)) (hw : ScaledSystem R L W D) :
    ∃ (p : ℕ) (V : ℂ → Mat), AnalyticAt ℂ V 0 ∧ V 0 = 0 ∧
      ∀ᶠ w in 𝓝[≠] (0:ℂ), V w = w ^ p • W w := by
  obtain ⟨r, hr₀, hrR⟩ := exists_between hr
  obtain ⟨M,K,_,hk,hb⟩ := radialBound R r L W D hr₀ hrR hl hw
  obtain ⟨p,hp⟩ := exists_nat_gt K
  have hpos : 0 < (p:ℝ) - K := sub_pos.mpr hp
  have hp0 : p ≠ 0 := by exact_mod_cast (hk.trans_lt hp).ne'
  let V := fun w : ℂ => w ^ p • W w
  have hv : V 0 = 0 := by simp [V, zero_pow hp0]
  refine ⟨p, V, ?_, hv, Eventually.of_forall (fun _ => rfl)⟩
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [punct_mem hr] with w hw'
    exact (hasDerivAt_pow p w).differentiableAt.smul (hw.diff.differentiableAt ((punct_open R).mem_nhds hw'))
  · rw [ContinuousAt, hv, tendsto_zero_iff_norm_tendsto_zero]
    let g := fun w : ℂ => M * r ^ K * ‖w‖ ^ ((p:ℝ)-K)
    have hg : ContinuousAt g 0 :=
      continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inr hpos.le)).comp
        (continuous_norm.continuousAt (x := (0:ℂ))))
    have hlim : Tendsto g (𝓝 0) (𝓝 0) := by
      simpa [g, Real.zero_rpow hpos.ne'] using hg.tendsto
    refine squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _) ?_ hlim
    filter_upwards [ball_mem_nhds (0:ℂ) hr₀] with w hw'
    by_cases h : w = 0
    · simp [h, hv, g, Real.zero_rpow hpos.ne']
    change ‖w ^ p • W w‖ ≤ _
    rw [mat_norm_smul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (hb w ⟨hw',h⟩) (by positivity : 0 ≤ ‖w‖ ^ p)).trans ?_
    unfold g
    rw [Real.div_rpow hr₀.le (norm_nonneg _), Real.rpow_sub (norm_pos_iff.mpr h), Real.rpow_natCast]
    exact le_of_eq (by ring)

end Hilbert21
