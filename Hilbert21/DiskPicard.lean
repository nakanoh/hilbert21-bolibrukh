module

public import Hilbert21.MatrixCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public noncomputable section
namespace Hilbert21
open Set Metric
open scoped Matrix.Norms.Operator

/-- An invertible fundamental matrix, with the coefficient on the left. -/
structure Frame (F : ℂ → Mat) (s : Set ℂ) (Y : ℂ → Mat) : Prop where
  unit : ∀ z ∈ s, IsUnit (Y z)
  ode : ∀ z ∈ s, HasDerivAt Y (F z * Y z) z

theorem Frame.diff {F Y : ℂ → Mat} {s : Set ℂ} (h : Frame F s Y) :
    DifferentiableOn ℂ Y s :=
  fun z hz => (h.ode z hz).differentiableAt.differentiableWithinAt

namespace Picard

variable {a c z : ℂ} {R K : ℝ}

/-- Primitives based at a point that need not be the centre. -/
theorem iterates (L : ℂ → Mat → Mat) (a : ℂ)
    (hd : ∀ f : ℂ → Mat, DifferentiableOn ℂ f (ball c R) →
      DifferentiableOn ℂ (fun w => L w (f w)) (ball c R)) :
    ∃ U : ℕ → ℂ → Mat, U 0 = (fun _ => 1) ∧
      ∀ n, U (n+1) a = 0 ∧
        ∀ w ∈ ball c R, HasDerivAt (U (n+1)) (L w (U n w)) w := by
  let S := {f : ℂ → Mat // DifferentiableOn ℂ f (ball c R)}
  have hstep (f : S) : ∃ g : S, g.val a = 0 ∧
      ∀ w ∈ ball c R, HasDerivAt g.val (L w (f.val w)) w := by
    obtain ⟨g, hg, hg'⟩ := (hd f.val f.property).isExactOn_ball.with_val_at a 0
    exact ⟨⟨g, fun w hw => (hg' w hw).differentiableAt.differentiableWithinAt⟩, hg, hg'⟩
  let step : S → S := fun f => (hstep f).choose
  let U : ℕ → S := Nat.rec ⟨fun _ => 1, differentiableOn_const _⟩ (fun _ f => step f)
  exact ⟨fun n => (U n).val, rfl, fun n => (hstep (U n)).choose_spec⟩

/-- Integrate the scalar comparison polynomial along the segment from a to z. -/
theorem primitive_estimate (ha : a ∈ ball c R) (hz : z ∈ ball c R)
    (n : ℕ) (C : ℝ) {Y D : ℂ → Mat} (hy : Y a = 0)
    (hd : ∀ w ∈ ball c R, HasDerivAt Y (D w) w)
    (hb : ∀ w ∈ ball c R, ‖D w‖ ≤ C * ‖w-a‖ ^ n) :
    ‖Y z‖ ≤ C * ‖z-a‖ ^ (n+1) / (n+1 : ℝ) := by
  let g := (AffineMap.lineMap a z : ℝ → ℂ)
  have hmem : MapsTo g (Icc 0 1) (ball c R) := (convex_ball _ _).mapsTo_lineMap ha hz
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => Y (g t)) ((z-a) • D (g t)) t :=
    hasDerivAt_mat_comp (hd _ (hmem ht)) AffineMap.hasDerivAt_lineMap
  let A := C * ‖z-a‖ ^ (n+1)
  let B := fun t : ℝ => A * t ^ (n+1) / (n+1 : ℝ)
  have hb' (t : ℝ) : HasDerivAt B (A * t ^ n) t := by
    have ht := ((hasDerivAt_pow (n+1) t).const_mul A).div_const (n+1 : ℝ)
    convert ht using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  have hbound (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖(z-a) • D (g t)‖ ≤ A * t ^ n := by
    have hg' : ‖g t - a‖ = t * ‖z-a‖ := by
      simp [g, AffineMap.lineMap_apply_module', Real.norm_of_nonneg ht.1]
    rw [mat_norm_smul]
    refine (mul_le_mul_of_nonneg_left (hb _ (hmem (mem_Icc_of_Ico ht))) (norm_nonneg _)).trans ?_
    rw [hg', mul_pow]
    unfold A
    rw [pow_succ]
    exact le_of_eq (by ring)
  have h0 : ‖Y (g 0)‖ ≤ B 0 := by simp [B, g, hy]
  have H := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => Y (g t)) (f' := fun t => (z-a) • D (g t))
    (a := 0) (b := 1) (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (mem_Icc_of_Ico ht)).hasDerivWithinAt) h0 hb' hbound
    (right_mem_Icc.mpr zero_le_one)
  simpa [g, B, A] using H

/-- The same majorant works for both actions, including a zero bound. -/
theorem solve (L : ℂ → Mat → Mat) (ha : a ∈ ball c R) (hk : 0 ≤ K)
    (hd : ∀ f : ℂ → Mat, DifferentiableOn ℂ f (ball c R) →
      DifferentiableOn ℂ (fun w => L w (f w)) (ball c R))
    (hb : ∀ w ∈ ball c R, ∀ M, ‖L w M‖ ≤ K * ‖M‖)
    (hs : ∀ w, ∀ f : ℕ → Mat, Summable f →
      (∑' n, L w (f n)) = L w (∑' n, f n)) :
    ∃ Y : ℂ → Mat, Y a = 1 ∧ ∀ w ∈ ball c R, HasDerivAt Y (L w (Y w)) w := by
  obtain ⟨U, h0, h⟩ := iterates L a hd
  have est (n : ℕ) (w : ℂ) (hw : w ∈ ball c R) :
      ‖U n w‖ ≤ (K * ‖w-a‖) ^ n / n.factorial := by
    induction n generalizing w with
    | zero => simp [h0]
    | succ n ih =>
      have hD (v : ℂ) (hv : v ∈ ball c R) :
          ‖L v (U n v)‖ ≤ (K ^ (n+1) / n.factorial) * ‖v-a‖ ^ n := by
        refine (hb v hv _).trans ((mul_le_mul_of_nonneg_left (ih v hv) hk).trans ?_)
        rw [mul_pow, pow_succ]
        exact le_of_eq (by ring)
      refine (primitive_estimate ha hw n _ (h n).1 (D := fun v => L v (U n v))
        (h n).2 hD).trans ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
      exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)
  let b := fun n : ℕ => (K * (2 * R)) ^ n / n.factorial
  have bs : Summable b := Real.summable_pow_div_factorial _
  have ub (n : ℕ) (w : ℂ) (hw : w ∈ ball c R) : ‖U n w‖ ≤ b n := by
    have hr : ‖w-a‖ ≤ 2 * R := by
      rw [← dist_eq_norm, two_mul]
      exact (dist_triangle_right w a c).trans (add_le_add (mem_ball.mp hw).le (mem_ball.mp ha).le)
    exact (est n w hw).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hk (norm_nonneg _)) (mul_le_mul_of_nonneg_left hr hk) _)
      (Nat.cast_nonneg _))
  have su (w : ℂ) (hw : w ∈ ball c R) : Summable fun n => U n w :=
    .of_norm_bounded bs fun n => ub n w hw
  let Y := fun w => (1 : Mat) + ∑' n : ℕ, U (n+1) w
  have hY (w : ℂ) (hw : w ∈ ball c R) : (∑' n, U n w) = Y w := by
    rw [(su w hw).tsum_eq_zero_add, h0]
  refine ⟨Y, ?_, ?_⟩
  · simp [Y, fun n => (h n).1]
  intro w hw
  have H := hasDerivAt_tsum_of_isPreconnected (g := fun n => U (n+1))
    (g' := fun n v => L v (U n v)) (bs.mul_left K) isOpen_ball
    (convex_ball c R).isPreconnected (fun n => (h n).2)
    (fun n v hv => (hb v hv _).trans (mul_le_mul_of_nonneg_left (ub n v hv) hk))
    ha (by simp [fun n => (h n).1]) hw
  rw [← hY w hw, ← hs w _ (su w hw)]
  exact H.const_add 1

end Picard

theorem diskPicard (F : ℂ → Mat) (c z₀ : ℂ) (R K : ℝ)
    (hz : z₀ ∈ ball c R) (hk : 0 ≤ K)
    (hd : DifferentiableOn ℂ F (ball c R))
    (hb : ∀ z ∈ ball c R, ‖F z‖ ≤ K) :
    ∃ U V : ℂ → Mat, U z₀ = 1 ∧ V z₀ = 1 ∧ Frame F (ball c R) U ∧
      ∀ z ∈ ball c R, HasDerivAt V (-(V z * F z)) z ∧ V z = (U z)⁻¹ := by
  obtain ⟨U, hu, du⟩ := Picard.solve (fun w M => F w * M) hz hk
    (fun _ hf => hd.mul hf)
    (fun w hw M => (mat_norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb w hw) (norm_nonneg M)))
    (fun w _ h => h.tsum_mul_left (F w))
  obtain ⟨V, hv, dv⟩ := Picard.solve (fun w M => -(M * F w)) hz hk
    (fun _ hf => (hf.mul hd).neg)
    (fun w hw M => by
      rw [norm_neg, mul_comm K]
      exact (mat_norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hb w hw) (norm_nonneg M)))
    (fun w _ h => (h.hasSum.mul_right (F w)).neg.tsum_eq)
  have H := fun z hz' => dual_solution_isUnit isOpen_ball (convex_ball c R).isPreconnected
    dv du hz (by rw [hu, hv, mul_one]) (y := z) hz'
  exact ⟨U, V, hu, hv, ⟨fun z h => (H z h).1, du⟩,
    fun z h => ⟨dv z h, (H z h).2.2.1.symm⟩⟩

theorem diskFrame (F : ℂ → Mat) (c z₀ : ℂ) (R : ℝ) (X : Mat)
    (hx : IsUnit X) (hz : z₀ ∈ ball c R)
    (hd : DifferentiableOn ℂ F (ball c R))
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ ball c R, ‖F z‖ ≤ K) :
    ∃ Y : ℂ → Mat, Y z₀ = X ∧ Frame F (ball c R) Y := by
  obtain ⟨K, hk, hb⟩ := hb
  obtain ⟨U, _, hu, _, hf, _⟩ := diskPicard F c z₀ R K hz hk hd hb
  exact ⟨fun w => U w * X, by simp [hu],
    fun w hw => (hf.unit w hw).mul hx, fun w hw => hasDerivAt_mat_ode_mul_const (hf.ode w hw) X⟩

end Hilbert21
