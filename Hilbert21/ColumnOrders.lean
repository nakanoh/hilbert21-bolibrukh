module
public import Hilbert21.Growth
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace Hilbert21
open Filter Set Metric Topology
open scoped Matrix Matrix.Norms.Operator

def ColForm (f : ℂ → Vec) (n : ℤ) (u : ℂ → Vec) : Prop :=
  AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ w in 𝓝[≠] (0:ℂ), f w = w ^ n • u w

def residual (L : ℂ → Mat) (α : ℂ) (n : ℤ) (u : ℂ → Vec) (w : ℂ) : Vec :=
  L w *ᵥ u w - ((n:ℂ)+α) • u w - w • deriv u w

/-- A common clearing power yields a (possibly different) integral order in each column. -/
theorem colFactor (W V : ℂ → Mat) (p : ℕ) (hV : AnalyticAt ℂ V 0)
    (he : ∀ᶠ w in 𝓝[≠] (0:ℂ), V w = w ^ p • W w)
    (hi : ∀ᶠ w in 𝓝[≠] (0:ℂ), IsUnit (W w)) (j : Fin 4) :
    ∃ (n : ℤ) (u : ℂ → Vec), ColForm (fun w => (W w).col j) n u := by
  let f := fun w => (V w).col j
  have hf : AnalyticAt ℂ f 0 := by
    have hd : DifferentiableOn ℂ f {w | AnalyticAt ℂ V w} :=
      fun _ hw => (differentiableAt_mat_col_iff.mp
        (AnalyticAt.differentiableAt hw) j).differentiableWithinAt
    exact hd.analyticAt hV.eventually_analyticAt
  have hn : ¬∀ᶠ w in 𝓝 (0:ℂ), f w = 0 := by
    intro h
    obtain ⟨w, ⟨⟨hw, hu⟩, hz⟩, hne⟩ :=
      (((he.and hi).and (h.filter_mono nhdsWithin_le_nhds)).and
        (show ∀ᶠ w in 𝓝[≠] (0:ℂ), w ≠ 0 from self_mem_nhdsWithin)).exists
    unfold f at hz
    rw [hw] at hz
    change w ^ p • (W w).col j = 0 at hz
    have heq := (smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hne)
    have hh : (W w)⁻¹ *ᵥ (W w).col j = (1 : Mat).col j :=
      congrArg (fun A : Mat => A.col j) (mat_inv_mul hu)
    rw [heq, Matrix.mulVec_zero] at hh
    simpa using congrFun hh j
  obtain ⟨m,u,ha,h0,hu⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  refine ⟨(m:ℤ) - p, u, ha, h0, ?_⟩
  filter_upwards [he, hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with w hw hy hne
  have h : w ≠ 0 := hne
  unfold f at hy
  rw [hw, sub_zero] at hy
  change w ^ p • (W w).col j = w ^ m • u w at hy
  rw [zpow_sub₀ h, zpow_natCast, zpow_natCast, div_eq_inv_mul, mul_smul, ← hy,
    inv_smul_smul₀ (pow_ne_zero p h)]


/-- On the punctured neighbourhood the differentiated leading power can
be absorbed into the scalar part of the residue. -/
theorem colResidual {f u B : ℂ → Vec} {L : ℂ → Mat} {α : ℂ} {n : ℤ}
    (hf : ColForm f n u)
    (he : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w • deriv f w = L w *ᵥ f w - α • f w - B w) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ^ n • residual L α n u w = B w := by
  filter_upwards [he, self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr hf.2.2,
    hf.1.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hw hn hfu hu
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hn)] at hfu
  have hfg : f =ᶠ[𝓝 w] fun x => x ^ n • u x := hfu
  have hd := ((hasDerivAt_zpow n w (Or.inl hn)).smul hu.differentiableAt.hasDerivAt).congr_of_eventuallyEq hfg
  have hs : w * ((n : ℂ) * w ^ (n - 1)) = (n : ℂ) * w ^ n := by
    rw [zpow_sub_one₀ hn]
    change w ≠ 0 at hn
    field_simp
  have hb : B w = L w *ᵥ f w - α • f w - w • deriv f w := by rw [hw, sub_sub_cancel]
  rw [hb, hd.deriv, hfg.eq_of_nhds, Matrix.mulVec_smul, smul_add,
    smul_smul w ((n : ℂ) * w ^ (n - 1)), hs]
  unfold residual
  module


/-- The order of the previous column cannot be smaller. The value after
normalization is retained precisely for adjacent columns of equal order. -/
theorem orderLimit {A B : ℂ → Vec} {m n : ℤ} {β : ℂ} (hb : β ≠ 0) (ha : ContinuousAt A 0)
    (hc : ContinuousAt B 0) (hne : B 0 ≠ 0)
    (he : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ^ n • A w = β • w ^ m • B w) :
    n ≤ m ∧ A 0 = (if m = n then β • B 0 else 0) := by
  have hlim {U V : ℂ → Vec} {i j : ℤ} (hu : ContinuousAt U 0) (hv : ContinuousAt V 0)
      (hij : i ≤ j) (h : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ^ i • U w = w ^ j • V w) :
      U 0 = (if j = i then V 0 else 0) := by
    have eq : U =ᶠ[𝓝[≠] (0:ℂ)] fun w => w ^ (j-i).toNat • V w := by
      filter_upwards [h, self_mem_nhdsWithin] with w hw hn
      have hne' : w ≠ 0 := hn
      apply smul_right_injective Vec (zpow_ne_zero i hne')
      dsimp only
      rw [hw, smul_smul, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hij),
        ← zpow_add₀ hne', show i + (j - i) = j by omega]
    have hcv : ContinuousAt (fun w : ℂ => w ^ (j-i).toNat • V w) 0 :=
      (continuousAt_id.pow _).smul hv
    have h0 := ((hu.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcv).mp eq).eq_of_nhds
    by_cases e : j = i
    · simpa [e] using h0
    · have hp : (j-i).toNat ≠ 0 := by omega
      simpa [zero_pow hp, e] using h0
  have hβ : ContinuousAt (fun w => β • B w) 0 := (continuousAt_const (y := β)).smul hc
  have h : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ^ n • A w = w ^ m • β • B w := by
    filter_upwards [he] with w hw
    rw [hw, smul_comm]
  have hnm : n ≤ m := by
    by_contra! hlt
    have h0 := hlim hβ ha hlt.le (h.mono fun _ e => e.symm)
    rw [ite_eq_right hlt.ne'] at h0
    exact smul_ne_zero hb hne h0
  exact ⟨hnm, hlim ha hβ hnm h⟩

/-- Right action of a single upper Jordan block on columns. -/
structure UpperJordan (D : Mat) (α β : ℂ) : Prop where
  first : ∀ X : Mat, X *ᵥ D.col 0 = α • X.col 0
  next : ∀ (X : Mat) (i : Fin 3), X *ᵥ D.col i.succ =
    α • X.col i.succ + β • X.col i.castSucc

structure OrderRecurrence (L : Mat) (α β : ℂ) (m : Fin 4 → ℤ) (v : Fin 4 → Vec) : Prop where
  first : L *ᵥ v 0 = ((m 0 : ℂ) + α) • v 0
  next : ∀ i : Fin 3, L *ᵥ v i.succ = ((m i.succ : ℂ) + α) • v i.succ +
    (if m i.castSucc = m i.succ then β • v i.castSucc else 0)

theorem residual_cont {L : ℂ → Mat} {u : ℂ → Vec} (α : ℂ) (n : ℤ)
    (hl : DifferentiableAt ℂ L 0) (hu : AnalyticAt ℂ u 0) :
    ContinuousAt (residual L α n u) 0 := by
  have h := (hasDerivAt_mat_mulVec hl.hasDerivAt hu.differentiableAt.hasDerivAt).continuousAt
  exact (h.sub ((continuousAt_const (y := ((n:ℂ) + α))).smul hu.continuousAt)).sub
    (continuousAt_id.smul hu.deriv.continuousAt)

theorem residual_zero {L : ℂ → Mat} {u : ℂ → Vec} {α : ℂ} {n : ℤ} {v : Vec}
    (h : residual L α n u 0 = v) :
    L 0 *ᵥ u 0 = ((n:ℂ) + α) • u 0 + v := by
  rw [residual, zero_smul, sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h

theorem columnOrders (R : ℝ) (L W : ℂ → Mat) (D : Mat) (α β : ℂ)
    (hr : 0 < R) (hl : DifferentiableOn ℂ L (ball 0 R))
    (hw : ScaledSystem R L W D) (hi : ∀ z ∈ punct R, IsUnit (W z))
    (hb : β ≠ 0) (hh : UpperJordan D α β) :
    ∃ (m : Fin 4 → ℤ) (U : ℂ → Mat), AnalyticAt ℂ U 0 ∧ Antitone m ∧
      (∀ j, (U 0).col j ≠ 0) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ j, (W z).col j = z ^ (m j) • (U z).col j) ∧
      OrderRecurrence (L 0) α β m (U 0).col := by
  obtain ⟨p,V,hV,_,he⟩ := regularize R L W D hr hl.continuousOn hw
  have hi' : ∀ᶠ w in 𝓝[≠] (0:ℂ), IsUnit (W w) := (eventually_mem_set.mpr (punct_mem hr)).mono hi
  choose m u hu using colFactor W V p hV he hi'
  let U := fun w => matOfCols fun j => u j w
  have hU : AnalyticAt ℂ U 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hv : ∀ᶠ w in 𝓝 (0:ℂ), ∀ i, DifferentiableAt ℂ (u i) w :=
      eventually_all.mpr fun i => Complex.analyticAt_iff_eventually_differentiableAt.mp (hu i).1
    exact hv.mono fun w h => (differentiableAt_mat_col_iff (A := U)).mpr h
  have hc (j : Fin 4) := residual_cont α (m j) (hl.differentiableAt (ball_mem_nhds _ hr)) (hu j).1
  have de (w : ℂ) (h : w ∈ punct R) := deriv_mat_gauge_col
    (hw.diff.differentiableAt ((punct_open R).mem_nhds h)) (hw.eqn w h)
  have hh0 := colResidual (α := α) (L := L) (B := fun _ => 0) (hu 0) (by
    filter_upwards [punct_mem hr] with w h
    rw [de w h, hh.first, sub_zero])
  have h0 : residual L α (m 0) (u 0) 0 = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq ((hc 0).tendsto.mono_left (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      tendsto_const_nhds ?_
    filter_upwards [hh0, self_mem_nhdsWithin] with w h hw0
    exact (smul_eq_zero.mp h).resolve_left (zpow_ne_zero _ (show w ≠ 0 from hw0))
  have step (i : Fin 3) : m i.succ ≤ m i.castSucc ∧
      residual L α (m i.succ) (u i.succ) 0 =
        (if m i.castSucc = m i.succ then β • u i.castSucc 0 else 0) := by
    have e := colResidual (α := α) (L := L) (B := fun w => β • (W w).col i.castSucc)
      (hu i.succ) (by
        filter_upwards [punct_mem hr] with w h
        rw [de w h, hh.next, sub_add_eq_sub_sub])
    apply orderLimit hb (hc i.succ) (hu i.castSucc).1.continuousAt (hu i.castSucc).2.1
    filter_upwards [e, (hu i.castSucc).2.2] with w h h'
    rw [h,h']
  refine ⟨m,U,hU,Fin.antitone_iff_succ_le.mpr (fun i => (step i).1),
    fun i => (hu i).2.1, eventually_all.mpr (fun i => (hu i).2.2), ?_, ?_⟩
  · simpa only [add_zero] using! residual_zero h0
  · exact fun i => residual_zero (step i).2

end Hilbert21
