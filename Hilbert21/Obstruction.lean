module
public import Hilbert21.ColumnOrders
public import Hilbert21.LeadingBasis
public import Hilbert21.ThreeCharts
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace Hilbert21
open Filter Set Metric Topology
open scoped Matrix Matrix.Norms.Operator

def LocalLimit (φ : ℂ → ℂ) (f : ℂ → ℂ) (b : ℂ) : Prop :=
  Tendsto (fun w => f (φ w)) (𝓝[≠] (0:ℂ)) (𝓝 b)

theorem jordanRight (α : ℂ) : UpperJordan (H α) α period⁻¹ := by
  constructor
  · intro X
    ext k
    change ∑ j, X k j * H α j 0 = α * X k 0
    simp [H,J,Fin.sum_univ_four,Matrix.one_apply,mul_comm]
  intro X i
  ext k
  change ∑ j, X k j * H α j i.succ = α * X k i.succ + period⁻¹ * X k i.castSucc
  fin_cases i <;> simp [H,J,Fin.sum_univ_four,Matrix.one_apply] <;> ring

/-- Vanishing of the minor exponent forces all four orders to agree. -/
theorem trace_orders {m : Fin 4 → ℤ} (hm : Antitone m)
    (he : m 0 + m 1 - m 2 - m 3 = 0) :
    ∑ j, (m j : ℂ) = 4 * (m 0 : ℂ) := by
  have ha := hm (show (0:Fin 4) ≤ 1 by decide)
  have hb := hm (show (1:Fin 4) ≤ 2 by decide)
  have hc := hm (show (2:Fin 4) ≤ 3 by decide)
  rw [Fin.sum_univ_four, show m 1 = m 0 by omega, show m 2 = m 0 by omega,
    show m 3 = m 0 by omega]
  ring

/-- The chart limit exists. A nonzero value imposes a trace congruence. -/
theorem chartLimit {φ f : ℂ → ℂ} {R₀ : Mat} {α c : ℂ} {i j : Fin 4}
    (hw : ChartWitness φ R₀ α c i j f) :
    ∃ b : ℂ, LocalLimit φ f b ∧ (b ≠ 0 → ∃ n : ℤ, R₀.trace = 4 * α + 4 * (n : ℂ)) := by
  obtain ⟨L,W,hL,hR,hg,hf⟩ := hw
  have hsys : ScaledSystem chartRadius L W (H α) := ⟨hg.diff,hg.eqn⟩
  obtain ⟨m,U,hU,hm,hv,hu,hrec⟩ := columnOrders _ _ _ _ α period⁻¹ rad_pos hL hsys
    hg.unit (inv_ne_zero period_ne) (jordanRight α)
  obtain ⟨hi,ht⟩ := leadingBasis (L 0) α period⁻¹ m (U 0).col
    (inv_ne_zero period_ne) hm hv hrec.first hrec.next
  let e := m 0 + m 1 - m 2 - m 3
  have hn : 0 ≤ e := by
    have h02 := hm (show (0:Fin 4) ≤ 2 by decide)
    have h13 := hm (show (1:Fin 4) ≤ 3 by decide)
    unfold e
    omega
  let g := fun z : ℂ => c * (z ^ e.toNat * ratio (U z) i j)
  have hc : ContinuousAt g 0 := continuousAt_const.mul
    ((continuousAt_id.pow e.toNat).mul (ratio_cont hU.continuousAt hi i j))
  refine ⟨g 0, ?_, ?_⟩
  · apply (hc.tendsto.mono_left (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).congr'
    filter_upwards [punct_mem rad_pos,hu] with z hz h
    rw [hf z hz,ratio_factor (W z) (U z) m z hz.2 h]
    change c * (z ^ e.toNat * ratio (U z) i j) = c * (z ^ e * ratio (U z) i j)
    rw [← zpow_natCast, Int.toNat_of_nonneg hn]
  intro hb
  have he : e = 0 := by
    by_contra hne
    exact hb (by simp [g, zero_pow (show e.toNat ≠ 0 by omega)])
  refine ⟨m 0, ?_⟩
  rw [← hR, ht, trace_orders hm he]

/-- Extend the scalar invariant at both finite punctures with the measured limits. -/
theorem fillFinite {f : ℂ → ℂ} {a b : ℂ} (hd : DifferentiableOn ℂ f ordinarySet)
    (ha : LocalLimit zeroChart f a) (hb : LocalLimit oneChart f b) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ EqOn g f ordinarySet ∧ g 0 = a ∧ g 1 = b := by
  let g (z : ℂ) := if z = 0 then a else if z = 1 then b else f z
  have h0 : g 0 = a := by simp [g]
  have h1 : g 1 = b := by simp [g]
  have he : EqOn g f ordinarySet := by
    intro z hz
    simp [g, hz.1, hz.2]
  have ho : IsOpen ordinarySet :=
    (isOpen_ne_fun continuous_id continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const)
  have hg {z : ℂ} (hz : z ∈ ordinarySet) : DifferentiableAt ℂ g z := by
    apply (hd.differentiableAt (ho.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with w hw using he hw
  have ha' : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ ordinarySet := by
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin zero_ne_one] with z hz h
    exact ⟨hz, h⟩
  have hb' : ∀ᶠ z in 𝓝[≠] (1:ℂ), z ∈ ordinarySet := by
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin one_ne_zero] with z hz h
    exact ⟨h, hz⟩
  have hc0 : ContinuousAt g 0 := by
    rw [continuousAt_iff_punctured_nhds, h0]
    exact Tendsto.congr' (ha'.mono fun _ hz => (he hz).symm) ha
  have hc1 : ContinuousAt g 1 := by
    have ht : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 1) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : ContinuousAt (fun z : ℂ => z - 1) 1 := continuousAt_id.sub continuousAt_const
        simpa only [sub_self] using (h.continuousWithinAt (s := {(1:ℂ)}ᶜ)).tendsto
      · filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.mpr hz
    rw [continuousAt_iff_punctured_nhds, h1]
    apply (Tendsto.comp hb ht).congr'
    filter_upwards [hb'] with z hz
    simp [oneChart, he hz]
  refine ⟨g, ?_, he, h0, h1⟩
  intro z
  by_cases hz : z = 0
  · subst z
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (ha'.mono fun _ hw => hg hw) hc0).differentiableAt
  by_cases hw : z = 1
  · subst z
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (hb'.mono fun _ hu => hg hu) hc1).differentiableAt
  exact hg ⟨hz, hw⟩


/-- Changing a function at the two finite singularities leaves its
limit at infinity unchanged. Apply Liouville to the entire extension. -/
theorem infinityConstant {f g : ℂ → ℂ} {b : ℂ} (hd : Differentiable ℂ g)
    (he : EqOn g f ordinarySet) (hb : LocalLimit infinityChart f b) (x : ℂ) :
    g x = b := by
  apply hd.apply_eq_of_tendsto_cocompact x
  have hi : Tendsto Inv.inv (cocompact ℂ) (𝓝[≠] (0 : ℂ)) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  unfold LocalLimit at hb
  refine (hb.comp hi).congr' ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
    (isCompact_singleton (x := (1 : ℂ))).compl_mem_cocompact] with z hz ho
  simpa only [Function.comp_apply, infinityChart, inv_inv] using (he (x := z) ⟨hz, ho⟩).symm


theorem trace_obstruction {P Q : Mat} {a b k : ℤ}
    (h0 : P.trace = 4 * 0 + 4 * (a:ℂ))
    (h1 : Q.trace = 4 * 0 + 4 * (b:ℂ))
    (hi : (-P-Q).trace = 4 * (1/2) + 4 * (k:ℂ)) : False := by
  rw [Matrix.trace_sub, Matrix.trace_neg, h0, h1] at hi
  have e : (4:ℂ) * ((a:ℂ) + b + k) + 2 = 0 := by linear_combination -hi
  have he : 4 * (a+b+k) + 2 = 0 := by exact_mod_cast e
  omega

/-- Bolibrukh's obstruction with prescribed vertices, residues free and a common
initial basis. Every entry in this proof is derived from the segment equations. -/
theorem bolibrukh_noRealization : NoRealization := by
  intro P Q X h
  obtain ⟨i,j,f,hd,_,hne,h0,h1,hi⟩ := threeCharts P Q X h
  obtain ⟨a,ha,ta⟩ := chartLimit h0
  obtain ⟨b,hb,tb⟩ := chartLimit h1
  obtain ⟨k,hk,tk⟩ := chartLimit hi
  obtain ⟨g,hg,he,e0,e1⟩ := fillFinite hd ha hb
  have hc := infinityConstant hg he hk
  have hkn : k ≠ 0 := by
    rw [← hc u,he (show u ∈ ordinarySet by simp [ordinarySet,u,Complex.ext_iff])]
    exact hne
  obtain ⟨_,t0⟩ := ta (by rw [← e0,hc]; exact hkn)
  obtain ⟨_,t1⟩ := tb (by rw [← e1,hc]; exact hkn)
  obtain ⟨_,ti⟩ := tk hkn
  exact trace_obstruction t0 t1 ti

/-- The universal claim for the strong three-puncture Fuchsian problem fails. -/
theorem strongRiemannHilbert_false :
    ¬ (∀ (A B C : Mat), CompatibleMonodromy A B C →
      ∃ P Q X, LoopRealization P Q X B A C) := by
  intro h
  obtain ⟨P,Q,X,hx⟩ := h matA matB matC matABC_compatible
  exact bolibrukh_noRealization P Q X hx

end Hilbert21
