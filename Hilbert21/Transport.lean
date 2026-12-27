module
public import Hilbert21.Problem
public import Hilbert21.HalfPlane

@[expose] public noncomputable section
namespace Hilbert21
open Set Filter Metric Topology
open scoped Matrix.Norms.Operator

def RealJump (x : ℝ) : Mat :=
  if x < 0 then 1 else if x < 1 then matB else matA * matB

structure NormalizedFrames (P Q X : Mat) (s t : Set ℂ) (U V : ℂ → Mat) : Prop where
  os : IsOpen s
  ot : IsOpen t
  upper : Side true ⊆ s
  lower : Side false ⊆ t
  top : Frame (fuchs P Q) s U
  bot : Frame (fuchs P Q) t V
  init : U u = X
  jump : ∀ x : ℝ, x ≠ 0 → x ≠ 1 → ∀ᶠ z in 𝓝 (x:ℂ), V z = U z * RealJump x

theorem jump_interval {P Q Jm : Mat} {U V : ℂ → Mat} {s t : Set ℂ}
    (os : IsOpen s) (ot : IsOpen t) (hs : Side true ⊆ s) (ht : Side false ⊆ t)
    (hu : Frame (fuchs P Q) s U) (hv : Frame (fuchs P Q) t V)
    {I : Set ℝ} (hc : IsPreconnected I) (ha : ∀ y ∈ I, y ≠ 0 ∧ y ≠ 1)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (he : V x = U x * Jm) :
    ∀ᶠ z in 𝓝 (y:ℂ), V z = U z * Jm := by
  have hsub : Complex.ofReal '' I ⊆ s ∩ t := by
    rintro _ ⟨v,hv',rfl⟩
    have hh (b : Bool) : (v:ℂ) ∈ Side b := by
      simp [Side, (ha v hv').1, (ha v hv').2]
    exact ⟨hs (hh _), ht (hh _)⟩
  let C := connectedComponentIn (s ∩ t) (x:ℂ)
  have hC : Complex.ofReal '' I ⊆ C :=
    (hc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hx) hsub
  have ho : IsOpen C := (os.inter ot).connectedComponentIn
  have hst : C ⊆ s ∩ t := connectedComponentIn_subset _ _
  have hU := hu.restrict (hst.trans inter_subset_left)
  have hV := hv.restrict (hst.trans inter_subset_right)
  filter_upwards [ho.mem_nhds (hC (mem_image_of_mem _ hy))] with z hz
  exact solution_eq_mul ho isPreconnected_connectedComponentIn hU.ode hV.ode hU.unit
    (hC (mem_image_of_mem _ hx)) he hz

theorem jump_point {P Q X D Jm : Mat} {U V : ℂ → Mat} {s t : Set ℂ}
    (hs : Side true ⊆ s) (ht : Side false ⊆ t)
    (hu : Frame (fuchs P Q) s U) (hv : Frame (fuchs P Q) t V)
    (hU : U u = X) (hV : V d = D) {x : ℂ} (hx : x.im = 0)
    (h : PolygonalTransport P Q u [x] d (X * Jm) D) : V x = U x * Jm := by
  obtain ⟨_,h1,h2⟩ := SegmentTransport.comp_iff.mp h
  apply crossing_of_frames h hU hV
  · intro a ha
    apply hu.ode _ (hs ⟨?_,h1.avoids a ha⟩)
    simp [segPoint_def,Complex.mul_im,u,hx]
    linarith [ha.2]
  · intro a ha
    apply hv.ode _ (ht ⟨?_,h2.avoids.reverse a ha⟩)
    simp [segPoint_def,Complex.mul_im,d,hx]
    linarith [ha.2]

/-- Fix the lower solution at the common end of the three crossing paths. -/
theorem normalizedFrames (P Q X : Mat) (h : LoopRealization P Q X matB matA matC) :
    ∃ (s t : Set ℂ) (U V : ℂ → Mat), NormalizedFrames P Q X s t U V := by
  obtain ⟨D,hD⟩ := h.crossings
  obtain ⟨s,U,os,hs,_,hU,hu⟩ := halfPlaneFrame true P Q X h.initial
  obtain ⟨t,V,ot,ht,_,hV,hv⟩ := halfPlaneFrame false P Q D hD.terminal
  have hL := jump_point (Jm := 1) hs ht hu hv hU hV (x := l)
    (by simp [l]) (by simpa using hD.left)
  have hM := jump_point hs ht hu hv hU hV (x := m) (by norm_num [m]) hD.middle
  have hR := jump_point hs ht hu hv hU hV (x := r) (by norm_num [r]) hD.right
  refine ⟨s,t,U,V,os,ot,hs,ht,hu,hv,hU,?_⟩
  intro x hx h1
  unfold RealJump
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [ite_eq_left hneg]
    refine jump_interval os ot hs ht hu hv (I := Iio 0) isPreconnected_Iio ?_
      (x := -1) (by norm_num) hneg ?_
    · intro y hy
      change y < 0 at hy
      exact ⟨hy.ne, (hy.trans zero_lt_one).ne⟩
    · simpa [l] using hL
  rw [ite_eq_right hpos.not_gt]
  rcases lt_or_gt_of_ne h1 with hlo | hhi
  · rw [ite_eq_left hlo]
    refine jump_interval os ot hs ht hu hv (I := Ioo 0 1) isPreconnected_Ioo
      (fun _ hy => ⟨hy.1.ne',hy.2.ne⟩) (x := 1/2) (by norm_num) ⟨hpos,hlo⟩ ?_
    simpa [m] using hM
  rw [ite_eq_right hhi.not_gt]
  refine jump_interval os ot hs ht hu hv (I := Ioi 1) isPreconnected_Ioi ?_
    (x := 2) (by norm_num) hhi ?_
  · intro y hy
    change 1 < y at hy
    exact ⟨(zero_lt_one.trans hy).ne',hy.ne'⟩
  · simpa [r] using hR

end Hilbert21
