module
public import Hilbert21.DiskPicard
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace Hilbert21
open Set Metric Filter Topology
open scoped Matrix.Norms.Operator

def Side (up : Bool) : Set ℂ :=
  {z | (if up then 0 ≤ z.im else z.im ≤ 0) ∧ z ≠ 0 ∧ z ≠ 1}

def base (up : Bool) : ℂ := if up then Complex.I else -Complex.I

def GoodDisk (b c : ℂ) (r : ℝ) : Prop :=
  b ∈ ball c r ∧ ∀ z ∈ closedBall c r, z ≠ 0 ∧ z ≠ 1

/-- The disk contains both the fixed base and the requested ordinary point.
A high centre above or below the point places both poles strictly farther away. -/
theorem sideDisk (up : Bool) (z : ℂ) (hz : z ∈ Side up) :
    ∃ (c : ℂ) (r : ℝ), GoodDisk (base up) c r ∧ z ∈ ball c r := by
  obtain ⟨hs, h0, h1⟩ := hz
  obtain ⟨T, hT⟩ := exists_gt (max |z.im| ((z.re ^ 2 + 1) / 2))
  obtain ⟨hyt, hxt⟩ := max_lt_iff.mp hT
  let c : ℂ := ⟨z.re, if up then T else -T⟩
  have hbase : dist (base up) c ^ 2 < T ^ 2 := by
    cases up <;> simp [base, c, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply] <;>
      nlinarith
  have hfar (p : ℂ) (hp : p.im = 0) : T ^ 2 ≤ dist p c ^ 2 := by
    cases up <;> simp [c, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, hp] <;>
      nlinarith [sq_nonneg (p.re - z.re)]
  have hcloser (p : ℂ) (hp : p.im = 0) (hne : z ≠ p) : dist z c < dist p c := by
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg]
    have hsq := sq_pos_of_pos (dist_pos.mpr hne)
    have hi := abs_lt.mp hyt
    cases up
    · change z.im ≤ 0 at hs
      simp [c, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, hp] at hsq ⊢
      nlinarith [mul_nonneg (neg_nonneg.mpr hs) (show 0 ≤ T + z.im by linarith)]
    · change 0 ≤ z.im at hs
      simp [c, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, hp] at hsq ⊢
      nlinarith [mul_nonneg hs (show 0 ≤ T - z.im by linarith)]
  have hsep (p : ℂ) (hp : p.im = 0) (hne : z ≠ p) :
      max (dist (base up) c) (dist z c) < dist p c :=
    max_lt ((sq_lt_sq₀ dist_nonneg dist_nonneg).mp (hbase.trans_le (hfar p hp)))
      (hcloser p hp hne)
  obtain ⟨r, hr, hrad⟩ := exists_between
    (lt_min (hsep 0 Complex.zero_im h0) (hsep 1 Complex.one_im h1))
  obtain ⟨hrb, hrz⟩ := max_lt_iff.mp hr
  obtain ⟨hr0, hr1⟩ := lt_min_iff.mp hrad
  refine ⟨c, r, ⟨mem_ball.mpr hrb, ?_⟩, mem_ball.mpr hrz⟩
  intro w hw
  exact ⟨fun he => hr0.not_ge (he ▸ mem_closedBall.mp hw),
    fun he => hr1.not_ge (he ▸ mem_closedBall.mp hw)⟩


theorem frameComparison (F U V : ℂ → Mat) (s : Set ℂ)
    (ho : IsOpen s) (hc : IsPreconnected s) (hu : Frame F s U) (hv : Frame F s V)
    (z₀ : ℂ) (hz : z₀ ∈ s) :
    ∀ z ∈ s, V z = U z * ((U z₀)⁻¹ * V z₀) := by
  intro z h
  exact solution_eq_mul ho hc hu.ode hv.ode hu.unit hz
    (by rw [← mul_assoc, mat_mul_inv (hu.unit _ hz), one_mul]) h

theorem Frame.restrict {F Y : ℂ → Mat} {s t : Set ℂ} (hf : Frame F s Y) (h : t ⊆ s) :
    Frame F t Y := ⟨fun z hz => hf.unit z (h hz), fun z hz => hf.ode z (h hz)⟩

/-- A branch with specified initial value on a disk. -/
structure DiskBranch (F : ℂ → Mat) (b : ℂ) (X : Mat) where
  center : ℂ
  radius : ℝ
  good : GoodDisk b center radius
  sol : ℂ → Mat
  init : sol b = X
  frame : Frame F (ball center radius) sol

namespace DiskBranch
variable {F : ℂ → Mat} {b : ℂ} {X : Mat}

def domain (p : DiskBranch F b X) := ball p.center p.radius

theorem agree (p q : DiskBranch F b X) (z : ℂ) (hp : z ∈ p.domain) (hq : z ∈ q.domain) :
    p.sol z = q.sol z := by
  have ho : IsOpen (p.domain ∩ q.domain) := isOpen_ball.inter isOpen_ball
  have hc : IsPreconnected (p.domain ∩ q.domain) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  exact solution_eqOn ho hc (q.frame.restrict inter_subset_right).ode
    (p.frame.restrict inter_subset_left).ode (q.frame.restrict inter_subset_right).unit
    (x := b) ⟨p.good.1, q.good.1⟩ (p.init.trans q.init.symm) ⟨hp,hq⟩

def cover (F : ℂ → Mat) (b : ℂ) (X : Mat) := ⋃ p : DiskBranch F b X, p.domain

theorem cover_open : IsOpen (cover F b X) := isOpen_iUnion fun _ => isOpen_ball

theorem cover_ordinary {z : ℂ} (hz : z ∈ cover F b X) : z ≠ 0 ∧ z ≠ 1 := by
  obtain ⟨p,h⟩ := mem_iUnion.mp hz
  exact p.good.2 z (ball_subset_closedBall h)

open Classical in
def glue (F : ℂ → Mat) (b : ℂ) (X : Mat) (z : ℂ) : Mat :=
  if hz : z ∈ cover F b X then (mem_iUnion.mp hz).choose.sol z else 0

theorem glue_eq (p : DiskBranch F b X) {z : ℂ} (hz : z ∈ p.domain) :
    glue F b X z = p.sol z := by
  have h : z ∈ cover F b X := mem_iUnion.mpr ⟨p,hz⟩
  rw [glue, dite_eq_left h]
  exact agree _ p z (mem_iUnion.mp h).choose_spec hz

theorem glue_frame : Frame F (cover F b X) (glue F b X) := by
  constructor
  · intro z hz
    obtain ⟨p,h⟩ := mem_iUnion.mp hz
    rw [glue_eq p h]
    exact p.frame.unit _ h
  intro z hz
  obtain ⟨p,h⟩ := mem_iUnion.mp hz
  rw [glue_eq p h]
  apply (p.frame.ode z h).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds h] with w hw
  exact glue_eq p hw

end DiskBranch

/-- The union of all eligible disks crosses the ordinary real axis. -/
theorem halfPlaneFrame (up : Bool) (P Q X : Mat) (hx : IsUnit X) :
    ∃ (s : Set ℂ) (Y : ℂ → Mat), IsOpen s ∧ Side up ⊆ s ∧
      s ⊆ {z | z ≠ 0 ∧ z ≠ 1} ∧ Y (base up) = X ∧ Frame (coefficient P Q) s Y := by
  let F := coefficient P Q
  let b := base up
  have hs : Side up ⊆ DiskBranch.cover F b X := by
    intro w hw
    obtain ⟨c,r,hc,hw'⟩ := sideDisk up w hw
    have hd := coefficient_differentiableOn P Q (s := ball c r)
      (fun v hv => hc.2 v (ball_subset_closedBall hv))
    obtain ⟨K,hK,hb⟩ := coefficient_bound_ball P Q c r hc.2
    obtain ⟨Y,hy,hf⟩ := diskFrame F c b r X hx hc.1 hd ⟨K,hK.le,hb⟩
    exact mem_iUnion.mpr ⟨⟨c,r,hc,Y,hy,hf⟩,hw'⟩
  have hbase : b ∈ Side up := by cases up <;> simp [Side,b,base,Complex.ext_iff]
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs hbase)
  exact ⟨_, _, DiskBranch.cover_open, hs, fun _ h => DiskBranch.cover_ordinary h,
    (DiskBranch.glue_eq p hp).trans p.init, DiskBranch.glue_frame⟩

end Hilbert21
