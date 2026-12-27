module
public import Hilbert21.MatrixCalculus
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace Hilbert21
open scoped Matrix Matrix.Norms.Operator

def leadD (a b c d x y z : ℂ) : Mat :=
  !![a,x,0,0; 0,b,y,0; 0,0,c,z; 0,0,0,d]

/-- Descend the last nonzero coordinate in the invariant kernel. -/
theorem leadUnit (L X : Mat) (a b c d x y z : ℂ)
    (hv : ∀ i, X.col i ≠ 0) (he : L * X = X * leadD a b c d x y z)
    (hx : a = b ↔ x ≠ 0) (hy : b = c ↔ y ≠ 0) (hz : c = d ↔ z ≠ 0)
    (hac : a = c → a = b) (had : a = d → a = c) (hbd : b = d → b = c) :
    IsUnit X := by
  let D := leadD a b c d x y z
  let N (w : Vec) (s : ℂ) := D *ᵥ w - s • w
  have stable (w : Vec) (h : X *ᵥ w = 0) (s : ℂ) : X *ᵥ N w s = 0 := by
    unfold N D
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← he,
      ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, smul_zero, sub_zero]
  have single (w : Vec) (hw : X *ᵥ w = 0) (j : Fin 4) (h : ∀ i, i ≠ j → w i = 0) :
      w j = 0 := by
    have e : w j • X.col j = X *ᵥ w := by
      ext i
      change w j * X i j = ∑ k, X i k * w k
      rw [Finset.sum_eq_single j, mul_comm]
      · intro k _ hkj
        rw [h k hkj, mul_zero]
      · simp
    exact (smul_eq_zero.mp (e.trans hw)).resolve_right (hv j)
  have row0 (w : Vec) (s : ℂ) : N w s 0 = (a-s)*w 0 + x*w 1 := by
    simp only [N, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp [D, leadD, dotProduct, Fin.sum_univ_four]
    ring
  have row1 (w : Vec) (s : ℂ) : N w s 1 = (b-s)*w 1 + y*w 2 := by
    simp only [N, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp [D, leadD, dotProduct, Fin.sum_univ_four]
    ring
  have row2 (w : Vec) (s : ℂ) : N w s 2 = (c-s)*w 2 + z*w 3 := by
    simp only [N, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp [D, leadD, dotProduct, Fin.sum_univ_four]
    ring
  have row3 (w : Vec) (s : ℂ) : N w s 3 = (d-s)*w 3 := by
    simp only [N, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp [D, leadD, dotProduct, Fin.sum_univ_four]
    ring
  have k0 (w : Vec) (hw : X *ᵥ w = 0) (e1 : w 1 = 0) (e2 : w 2 = 0) (e3 : w 3 = 0) : w 0 = 0 := by
    exact single w hw 0 (by intro l; fin_cases l <;> simp [e1, e2, e3])
  have k1 (w : Vec) (hw : X *ᵥ w = 0) (e2 : w 2 = 0) (e3 : w 3 = 0) : w 1 = 0 := by
    have f3 : N w b 3 = 0 := by simp [row3, e3]
    have f2 : N w b 2 = 0 := by simp [row2, e2, e3]
    have f1 : N w b 1 = 0 := by simp [row1, e2]
    have f0 := k0 _ (stable w hw b) f1 f2 f3
    rw [row0] at f0
    by_cases e : a = b
    · simpa [e, hx.mp e] using f0
    have e0 : w 0 = 0 := by
      simpa [not_ne_iff.mp (mt hx.mpr e), sub_ne_zero.mpr e] using f0
    exact single w hw 1 (by intro l; fin_cases l <;> simp [e0, e2, e3])
  have k2 (w : Vec) (hw : X *ᵥ w = 0) (e3 : w 3 = 0) : w 2 = 0 := by
    have f3 : N w c 3 = 0 := by simp [row3, e3]
    have f2 : N w c 2 = 0 := by simp [row2, e3]
    have f1 := k1 _ (stable w hw c) f2 f3
    have f0 := k0 _ (stable w hw c) f1 f2 f3
    rw [row0] at f0
    rw [row1] at f1
    by_cases e : b = c
    · simpa [e, hy.mp e] using f1
    have e1 : w 1 = 0 := by
      simpa [not_ne_iff.mp (mt hy.mpr e), sub_ne_zero.mpr e] using f1
    have ne0 : a ≠ c := fun h => e ((hac h).symm.trans h)
    have e0 : w 0 = 0 := by simpa [e1, sub_ne_zero.mpr ne0] using f0
    exact single w hw 2 (by intro l; fin_cases l <;> simp [e0, e1, e3])
  have k3 (w : Vec) (hw : X *ᵥ w = 0) : w 3 = 0 := by
    have f3 : N w d 3 = 0 := by simp [row3]
    have f2 := k2 _ (stable w hw d) f3
    have f1 := k1 _ (stable w hw d) f2 f3
    have f0 := k0 _ (stable w hw d) f1 f2 f3
    rw [row0] at f0
    rw [row1] at f1
    rw [row2] at f2
    by_cases e : c = d
    · simpa [e, hz.mp e] using f2
    have e2 : w 2 = 0 := by
      simpa [not_ne_iff.mp (mt hz.mpr e), sub_ne_zero.mpr e] using f2
    have ne1 : b ≠ d := fun h => e ((hbd h).symm.trans h)
    have e1 : w 1 = 0 := by simpa [e2, sub_ne_zero.mpr ne1] using f1
    have ne0 : a ≠ d := fun h => e ((had h).symm.trans h)
    have e0 : w 0 = 0 := by simpa [e1, sub_ne_zero.mpr ne0] using f0
    exact single w hw 3 (by intro l; fin_cases l <;> simp [e0, e1, e2])
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have h : X *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have e3 := k3 _ h
  have e2 := k2 _ h e3
  have e1 := k1 _ h e2 e3
  have e0 := k0 _ h e1 e2 e3
  apply sub_eq_zero.mp
  funext i
  fin_cases i <;> first | exact e0 | exact e1 | exact e2 | exact e3


/-- The leading vectors form a basis, and the residue trace is fixed by their orders. -/
theorem leadingBasis (L₀ : Mat) (α β : ℂ) (m : Fin 4 → ℤ) (v : Fin 4 → Vec)
    (hb : β ≠ 0) (hm : Antitone m) (hv : ∀ j, v j ≠ 0)
    (h0 : L₀ *ᵥ v 0 = ((m 0 : ℂ) + α) • v 0)
    (hs : ∀ i : Fin 3, L₀ *ᵥ v i.succ =
      ((m i.succ : ℂ) + α) • v i.succ +
        (if m i.castSucc = m i.succ then β • v i.castSucc else 0)) :
    IsUnit (matOfCols v) ∧ L₀.trace = 4 * α + ∑ j, (m j : ℂ) := by
  let a (j : Fin 4) := (m j : ℂ) + α
  let b (j : Fin 3) := if m j.castSucc = m j.succ then β else 0
  have ha (i j : Fin 4) : a i = a j ↔ m i = m j := by simp [a]
  have he (j : Fin 3) : a j.castSucc = a j.succ ↔ b j ≠ 0 := by
    rw [ha]
    by_cases h : m j.castSucc = m j.succ <;> simp [b, h, hb]
  have ht (i j k : Fin 4) (hij : i ≤ j) (hjk : j ≤ k) (h : a i = a k) : a i = a j := by
    rw [ha] at h ⊢
    exact le_antisymm (h.le.trans (hm hjk)) (hm hij)
  have hs' (i : Fin 3) : L₀ *ᵥ v i.succ =
      a i.succ • v i.succ + b i • v i.castSucc := by
    rw [hs]
    by_cases h : m i.castSucc = m i.succ <;> simp [a, b, h]
  let D := leadD (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2)
  have hD : L₀ * matOfCols v = matOfCols v * D := by
    have h1 : L₀ *ᵥ v 1 = a 1 • v 1 + b 0 • v 0 := hs' 0
    have h2 : L₀ *ᵥ v 2 = a 2 • v 2 + b 1 • v 1 := hs' 1
    have h3 : L₀ *ᵥ v 3 = a 3 • v 3 + b 2 • v 2 := hs' 2
    apply Matrix.ext
    intro i j
    change (L₀ *ᵥ v j) i = (matOfCols v * D) i j
    fin_cases j <;> simp [h0, h1, h2, h3, D, leadD, Matrix.mul_apply, Fin.sum_univ_four,
      a, mul_comm, add_comm]
  have hu := leadUnit L₀ (matOfCols v) (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2)
    hv hD (he 0) (he 1) (he 2) (ht 0 1 2 (by decide) (by decide))
    (ht 0 2 3 (by decide) (by decide)) (ht 1 2 3 (by decide) (by decide))
  refine ⟨hu, ?_⟩
  rw [mat_trace_intertwine hu hD, mat_trace_four, Fin.sum_univ_four]
  simp [D, leadD, a]
  ring

end Hilbert21
