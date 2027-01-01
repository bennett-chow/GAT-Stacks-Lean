/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSpectrum
import OriginalDiscWeightSources

/-! # Central real metric from the inverse trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- In the g-normalized real frame the determinant of h is the
reciprocal volume ratio in squared real volume convention.
N and M can still depend on this point, chart and clock. -/
def nativeDiscCenterContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (e : Module.Basis (Fin m) ℝ E) (g h : E →L[ℝ] E →L[ℝ] ℝ),
    Matrix.of (fun i j => g (e i) (e j)) = 1 →
    (∀ x y, h x y = h y x) → (∀ x, x ≠ 0 → 0 < h x x) →
    ∀ (t C N M : ℝ), 0 < t → 0 ≤ N →
    1 ≤ N * (Matrix.of (fun i j => h (e i) (e j))).det →
    t * (∑ i, h (e i) (e i)) ≤ C → (∀ w, h w w ≤ M * ‖w‖ ^ 2) →
    ∀ w, t ^ (m - 1) * g w w ≤ N * C ^ (m - 1) * M * ‖w‖ ^ 2

open Matrix

private theorem scaled_center (k : ℕ) (t C N M d T g h r : ℝ)
    (ht : 0 < t) (hn : 0 ≤ N) (hd : 1 ≤ N * d) (hc : t * T ≤ C)
    (hT : 0 ≤ T) (hg : 0 ≤ g) (hh : 0 ≤ h) (hm : h ≤ M * r)
    (hs : d * g ≤ T ^ k * h) : t ^ k * g ≤ N * C ^ k * M * r := by
  have hp : 0 ≤ C := (mul_nonneg ht.le hT).trans hc
  calc
    _ ≤ t ^ k * (N * d * g) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hg hd) (by positivity)
    _ = t ^ k * N * (d * g) := by ring
    _ ≤ t ^ k * N * (T ^ k * h) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = N * ((t * T) ^ k * h) := by rw [mul_pow]; ring
    _ ≤ N * (C ^ k * (M * r)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hc k) hm hh (by positivity)) hn
    _ = _ := by ring

/-- Resolve the vector in the given frame. Both Gram matrices
then act on the very same real coordinate vector. -/
theorem native_disc_center : nativeDiscCenterContract := by
  intro E _ _ m e g h he hs hp t C N M ht hn hd hc hm w
  let B := h.toBilinForm.toMatrix e
  have hB : B = Matrix.of (fun i j => h (e i) (e j)) := by
    ext i j
    exact LinearMap.BilinForm.toMatrix_apply _ _ _ _
  have pos : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      rw [conjTranspose_apply, star_trivial, hB, Matrix.of_apply, Matrix.of_apply]
      exact hs _ _
    · intro a ha
      unfold B
      rw [star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
      exact hp _ ((LinearEquiv.map_ne_zero_iff _).mpr ha)
  let c := fun i => g (e i) w
  have hw : e.equivFun.symm c = w := by
    rw [e.equivFun_symm_apply]
    exact native_frame_resolve g e he w
  have hg : c ⬝ᵥ c = g w w := by
    have ha := congrArg (g.flip w) (native_frame_resolve g e he w)
    simpa only [c, dotProduct, map_sum, map_smul, smul_eq_mul,
      ContinuousLinearMap.flip_apply] using ha
  have hh : c ⬝ᵥ B *ᵥ c = h w w := by
    unfold B
    rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec, hw]
    rfl
  have hT : B.trace = ∑ i, h (e i) (e i) := by simp [hB, Matrix.trace]
  have hl := native_disc_spectrum B pos.posSemidef c
  rw [hg, hh] at hl
  rw [← hB] at hd
  rw [← hT] at hc
  refine scaled_center (m - 1) t C N M B.det B.trace (g w w) (h w w) (‖w‖ ^ 2)
    ht hn hd hc ?_ ?_ ?_ (hm w) hl
  · rw [hT]
    exact Finset.sum_nonneg fun i _ => (hp _ (e.ne_zero i)).le
  · rw [← hg]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · by_cases h' : w = 0
    · simp [h']
    · exact (hp w h').le

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_center))

end DifferentialGeometry.PDE.RicciFlow
end
