/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Completion
import DifferentialGeometry.Geometry.Metric.CurveEnergy
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import RicciFlow.Geometry.Flow.RicciFlow.NativeScaleChords

/-! # Metric energy of an affine chart chord -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- The distance observable is measured from any point of the
completion for the given metric. Only the map along the chord
has a differentiability hypothesis. -/
def nativeMetricChordContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
    [RegularSpace W] [PreconnectedSpace W] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
    (F : E → W),
    let : PseudoMetricSpace W := h.toPseudoMetricSpace
    ∀ p q : E,
      let x := fun t : ℝ => p + t • (q - p)
      let v := fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F (x t) (q - p)
      let H := fun t => h.inner (F (x t)) (v t) (v t)
      (∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F (x t)) →
      IntegrableOn H (Icc (0 : ℝ) 1) ∧
      ∀ z : Completion W,
        (dist z (F q : Completion W) - dist z (F p : Completion W)) ^ 2 ≤
          ∫ t in Icc (0 : ℝ) 1, H t

/-- The singular pole enters only through the reverse triangle
inequality. Compute the velocity entirely on the regular chord. -/
theorem native_metric_chord : nativeMetricChordContract := by
  intro E _ _ V _ _ W _ _ _ _ _ h F _ p q x v H hF
  let γ := F ∘ x
  have hx : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 x :=
    contMDiff_iff_contDiff.mpr (by unfold x; fun_prop)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) 1 γ (Icc 0 1) :=
    fun t ht => ((hF t ht).comp t (hx t)).contMDiffWithinAt
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ t (1 : ℝ) = v t := by
    intro t ht
    have hd : HasDerivAt x (q - p) t := by
      simpa [x] using (((hasDerivAt_id' t).smul_const (q - p)).const_add p)
    have hD := mfderiv_comp t ((hF t ht).mdifferentiableAt one_ne_zero)
      ((hx t).mdifferentiableAt one_ne_zero)
    unfold γ
    rw [hD, mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F (x t) (fderiv ℝ x t (1 : ℝ)) = _
    rw [fderiv_apply_one_eq_deriv, hd.deriv]
  have hi := integrableOn_inner_mfderiv_self_of_contMDiffOn h hγ
  let G := fun t => h.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ t (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ t (1 : ℝ))
  have he : G =ᵐ[volume.restrict (Icc 0 1)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold G
    rw [hs t ht]
    rfl
  have hGI : Integrable G (volume.restrict (Icc 0 1)) := hi
  refine ⟨hGI.congr he, ?_⟩
  intro z
  have hb := riemannianEDistOf_toReal_sq_le_curveEnergy h zero_le_one hγ hi
  have h0 : γ 0 = F p := by simp [γ, x]
  have h1 : γ 1 = F q := by simp [γ, x, add_comm p]
  rw [h0, h1, sub_zero, one_mul, curveEnergy, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at hb
  have ht := abs_dist_sub_le (F q : Completion W) (F p : Completion W) z
  rw [dist_comm _ z, dist_comm (F p : Completion W) z, Completion.dist_eq, dist_comm (F q),
    dist_edist (F p), h.toPseudoMetricSpace_edist] at ht
  exact (sq_le_sq.mpr (ht.trans (le_abs_self _))).trans
    (hb.trans_eq (integral_congr_ae he))

end DifferentialGeometry.PDE.RicciFlow
end
