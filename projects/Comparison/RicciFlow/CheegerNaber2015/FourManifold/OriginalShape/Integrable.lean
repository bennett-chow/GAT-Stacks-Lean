/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.ControlledDomain
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.ChernContinuous

/-! Absolute and signed Bochner integrals of the true four-dimensional Chern boundary density. -/
noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator Geometry.Riemannian
  Tensor0SBundle Metric.SplitCone Integral.Measure
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] {Q : RoundSphereQuotient V₄ 3}
  {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {U : Set M} {D : ℝ≥0∞}

/-- All controlled domains have an integrable native boundary scalar and genuine real
absolute and signed integrals with the same bound. The induced metric and the original
level function in these integrals parametrize the given closed set. -/
theorem IsChernControlledDomain.exists_integrable_boundary (H : IsChernControlledDomain Q g p U D)
    (hD : D ≠ ⊤) :
    letI : MeasurableSpace Q.Q := borel Q.Q
    letI : BorelSpace Q.Q := ⟨rfl⟩
    ∃ (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (u : M → ℝ)
        (r : positiveRadius) (h : SmoothRiemannianMetric (𝓡 3) Q.Q),
      let j (z : Q.Q) := e (r,z)
      let Ψ := originalChernBoundaryDensity h g u j
      r.val ∈ Icc (23 / 16 : ℝ) (25 / 16) ∧ roundShell Q (1 / 2) 2 ⊆ e.source ∧
      IsBoundaryRadius Q g p e u ∧ U = {z | u z ≤ r.val} ∧
      (∀ z v w, h.inner z v w = g.inner (j z) (mfderiv (𝓡 3) (𝓡 4) j z v)
        (mfderiv (𝓡 3) (𝓡 4) j z w)) ∧ Continuous Ψ ∧ Integrable Ψ (borelMetricVolume h) ∧
      (∫ z, |Ψ z| ∂borelMetricVolume h) ≤ D.toReal ∧
      |∫ z, Ψ z ∂borelMetricVolume h| ≤ D.toReal := by
  let : MeasurableSpace Q.Q := borel Q.Q
  let : BorelSpace Q.Q := ⟨rfl⟩
  obtain ⟨e,u,r,h,hr,he,hu,hj,_,hU,_,_,_,_,_,hm⟩ := H
  let j (z : Q.Q) := e (r,z)
  let Ψ := originalChernBoundaryDensity h g u j
  have hr' : r.val ∈ Ioo (11/8:ℝ) (13/8) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hj' : ContMDiff (𝓡 3) (𝓡 4) ∞ j := (angular_slice_immersion r (fun z => he.source
    ⟨by linarith [hr.1],by linarith [hr.2]⟩)).1
  have hc : Continuous Ψ := continuous_originalChernBoundaryDensity h g hu.smooth hj'
    (fun z => (hu.angular_derivative he.source hr' z).2.1)
  have hi : Integrable Ψ (borelMetricVolume h) :=
    ⟨hc.aestronglyMeasurable,hm.trans_lt (lt_top_iff_ne_top.mpr hD)⟩
  have habs : (∫ z, |Ψ z| ∂borelMetricVolume h) ≤ D.toReal := by
    simp only [← Real.norm_eq_abs,integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
    exact ENNReal.toReal_mono hD hm
  have hs : |∫ z, Ψ z ∂borelMetricVolume h| ≤ D.toReal := by
    apply le_trans _ habs
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := borelMetricVolume h) Ψ)
  exact ⟨e,u,r,h,hr,he.source,hu,hU,hj,hc,hi,habs,hs⟩

end DifferentialGeometry.FourManifold
