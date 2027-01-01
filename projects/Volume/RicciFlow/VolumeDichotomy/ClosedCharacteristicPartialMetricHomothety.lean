/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMaximalMetricScaling
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-! # Metric homothety of the given partial characteristic diffeomorphism -/
noncomputable section
open Set Filter Bundle TopologicalSpace DifferentialGeometry RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- Every given partial diffeomorphism represented by the same maximal
characteristics has the exact age homothety on its original open domains. -/
theorem characteristic_partial_diffeomorph_pullback_metric_eq
    (g : ℝ → SmoothRiemannianMetric I M)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {a b s t A : ℝ} (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a < s) (hst : s ≤ t) (htb : t < b) (htA : t < A)
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (clock : ∀ p, (Z p).1 = 1)
    (velocity : ∀ q ∈ Ioo s t, ∀ y, (Z (q, y)).2 = -(X q y))
    (metric : ∀ q ∈ Ioo s t, ∀ (y : M) (u z : TangentSpace I y),
      HasDerivAt (fun r => (g r).inner y u z)
        (lieDerivMetric (g q) (X q) y u z - (g q).inner y u z / (A - q)) q)
    (U V : Opens M) (D : U ≃ₘ⟮I, I⟯ V)
    (survives : ∀ x : U, t - s ∈ maximalIntegralCurveInterval Z (s, x.val))
    (actual : ∀ x : U, (D x).val = (maximalIntegralCurve Z (s, x.val) (t - s)).2) :
    Diffeomorph.pullbackMetricCross ((g t).restrictOpen V) D =
      scaleMetric ((A - t) / (A - s))
        (div_pos (sub_pos.mpr htA) (sub_pos.mpr (hst.trans_lt htA)))
        ((g s).restrictOpen U) := by
  let Φ (r : ℝ) (y : M) := (maximalIntegralCurve Z (s, y) (r - s)).2
  have agree : (Subtype.val : V → M) ∘ D = (Φ t) ∘ (Subtype.val : U → M) :=
    funext actual
  have hd (x : U) : mfderiv I I D x = mfderiv I I (Φ t) x.val := by
    rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp V D x, agree]
    have joint := characteristic_maximal_map_contMDiffAt Z smooth s t x.val (survives x)
    have space : MDifferentiableAt I I (Φ t) x.val :=
      (joint.comp x.val (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    rw [mfderiv_comp x space
      (DifferentialGeometry.hasMFDerivAt_subtype_val U x).mdifferentiableAt,
      DifferentialGeometry.mfderiv_subtype_val]
    rfl
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
    scaleMetric_inner, SmoothRiemannianMetric.restrictOpen_inner, hd, actual x]
  exact characteristic_maximal_pullback_metric_eq g X hg has hst htb htA Z smooth clock
    velocity metric x.val v w (survives x)

end RicciFlow.VolumeDichotomy
