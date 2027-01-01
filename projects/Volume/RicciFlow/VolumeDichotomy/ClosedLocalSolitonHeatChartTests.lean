/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonTimeDependentScalars
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import DifferentialGeometry.Geometry.Curvature.ScalarPullback
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity

/-! # Classical heat tests through the same local moving soliton chart

The forward equation uses physical time. The density equation uses backward
age and a scalar relative to the physical metric, with no Jacobian factor.
Each conclusion is the existing classical PDE interface on a closed slab.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.LocalSoliton
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
namespace LocalGradientPatch
variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {p : M}
  (P : LocalGradientPatch g f p)

/-- Scalar curvature of exactly the metric used by the moving chart. -/
theorem metric_scalar [NeZero (Module.finrank ℝ E)]
    {t : ℝ} (ht : t < 0) (x : P.U) :
    metricScalarAt (P.metric t) x = (-t)⁻¹ * metricScalarAt g (P.flow t x) := by
  change metricScalarAt
    ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U) x = _
  rw [DifferentialGeometry.CheegerGromovCompactness.metricScalarAt_restrictOpen,
    P.ambientMetric_eq_pullback_scaled ht]
  rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  rw [metricScalarAt_pullback_scaleMetricCross, div_eq_mul_inv, mul_comm]

/-- The Ricci-flow volume trace has the sign needed by conjugate heat. -/
theorem metric_traceTimeDerivative (hsol : gradientRicciSoliton (I := I) g f 1)
    {t : ℝ} (ht : t ∈ Metric.ball (-1 : ℝ) P.δ) (x : P.U) :
    traceTimeDerivMetric I P.metric t x = -2 * metricScalarAt (P.metric t) x := by
  exact PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
    P.metric (fun y v w => P.ricciFlow hsol ht y v w) x

/-- Joint scalar regularity after changing the clock and moving spatially. -/
theorem timeDependent_joint
    (u : ℝ → M → ℝ) {a : ℝ → ℝ} {t : ℝ} (ht : t < 0) (x : P.U)
    (ha : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ a t)
    (hu : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => u q.1 q.2) (a t, P.flow t x)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × P.U => u (a q.1) (P.flow q.1 q.2)) (t, x) := by
  have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × P.U => (q.1, (q.2 : M))) (t, x) :=
    contMDiffAt_fst.prodMk (contMDiff_subtype_val.contMDiffAt.comp _ contMDiffAt_snd)
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × P.U => (a q.1, P.flow q.1 q.2)) (t, x) :=
    (ha.comp (t, x) contMDiffAt_fst).prodMk
      ((P.flow_joint ht (x : M)).comp (t, x) hm)
  exact hu.comp (t, x) hc

/-- Fixed-unit-model forward weighted heat, with the explicit inverse-age
coefficient, becomes physical heat on every closed slab in the collar. -/
theorem forward_heat_on_slab
    (u : ℝ → M → ℝ) (A : Set ℝ) (hA : IsOpen A)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => u q.1 q.2) (A ×ˢ univ))
    (heq : ∀ t ∈ A, ∀ y : M, HasDerivAt (fun s => u s y)
      ((-t)⁻¹ * (laplacian (LeviCivita g) g (u t) y -
        g.inner y (gradFun g (u t) y) (gradFun g f y))) t)
    (c d : ℝ) (hcd : c ≤ d)
    (hslab : Icc c d ⊆ A) (hcollar : Icc c d ⊆ Metric.ball (-1 : ℝ) P.δ) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily P.metric)
      (fun t x => u t (P.flow t x)) := by
  have hreg (t : ℝ) (ht : t ∈ Icc c d) (y : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun z : ℝ × M => u z.1 z.2) (t, y) :=
    hu.contMDiffAt ((hA.prod isOpen_univ).mem_nhds ⟨hslab ht, mem_univ y⟩)
  have hj (t : ℝ) (ht : t ∈ Icc c d) (x : P.U) :=
    P.timeDependent_joint u (P.time_negative t (hcollar ht)) x
      contMDiffAt_id (hreg t ht (P.flow t x))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    exact (hj q.1 (Ioo_subset_Icc_self hq.1) q.2).contMDiffWithinAt
  · intro q hq
    exact (hj q.1 hq.1 q.2).continuousAt.continuousWithinAt
  · intro t ht x
    exact (hj t ht x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  · intro t ht x
    have ht' : t ∈ Icc c d := Ioo_subset_Icc_self ht
    have hd := P.timeDependent_hasDerivAt u (hasDerivAt_id t) (hcollar ht') x
      (hreg t ht' (P.flow t x)) (heq t (hslab ht') (P.flow t x))
    have hslice : ContMDiff I 𝓘(ℝ) ∞ (u t) := fun y =>
      (hreg t ht' y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
    have hl := P.pullScalar_laplacian ⟨u t, hslice⟩ (P.time_negative t (hcollar ht')) x
    change HasDerivAt _ (laplacian (LeviCivita (P.metric t)) (P.metric t)
      (fun z => u t (P.flow t z)) x + 0 * u t (P.flow t x)) t
    apply hd.congr_deriv
    change _ = laplacian (LeviCivita (P.metric t)) (P.metric t)
      (P.pullScalar ⟨u t, hslice⟩ t) x + _
    rw [hl]
    let L := laplacian (LeviCivita g) g (u t) (P.flow t x)
    let S := g.inner (P.flow t x) (gradFun g (u t) (P.flow t x))
      (gradFun g f (P.flow t x))
    change ((-t)⁻¹ * (L - S)) * 1 + (-t)⁻¹ * S =
      (-t)⁻¹ * L + 0 * u t (P.flow t x)
    ring

/-- A scalar density in backward age obeys a positive gradient drift and a
negative scalar-curvature term. It becomes the actual conjugate-heat interface
for the same metric, with positive scalar curvature in physical time. -/
theorem backward_density_on_slab [NeZero (Module.finrank ℝ E)]
    (hsol : gradientRicciSoliton (I := I) g f 1)
    (q : ℝ → M → ℝ) (B : Set ℝ) (hB : IsOpen B)
    (hq : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => q z.1 z.2) (B ×ˢ univ))
    (heq : ∀ τ ∈ B, ∀ y : M, HasDerivAt (fun σ => q σ y)
      (τ⁻¹ * (laplacian (LeviCivita g) g (q τ) y +
        g.inner y (gradFun g (q τ) y) (gradFun g f y) - metricScalarAt g y * q τ y)) τ)
    (c d : ℝ) (hage : ∀ t ∈ Icc c d, -t ∈ B)
    (hcollar : Icc c d ⊆ Metric.ball (-1 : ℝ) P.δ) :
    IsConjugateHeatOn P.metric c d (fun t x => q (-t) (P.flow t x)) := by
  have hreg (t : ℝ) (ht : t ∈ Icc c d) (y : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun z : ℝ × M => q z.1 z.2) (-t, y) :=
    hq.contMDiffAt ((hB.prod isOpen_univ).mem_nhds ⟨hage t ht, mem_univ y⟩)
  have hj (t : ℝ) (ht : t ∈ Icc c d) (x : P.U) :=
    P.timeDependent_joint q (P.time_negative t (hcollar ht)) x
      contMDiffAt_id.neg (hreg t ht (P.flow t x))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hj z.1 (Ioo_subset_Icc_self hz.1) z.2).contMDiffWithinAt
  · intro z hz
    exact (hj z.1 hz.1 z.2).continuousAt.continuousWithinAt
  · intro t ht x
    exact (hj t ht x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  · intro t ht x
    have ht' : t ∈ Icc c d := Ioo_subset_Icc_self ht
    have hd := P.timeDependent_hasDerivAt q (hasDerivAt_id t).neg (hcollar ht') x
      (hreg t ht' (P.flow t x)) (heq (-t) (hage t ht') (P.flow t x))
    have hslice : ContMDiff I 𝓘(ℝ) ∞ (q (-t)) := fun y =>
      (hreg t ht' y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
    have hl := P.pullScalar_laplacian ⟨q (-t), hslice⟩ (P.time_negative t (hcollar ht')) x
    rw [P.metric_traceTimeDerivative hsol (hcollar ht') x,
      P.metric_scalar (P.time_negative t (hcollar ht')) x]
    change HasDerivAt _ (-laplacian (LeviCivita (P.metric t)) (P.metric t)
      (P.pullScalar ⟨q (-t), hslice⟩ t) x - _) t
    rw [hl]
    apply hd.congr_deriv
    let L := laplacian (LeviCivita g) g (q (-t)) (P.flow t x)
    let S := g.inner (P.flow t x) (gradFun g (q (-t)) (P.flow t x))
      (gradFun g f (P.flow t x))
    let R := metricScalarAt g (P.flow t x)
    let Q := q (-t) (P.flow t x)
    change ((-t)⁻¹ * (L + S - R * Q)) * (-1) + (-t)⁻¹ * S =
      -((-t)⁻¹ * L) - (1 / 2) * (-2 * ((-t)⁻¹ * R)) * Q
    ring

end LocalGradientPatch
end RicciFlow.VolumeDichotomy.LocalSoliton
