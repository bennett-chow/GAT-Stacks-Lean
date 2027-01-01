/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingUnconditional
import RicciFlow.Geometry.RicciFlow
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Metric.Sphere.Round.TotalArea
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-!
# Example 3.44 on the shrinking round 2-sphere

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.44,
for the first concrete compact gradient shrinking soliton: the round 2-sphere.

## The soliton

`S²` is the unit sphere of `ℝ³` (`S2`), with the model `𝓡 2`. DifferentialGeometry's shrinker
normalization of the round metric is `g₀ = 2 g_round` (`roundSphereShrinkerMetric`, radius
`√(2(n - 1)) = √2`), with `Ric g₀ = g₀ / 2` and constant potential `n / 2 = 1`
(`gradientRicciSoliton_roundSphere`). Shifting the potential by a constant keeps the soliton
equation (`gradientRicciSoliton_add_const`); the shift `log 2 - 1` gives the potential
`f = log 2` (`potential_apply`), the one normalized by `∫ (4π)^{-n/2} e^{-f} dg₀ = 1`:
- the area of the round unit sphere is `4π` (`riemannianVolumeMeasure_roundMetric_sphere_univ_eq`),
  so the area of `g₀ = 2 g_round` is `2 · 4π = 8π` (`volume_scale_apply`; `volume_univ`);
- hence `∫ (4π)^{-1} e^{-log 2} dg₀ = 8π / (2 · 4π) = 1` (`normalization`).

The Ricci flow is `g_t = |t| g₀`, `t < 0` (`shrinkerFlow`, `flow_inner`: the potential is
constant, so the diffeomorphisms of the canonical form are the identity). It is a smooth Ricci
flow on `(-∞, 0)` (`isRicciFlowOn_flow`).

## Example 3.44

`exists_isMetricSoliton_shrinkerPotential` applies the unconditional
`Bamler.SmoothFlow.shrinkerFlow_exists_isMetricSoliton_shrinkerPotential`: one kernel is a heat
kernel on every slab of `(-∞, 0)`, and on its metric flow `(4π|t|)^{-1} e^{-f_t} dg_t` is a
soliton potential, invariant under the self-similarities, and the only invariant conjugate heat
flow. No hypothesis remains: the statement mentions only the concrete data of this file.
-/

open Set Filter MeasureTheory
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The unit sphere `S²` of `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- `ℝ³` has dimension `2 + 1`, which gives `S²` its charts modelled on `ℝ²`. -/
scoped instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- The model `ℝ²` has positive dimension. -/
scoped instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨by simp⟩

/-- `S²` is connected. -/
scoped instance : ConnectedSpace S2 :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)

/-- The shrinker normalization of the round metric, `g₀ = 2 g_round`, with `Ric g₀ = g₀ / 2`. -/
def metric : SmoothRiemannianMetric (𝓡 2) S2 :=
  roundSphereShrinkerMetric (A := EuclideanSpace ℝ (Fin 3)) (n := 2) le_rfl

/-- The normalized potential: DifferentialGeometry's constant potential `n / 2 = 1`, shifted by
`log 2 - 1`. -/
def potential : C^∞⟮𝓡 2, S2; ℝ⟯ :=
  roundSphereShrinkerPotential (A := EuclideanSpace ℝ (Fin 3)) (n := 2) +
    ContMDiffMap.const (Real.log 2 - 1)

/-- The normalized potential is the constant `log 2`. -/
@[simp] theorem potential_apply (x : S2) : potential x = Real.log 2 := by
  change roundSphereShrinkerPotential (A := EuclideanSpace ℝ (Fin 3)) (n := 2) x +
    (Real.log 2 - 1) = Real.log 2
  rw [roundSphereShrinkerPotential_apply]
  norm_num

/-- **The round 2-sphere is a gradient shrinking soliton**: `Ric g₀ + ∇²f = g₀ / 2`. -/
theorem gradientRicciSoliton_metric_potential :
    gradientRicciSoliton (I := 𝓡 2) metric potential 1 :=
  gradientRicciSoliton_add_const (gradientRicciSoliton_roundSphere le_rfl) _

/-- **The area of `g₀ = 2 g_round` is `8π`.** -/
theorem volume_univ :
    riemannianVolumeMeasure (𝓡 2) S2 metric univ = ENNReal.ofReal (8 * Real.pi) := by
  rw [metric, roundSphereShrinkerMetric, volume_scale_apply,
    riemannianVolumeMeasure_roundMetric_sphere_univ_eq, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (sq_nonneg _),
    roundSphereShrinkerRadius_sq le_rfl, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num
  ring_nf

/-- **The normalization of Example 3.44**: `∫ (4π)^{-n/2} e^{-f} dg₀ = 1` with `n = 2`. -/
theorem normalization :
    ∫ x, (4 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) *
      Real.exp (-potential x) ∂riemannianVolumeMeasure (𝓡 2) S2 metric = 1 := by
  simp only [potential_apply, integral_const, smul_eq_mul, Measure.real, volume_univ,
    finrank_euclideanSpace_fin]
  rw [ENNReal.toReal_ofReal (by positivity), Real.exp_neg, Real.exp_log two_pos,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  field_simp
  ring

/-- The Ricci flow `g_t = |t| g₀`, `t < 0`, of the soliton. -/
abbrev flow : ℝ → SmoothRiemannianMetric (𝓡 2) S2 :=
  shrinkerFlow metric potential gradientRicciSoliton_metric_potential

/-- The potential is constant, so the flow of `∇f` is the identity. -/
theorem potentialFlow_apply (a : ℝ) (x : S2) :
    potentialFlow metric potential gradientRicciSoliton_metric_potential a x = x := by
  simp only [potentialFlow, canonicalFlowDiffeomorph_apply, canonicalFlowMap]
  refine DifferentialGeometry.Analysis.ODE.curveAt_eq_self_of_eq_zero _
    ((DifferentialGeometry.Geometry.Connection.gradFun_contMDiff_total_section metric
      potential.contMDiff).of_le (by norm_num)) _ ?_ a
  change DifferentialGeometry.Geometry.Operator.gradFun (I := 𝓡 2) metric
    (fun _ => ((2 : ℕ) : ℝ) / 2 + (Real.log 2 - 1)) x = 0
  exact DifferentialGeometry.Geometry.Connection.gradFun_const (I := 𝓡 2) metric _ x

/-- **Closed form**: `g_t = |t| g₀` for `t < 0`. -/
theorem flow_inner {t : ℝ} (ht : t < 0) (x : S2) (v w : TangentSpace (𝓡 2) x) :
    (flow t).inner x v w = -t * metric.inner x v w := by
  have hid : ⇑(potentialFlow metric potential gradientRicciSoliton_metric_potential
      (-Real.log (-t))) = id := funext (potentialFlow_apply _)
  rw [flow, shrinkerFlow_inner _ _ _ ht, hid, mfderiv_id]
  rfl

/-- **The shrinking round sphere is a smooth Ricci flow on `(-∞, 0)`.** -/
theorem isRicciFlowOn_flow : IsRicciFlowOn flow (Iio 0) where
  locallySmooth _ _ _ hd _ := metricFamilyLocallySmoothOn_shrinkerFlow _ _ _ hd
  equation t ht x v w :=
    (HasDerivAt.comp_add_const t 1 (canonicalMetricFamily_ricciFlow (I := 𝓡 2) metric potential 1
      (RiemannianMetricComplete.of_compact metric) gradientRicciSoliton_metric_potential
      (mem_canonicalTimeDomain_one ht) x v w)).hasDerivWithinAt

/-- **Example 3.44 on the shrinking round 2-sphere, unconditional.** One kernel `K` is a heat
kernel of the shrinking round sphere `g_t = |t| g₀` on every slab of `(-∞, 0)`; on its metric
flow, `dμ_t = (4π|t|)^{-1} e^{-f_t} dg_t` is a soliton potential, invariant under the
self-similarities, and the only invariant conjugate heat flow. -/
theorem exists_isMetricSoliton_shrinkerPotential :
    ∃ (K : KernelFunction S2) (hK : ∀ s ∈ Iio (0 : ℝ), ∀ t ∈ Iio (0 : ℝ), s < t →
        IsEvolvingHeatKernel flow s t K),
      MetricFlow.IsMetricSoliton (shrinkerMetricFlow hK) (shrinkerPotential hK normalization) ∧
        (shrinkerSelfSimilarMaps hK).IsInvariant (shrinkerPotential hK normalization) ∧
        ∀ ν : (shrinkerMetricFlow hK).ConjugateHeatFlow,
          (shrinkerSelfSimilarMaps hK).IsInvariant ν → ν = shrinkerPotential hK normalization :=
  shrinkerFlow_exists_isMetricSoliton_shrinkerPotential normalization

end Bamler.SmoothFlow.ShrinkingRoundSphere
