/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ResolutionMomentInputs

/-! # The continuous density on a second model of the regular open -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

open private comap_density from VolumePullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {D Ω : Type} [TopologicalSpace D] [ChartedSpace E D] [IsManifold 𝓘(ℂ, E) ∞ D]
    [T2Space D] [SigmaCompactSpace D] [TopologicalSpace Ω] [ChartedSpace E Ω]
    [IsManifold 𝓘(ℂ, E) ∞ Ω] [T2Space Ω] [SigmaCompactSpace Ω]

private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩
private local instance : MeasurableSpace Ω := borel Ω
private local instance : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Identify the transferred measure using the physical Jacobian at
the very same points. The incoming measure uses ωⁿ. -/
theorem open_density_transfer (b : Ω ≃ₘ⟮II, II⟯ D)
    (h : SmoothRiemannianMetric II D) (m : D → ℝ)
    (hm : Continuous m) (hp : ∀ x, 0 < m x) (H : SmoothRiemannianMetric II Ω) :
    ∃ W : Ω → ℝ, Continuous W ∧ (∀ x, 0 < W x) ∧
      (riemannianVolumeMeasure II Ω H).withDensity (fun x => ENNReal.ofReal (W x)) =
        (adaptedVolume h m).map b.symm := by
  let k := Diffeomorph.pullbackMetricCross h b
  let R := riemannianVolumeDensity H k
  let a := fun x : D => ((Module.finrank ℂ E).factorial : ℝ) * m x
  have hr : Continuous R := (riemannianVolumeDensity_contMDiff H k).continuous
  have ha : Continuous a := continuous_const.mul hm
  have hR (x) : 0 < R x := riemannianVolumeDensity_pos H k x
  refine ⟨fun x => R x * a (b x), hr.mul (ha.comp b.continuous), fun x =>
    mul_pos (hR x) (mul_pos (by positivity) (hp _)), ?_⟩
  let e := b.toHomeomorph.toMeasurableEquiv
  have he (μ : Measure D) : μ.map b.symm = μ.comap b := e.map_symm
  have ev : (riemannianVolumeMeasure II D h).comap b =
      (riemannianVolumeMeasure II Ω H).withDensity (fun x => ENNReal.ofReal (R x)) := by
    rw [← he, ← riemannianVolumeMeasure_pullback_cross]
    exact riemannianVolumeMeasure_eq_withDensity H k
  have mb : MeasurableEmbedding (b : Ω → D) := e.measurableEmbedding
  rw [he, adaptedVolume, comap_density mb, ev,
    ← withDensity_mul _ hr.measurable.ennreal_ofReal
      (ha.measurable.ennreal_ofReal.comp b.continuous.measurable)]
  congr 1
  funext x
  exact ENNReal.ofReal_mul (hR x).le

end MMPCheck.Projective
