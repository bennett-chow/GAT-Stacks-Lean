/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted transport of the prescribed and evolving measures.
-/
import AtlasMetric
import ScalarMeasure
import IntrinsicVolume

/-! # The two scalar measures under a change of regular atlas

Use the same diffeomorphism for the pullback metric, the reference ratio
and the speed. Both volumes include the factorial of the complex dimension.
-/

noncomputable section

open MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace MMPCheck

universe u

attribute [local instance] ComplexManifold.realIsManifold

private theorem atlas_map_weight {M N : Type*} [MeasurableSpace M] [MeasurableSpace N]
    (μ : Measure M) {p : M → N} (hp : Measurable p) (f : N → ℝ) (hf : Measurable f) :
    (μ.withDensity (fun x => ENNReal.ofReal (f (p x)))).map p =
      (μ.map p).withDensity (fun y => ENNReal.ofReal (f y)) := by
  ext s hs
  rw [Measure.map_apply hp hs, withDensity_apply _ (hp hs), withDensity_apply _ hs,
    setLIntegral_map hs hf.ennreal_ofReal hp]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ U]
    [T2Space V] [T2Space U] [SigmaCompactSpace V] [SigmaCompactSpace U]

local notation "II" => 𝓘(ℝ, F)
private local instance : MeasurableSpace V := borel V
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : BorelSpace U := ⟨rfl⟩

/-- The reference ratio on V becomes the same function on U via the
inverse identification. The diffeomorphism carries the adapted volume. -/
theorem atlas_adapted_map (b : V ≃ₘ⟮II, II⟯ U) (h : SmoothRiemannianMetric II U)
    (R : V → ℝ) (hc : Continuous R) :
    (adaptedVolume (Diffeomorph.pullbackMetricCross h b) R).map b =
      adaptedVolume h (R ∘ b.symm) := by
  let c := ((Module.finrank ℂ F).factorial : ℝ)
  let ρ := riemannianVolumeMeasure II V (Diffeomorph.pullbackMetricCross h b)
  have he : ρ.map b = riemannianVolumeMeasure II U h := (atlas_volume b h).map_eq
  have hf : Continuous (fun u => c * R (b.symm u)) :=
    continuous_const.mul (hc.comp b.symm.continuous)
  have hw := atlas_map_weight ρ b.continuous.measurable _ hf.measurable
  simp only [b.symm_apply_apply, he] at hw
  exact hw

/-- The Monge–Ampère volume of the pullback metric pushes forward to that
of the original metric, including the same factorial on both sides. -/
theorem atlas_kahler_map (b : V ≃ₘ⟮II, II⟯ U) (g : SmoothRiemannianMetric II U) :
    (kahlerVolume (Diffeomorph.pullbackMetricCross g b)).map b = kahlerVolume g := by
  let ρ := riemannianVolumeMeasure II V (Diffeomorph.pullbackMetricCross g b)
  have he : ρ.map b = riemannianVolumeMeasure II U g := (atlas_volume b g).map_eq
  have hw := atlas_map_weight ρ b.continuous.measurable
    (fun _ => ((Module.finrank ℂ F).factorial : ℝ)) measurable_const
  rw [he] at hw
  exact hw

/-- Pull back the scalar measure equation at a proper time. In the
application f is the exponential of half the time derivative. -/
theorem atlas_speed_measure (b : V ≃ₘ⟮II, II⟯ U) (g : SmoothRiemannianMetric II U)
    (μ : Measure V) (f : U → ℝ) (hf : Measurable f)
    (he : kahlerVolume g = (μ.map b).withDensity (fun u => ENNReal.ofReal (f u))) :
    kahlerVolume (Diffeomorph.pullbackMetricCross g b) =
      μ.withDensity (fun v => ENNReal.ofReal (f (b v))) := by
  have hb : MeasurableEmbedding (b : V → U) := b.toHomeomorph.measurableEmbedding
  apply hb.map_injective
  rw [atlas_kahler_map, atlas_map_weight μ hb.measurable f hf, he]

end MMPCheck
end
