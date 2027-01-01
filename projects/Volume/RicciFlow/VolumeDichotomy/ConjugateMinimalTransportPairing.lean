/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateMinimalTransportMeasure
import RicciFlow.VolumeDichotomy.ConjugateMinimalTransportDifferential
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierMeasure

/-! # Literal compact pairings under affine pole transport -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem integral_density_pairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ρ ψ : M → ℝ)
    (hρ : Measurable ρ) (hpos : ∀ x, 0 ≤ ρ x) :
    (∫ x, ψ x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g).withDensity
      (fun x => ENNReal.ofReal (ρ x))) =
      ∫ x, ψ x*ρ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (ρ x)) (ENNReal.measurable_ofReal.comp hρ)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (hpos x),smul_eq_mul,mul_comm]

/-- The compact pairing transforms exactly; the a² volume factor cancels
the a⁻² density factor. No row integrability or probability is assumed. -/
theorem IsConjugateFundamentalDensity.affine_pullback_pairing
    (hdim : Module.finrank ℝ E = 4)
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l : ℝ} {p : M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity G l 0 p k) {a : ℝ} (ha : 0 < a) (h : ℝ)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {s : ℝ}
    (hs : (s - h) / a ∈ Ioo l 0) (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, ψ x*conjugateAffinePullbackDensity k a h Φ s x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (conjugateAffinePullbackMetric G a ha h Φ s)) =
      ∫ y, ψ (Φ.symm y)*k ((s - h) / a) y
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G ((s - h) / a)) := by
  let τ := (s - h) / a
  let ρ := k τ
  have hρ : Measurable ρ := (H.continuous_slice hs).measurable
  have hρpos : ∀ x, 0 ≤ ρ x := fun x => (H.positive τ hs x).le
  have htrans : Measurable (conjugateAffinePullbackDensity k a h Φ s) :=
    measurable_const.mul (hρ.comp Φ.continuous.measurable)
  have htranspos : ∀ x, 0 ≤ conjugateAffinePullbackDensity k a h Φ s x :=
    fun x => mul_nonneg (inv_nonneg.mpr (sq_nonneg a)) (hρpos (Φ x))
  rw [← integral_density_pairing _ _ ψ htrans htranspos]
  change (∫ x, ψ x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M
    (Diffeomorph.pullbackMetric (scaleMetric a ha (G τ)) Φ)).withDensity
    (fun x => ENNReal.ofReal ((a^2)⁻¹ * ρ (Φ x)))) = _
  rw [conjugate_density_measure_pullback_scale_four hdim (G τ) Φ ha ρ hρ]
  rw [integral_map Φ.symm.continuous.measurable.aemeasurable hψ.aestronglyMeasurable]
  exact integral_density_pairing (G τ) ρ (ψ ∘ Φ.symm) hρ hρpos

end RicciFlow.VolumeDichotomy
