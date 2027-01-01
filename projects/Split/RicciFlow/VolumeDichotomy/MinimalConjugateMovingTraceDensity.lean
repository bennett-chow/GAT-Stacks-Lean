/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateMovingTraceCutoff

/-! # Moving trace in the literal density-pairing representation -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The represented row pairing is exactly the density pairing on each
interior slice; no integrability premise is needed for this representation identity. -/
theorem IsMinimalConjugateDensity.integral_eq_density
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsMinimalConjugateDensity G l h p ν k) {t : ℝ} (ht : t ∈ Ioo l h)
    (ψ : M → ℝ) : (∫ x, ψ x ∂ν t) =
      ∫ x, ψ x*k t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) := by
  rw [← H.represents t ht]
  have hmeas : Measurable (fun x => ENNReal.ofReal (k t x)) :=
    (ENNReal.continuous_ofReal.comp (H.fundamental.continuous_slice ht)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (H.fundamental.positive t ht x).le,
      smul_eq_mul, mul_comm]

section Cutoff
variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- The terminal moving-cutoff trace in exactly the density pairing used
by the compact conjugate-heat differentiation formula. -/
theorem IsMinimalConjugateDensity.regularitySpatialCutoff_density_trace
    {hn : normalizedGradientRicciSoliton g f} {Q : ℝ} (hQ : 0 < Q)
    {l h : ℝ} {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsMinimalConjugateDensity (localSignScaledMetric hn Q hQ) l h p ν k)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1) (hlh : l < h) (hh : h < Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t => ∫ x, regularitySpatialCutoff hn Q χ R t x*k t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t))
      (𝓝[<] h) (𝓝 (regularitySpatialCutoff hn Q χ R h p)) := by
  apply (H.regularitySpatialCutoff_trace hQ hm hlh hh hχ hzero hR).congr'
  filter_upwards [Ioo_mem_nhdsLT hlh] with t ht
  exact H.integral_eq_density ht _

end Cutoff
end RicciFlow.VolumeDichotomy
