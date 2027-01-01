/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateMovingTraceClosedBand
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffGerm

/-! # Fundamental density representation and subprobability cutoff trace -/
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
theorem IsConjugateFundamentalDensity.integral_eq_density
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity G l h p k)
    (hrep : ∀ t ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
      (fun x => ENNReal.ofReal (k t x)) = ν t) {t : ℝ} (ht : t ∈ Ioo l h)
    (ψ : M → ℝ) : (∫ x, ψ x ∂ν t) =
      ∫ x, ψ x*k t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) := by
  rw [← hrep t ht]
  have hmeas : Measurable (fun x => ENNReal.ofReal (k t x)) :=
    (ENNReal.continuous_ofReal.comp (H.continuous_slice ht)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (H.positive t ht x).le,
      smul_eq_mul, mul_comm]

section Cutoff
variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
/-- The genuine moving potential cutoff has its expected terminal value
against every represented subprobability fundamental density. -/
theorem IsConjugateFundamentalDensity.regularitySpatialCutoff_trace_of_subprobability
    {hn : normalizedGradientRicciSoliton g f} {Q : ℝ} (hQ : 0 < Q)
    {l h : ℝ} {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hrep : ∀ t ∈ Ioo l h,
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t)).withDensity
        (fun x => ENNReal.ofReal (k t x)) = ν t)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1) (hlh : l < h) (hh : h < Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t => ∫ x, regularitySpatialCutoff hn Q χ R t x ∂ν t)
      (𝓝[<] h) (𝓝 (regularitySpatialCutoff hn Q χ R h p)) := by
  obtain ⟨K,hK,hsupport⟩ := regularitySpatialCutoff_uniform_support hn hQ hh hR hzero
  have hc : ContinuousOn (Function.uncurry (regularitySpatialCutoff hn Q χ R))
      (Icc l h ×ˢ (univ : Set M)) :=
    (regularitySpatialCutoff_joint_smooth hn hQ hχ R).continuousOn.mono
      (fun z hz => ⟨hz.1.2.trans_lt hh,hz.2⟩)
  exact H.moving_trace hrep hm le_rfl hlh
    (regularitySpatialCutoff hn Q χ R) hc hK (fun t ht => hsupport t ht.2)

end Cutoff
end RicciFlow.VolumeDichotomy
