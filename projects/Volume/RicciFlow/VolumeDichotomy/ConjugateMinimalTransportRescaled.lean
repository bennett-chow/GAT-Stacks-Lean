/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateMinimalTransportHeat
import RicciFlow.VolumeDichotomy.ConjugateMinimalPastActual
import RicciFlow.VolumeDichotomy.PositivePoleKernelTransport

/-! # A single canonical kernel supplies all minimal rescaled pole rows -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact original transportedPoleMeasure is represented by the genuine
affinely transported density, and forward duality proves its minimality. -/
theorem hasMinimalRescaledPoleKernels_of_canonical_past_densities
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (κ : M → Kernel ℝ M) (hκ : ∀ p, IsMarkovKernel (κ p))
    (k : M → ℝ → M → ℝ)
    (hfund : ∀ p b, b < 0 → IsConjugateFundamentalDensity
      (localSignScaledMetric hn 1 zero_lt_one) b 0 p (k p))
    (hrep : ∀ p t, t < 0 → κ p t = (riemannianVolumeMeasure 𝓘(ℝ, E) M
      (localSignScaledMetric hn 1 zero_lt_one t)).withDensity
        (fun x => ENNReal.ofReal (k p t x)))
    (hsolve : ∀ b < 0, HasBoundedForwardCompactSolutions
      (localSignScaledMetric hn 1 zero_lt_one) b 0) :
    HasMinimalRescaledPoleKernels hn (fun p t => κ p t) := by
  intro Q l h hQ hlh hh p
  let Φ := canonicalPoleDiffeomorph hn (h/Q)
  let a := Q-h
  have ha : 0 < a := sub_pos.mpr hh
  let K := conjugateAffinePullbackDensity (k (Φ p)) a h Φ
  have HF := canonical_past_density_transport_fundamental hn hdim hQ hlh hh p
    (k (Φ p)) (hfund (Φ p))
  have hrepr : ∀ s ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M
      (localSignScaledMetric hn Q hQ s)).withDensity (fun x => ENNReal.ofReal (K s x)) =
        transportedPoleMeasure hn (fun p t => κ p t) Q h p s := by
    intro s hs
    let τ := (s-h)/a
    have hτ : τ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hs.2) ha
    have hm : Measurable (k (Φ p) τ) :=
      ((hfund (Φ p) (τ-1) (by linarith)).continuous_slice
        (show τ ∈ Ioo (τ-1) 0 from ⟨by linarith,hτ⟩)).measurable
    rw [← conjugateAffinePullbackMetric_canonical hn hQ hh hs.2]
    change (riemannianVolumeMeasure 𝓘(ℝ, E) M (Diffeomorph.pullbackMetric
      (scaleMetric a ha (localSignScaledMetric hn 1 zero_lt_one τ)) Φ)).withDensity
        (fun x => ENNReal.ofReal ((a ^ 2)⁻¹*k (Φ p) τ (Φ x))) = (κ (Φ p) τ).map Φ.symm
    rw [hrep (Φ p) τ hτ]
    exact conjugate_density_measure_pullback_scale_four hdim _ Φ ha (k (Φ p) τ) hm
  let : ∀ p, IsMarkovKernel (κ p) := hκ
  have hprob : ∀ p t, IsProbabilityMeasure (κ p t) := fun p t => inferInstance
  have hm : ∀ s ∈ Ioo l h,
      transportedPoleMeasure hn (fun p t => κ p t) Q h p s univ ≤ 1 := by
    intro s hs
    let : IsProbabilityMeasure (transportedPoleMeasure hn (fun p t => κ p t) Q h p s) :=
      transportedPoleMeasure_probability hn (fun p t => κ p t) hprob Q h p s
    exact (measure_univ (μ := transportedPoleMeasure hn (fun p t => κ p t) Q h p s)).le
  exact ⟨K,HF.minimal_of_bounded_forward_compact_solutions hn hdim hQ hh hrepr hm
    (bounded_forward_compact_solutions_canonical_transport hn hsolve hQ hh)⟩

section Original
variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)] {hn : normalizedGradientRicciSoliton g f} {o : M}

/-- The original closed-source witness and the separately proved base forward
solver produce one Markov kernel family satisfying every original rescaled
minimality clause. No minimality or probability of a limit is an input. -/
theorem CandidateCanonicalLimitWitness.exists_markov_minimal_rescaled_pole_kernels
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hsolve : ∀ b < 0, HasBoundedForwardCompactSolutions
      (localSignScaledMetric hn 1 zero_lt_one) b 0) :
    ∃ κ : M → Kernel ℝ M, (∀ p, IsMarkovKernel (κ p)) ∧
      HasMinimalRescaledPoleKernels hn (fun p t => κ p t) ∧
      ∀ p t, 0 ≤ t → κ p t = Measure.dirac p := by
  obtain ⟨κ,hκ,hdata⟩ := W.exists_coherent_canonical_past_kernels hsolve
  choose k hkmin hkrep hkfuture using hdata
  refine ⟨κ,hκ,?_,hkfuture⟩
  exact hasMinimalRescaledPoleKernels_of_canonical_past_densities hn W.source.dimension
    κ hκ k (fun p b hb => (hkmin p b hb).fundamental) hkrep hsolve

end Original
end RicciFlow.VolumeDichotomy
