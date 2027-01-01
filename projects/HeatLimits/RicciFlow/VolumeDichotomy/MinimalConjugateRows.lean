/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PositivePoleUniformEstimates
import RicciFlow.VolumeDichotomy.KernelDirichletIdentification
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Identifying a subsequential fundamental solution with a minimal probability kernel -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A positive fundamental solution of the backward conjugate heat equation
on the open slab. The terminal Dirac trace is tested on every continuous
compactly supported function against the moving Riemannian volume. -/
structure IsConjugateFundamentalDensity (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (l h : ℝ) (p : M) (k : ℝ → M → ℝ) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry k) (Ioo l h ×ˢ univ)
  positive : ∀ s ∈ Ioo l h, ∀ y, 0 < k s y
  backward : ∀ s ∈ Ioo l h, ∀ y, HasDerivAt (fun t => k t y)
    (-laplacian (LeviCivita (G s)) (G s) (k s) y + metricScalarAt (G s) y * k s y) s
  trace : ∀ ψ : M → ℝ, Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun s => ∫ y, ψ y * k s y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s))
      (𝓝[<] h) (𝓝 (ψ p))

/-- Minimality is among positive fundamental solutions with the same Dirac
pole and the same time interval. The density represents the specified rows. -/
structure IsMinimalConjugateDensity (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (l h : ℝ) (p : M) (ν : ℝ → Measure M) (k : ℝ → M → ℝ) : Prop where
  fundamental : IsConjugateFundamentalDensity G l h p k
  represents : ∀ s ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M (G s)).withDensity
    (fun y => ENNReal.ofReal (k s y)) = ν s
  minimal : ∀ k' : ℝ → M → ℝ, IsConjugateFundamentalDensity G l h p k' →
    ∀ s ∈ Ioo l h, ∀ y, k s y ≤ k' s y

theorem IsConjugateFundamentalDensity.continuous_slice
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity G l h p k) {s : ℝ} (hs : s ∈ Ioo l h) :
    Continuous (k s) := by
  have he : ContinuousOn (fun y : M => Function.uncurry k (s,y)) univ :=
    H.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hs,mem_univ _⟩)
  exact continuousOn_univ.mp he

/-- A subprobability fundamental solution coincides pointwise with the
chosen minimal kernel once the latter is stochastic. Equality holds on
every interior slice and uses positivity of volume on all open sets. -/
theorem IsMinimalConjugateDensity.eq_of_subprobability
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M} {ν : ℝ → Measure M}
    {k k' : ℝ → M → ℝ} (H : IsMinimalConjugateDensity G l h p ν k)
    (hν : ∀ s, IsProbabilityMeasure (ν s)) (H' : IsConjugateFundamentalDensity G l h p k')
    (hm : ∀ s ∈ Ioo l h, ∫⁻ y, ENNReal.ofReal (k' s y) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s) ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo l h) : k s = k' s := by
  let m := riemannianVolumeMeasure 𝓘(ℝ, E) M (G s)
  let : m.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  let : SigmaFinite m := riemannianVolumeMeasure_sigmaFinite _
  let A := fun y => ENNReal.ofReal (k s y)
  let B := fun y => ENNReal.ofReal (k' s y)
  have hA : Continuous A := ENNReal.continuous_ofReal.comp (H.fundamental.continuous_slice hs)
  have hB : Continuous B := ENNReal.continuous_ofReal.comp (H'.continuous_slice hs)
  let : IsProbabilityMeasure (m.withDensity A) := (H.represents s hs).symm ▸ hν s
  have he : m.withDensity A = m.withDensity B := probability_eq_of_domination_and_mass_le_one _ _
    (withDensity_mono (Eventually.of_forall fun y =>
      ENNReal.ofReal_le_ofReal (H.minimal k' H' s hs y)))
    (by simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using hm s hs)
  have hae := (withDensity_eq_iff_of_sigmaFinite hA.measurable.aemeasurable
    hB.measurable.aemeasurable).1 he
  have hAB := Measure.eq_of_ae_eq hae hA hB
  funext y
  have hy := congrArg ENNReal.toReal (congrFun hAB y)
  simpa only [A,B,ENNReal.toReal_ofReal (H.fundamental.positive s hs y).le,
    ENNReal.toReal_ofReal (H'.positive s hs y).le] using hy

end RicciFlow.VolumeDichotomy
