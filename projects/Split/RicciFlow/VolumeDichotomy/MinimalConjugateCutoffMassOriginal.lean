/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassLower
import RicciFlow.VolumeDichotomy.MinimalConjugateSubprobability
import RicciFlow.VolumeDichotomy.MinimalConjugatePastExtension

/-! # Probability of actual chosen strict-past original model rows -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace CandidateCanonicalLimitWitness

/-- The actual compactness-derived subprobability competitor and the actual
potential-cutoff lower bound give probability of every chosen transported row. -/
theorem transportedPoleMeasure_mass_eq_one
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (μ : M → ℝ → Measure M) (hmin : HasMinimalRescaledPoleKernels hn μ)
    (n : ℕ) {q h : ℝ} (hq : 0 < q) (hh : h ≤ q / 2) (hh0 : 0 < h) (p : M)
    {s : ℝ} (hs : s ∈ Ioo (-((n : ℝ) + 1)) h) :
    transportedPoleMeasure hn μ q h p s univ = 1 := by
  let l := -((n : ℝ) + 1)
  have hl : l < h := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hhq : h < q := hh.trans_lt (half_lt_self hq)
  obtain ⟨k,H⟩ := hmin q l h hq hl hhq p
  exact H.measure_univ_eq_one_of_potential_cutoff W.source.dimension hq
    (W.transportedPoleMeasure_mass_le_one μ hmin n hq hh hh0 p) hhq hs

/-- Strict-past original rows have mass exactly one. There is no Markov or
probability assumption on the supplied original measures. -/
theorem minimal_past_measure_mass_eq_one
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (μ : M → ℝ → Measure M) (hmin : HasMinimalRescaledPoleKernels hn μ)
    (x : M) {t : ℝ} (ht : t < 0) : μ x t univ = 1 := by
  let φ := canonicalPoleDiffeomorph hn (1/2)
  let p := φ.symm x
  let s := t+1
  obtain ⟨n,hdepth⟩ := exists_nat_gt (-s)
  have hs : s ∈ Ioo (-((n : ℝ) + 1)) 1 := by
    constructor
    · linarith only [hdepth]
    · dsimp [s]; linarith only [ht]
  have hm := W.transportedPoleMeasure_mass_eq_one μ hmin n
    (q := 2) (h := 1) (by norm_num) (by norm_num) (by norm_num) p hs
  change ((μ (φ p) ((s-1)/(2-1))).map φ.symm) univ = 1 at hm
  rw [Measure.map_apply φ.symm.continuous.measurable MeasurableSet.univ] at hm
  have htime : (s-1)/(2-1) = t := by dsimp [s]; norm_num
  rw [htime] at hm
  simpa [p] using hm

/-- The original past row is a probability measure, as a proved consequence
of minimality, the compactness competitor, and the native potential cutoff. -/
theorem minimal_past_measure_isProbabilityMeasure
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (μ : M → ℝ → Measure M) (hmin : HasMinimalRescaledPoleKernels hn μ)
    (x : M) {t : ℝ} (ht : t < 0) : IsProbabilityMeasure (μ x t) :=
  ⟨W.minimal_past_measure_mass_eq_one μ hmin x ht⟩

/-- Normalizing only the unconstrained nonnegative-time rows now produces a
Markov kernel as a theorem; every prescribed negative-time row is preserved. -/
theorem minimal_pastDiracKernel_isMarkov
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (κ : M → ProbabilityTheory.Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t)) (x : M) :
    ProbabilityTheory.IsMarkovKernel (pastDiracKernel (κ x) x) :=
  pastDiracKernel_isMarkov (κ x) x
    (fun _ ht => W.minimal_past_measure_isProbabilityMeasure (fun x t => κ x t) hmin x ht)

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
