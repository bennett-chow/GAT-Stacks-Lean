/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateMinimalPastSlab
import RicciFlow.VolumeDichotomy.ConjugateMinimalPastKernel

/-! # One coherent canonical past kernel from the actual closed-source witness -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Peng Lu supplies the slabs. Forward duality in both directions supplies
their overlap equality. The result is one actual strict-past fundamental
density and a measurable Markov time kernel, extended by the pole Dirac row.
The independent forward solver remains an explicit input. -/
theorem CandidateCanonicalLimitWitness.exists_coherent_canonical_past_kernel
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hsolve : ∀ l < 0, HasBoundedForwardCompactSolutions
      (localSignScaledMetric hn 1 zero_lt_one) l 0) (p : M) :
    ∃ (k : ℝ → M → ℝ) (κ : Kernel ℝ M), IsMarkovKernel κ ∧
      (∀ l < 0, IsMinimalConjugateDensity (localSignScaledMetric hn 1 zero_lt_one)
        l 0 p (fun t => κ t) k) ∧
      (∀ t < 0, κ t = (riemannianVolumeMeasure 𝓘(ℝ, E) M
        (localSignScaledMetric hn 1 zero_lt_one t)).withDensity
          (fun x => ENNReal.ofReal (k t x))) ∧
      ∀ t, 0 ≤ t → κ t = Measure.dirac p := by
  have hdim := W.source.dimension
  choose k hfund hm using fun n => W.exists_canonical_past_slab_density n p
  have hcoh : ∀ n m : ℕ, ∀ t ∈ Ioo (-((n : ℝ)+1)) 0,
      t ∈ Ioo (-((m : ℝ)+1)) 0 → k n t = k m t := by
    intro n m t htn htm
    have hl : max (-((n : ℝ)+1)) (-((m : ℝ)+1)) < 0 := by
      apply max_lt <;> linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]
    exact fundamental_subprobability_eq_on_overlap hn hdim zero_lt_one zero_lt_one
      (hfund n) (hfund m) (hm n) (hm m) (hsolve _ hl) t
      ⟨max_lt_iff.mpr ⟨htn.1,htm.1⟩,htn.2⟩
  let K := gluedPastDensity k
  have hK : ∀ l < 0, IsConjugateFundamentalDensity
      (localSignScaledMetric hn 1 zero_lt_one) l 0 p K :=
    fun _ hl => gluedPastDensity_fundamental k hfund hcoh hl
  have hmK := gluedPastDensity_subprobability (localSignScaledMetric hn 1 zero_lt_one) k hm
  obtain ⟨κ,hκ,hrep,hfuture⟩ := exists_canonical_past_density_kernel hn hdim p K hK hmK
  refine ⟨K,κ,hκ,?_,hrep,hfuture⟩
  intro l hl
  have hrep' : ∀ t ∈ Ioo l 0, (riemannianVolumeMeasure 𝓘(ℝ, E) M
      (localSignScaledMetric hn 1 zero_lt_one t)).withDensity
        (fun x => ENNReal.ofReal (K t x)) = κ t := fun t ht => (hrep t ht.2).symm
  have hmκ : ∀ t ∈ Ioo l 0, κ t univ ≤ 1 := by
    intro t ht
    let : IsMarkovKernel κ := hκ
    exact (measure_univ (μ := κ t)).le
  exact (hK l hl).minimal_of_bounded_forward_compact_solutions hn hdim zero_lt_one
    zero_lt_one hrep' hmκ (hsolve l hl)

/-- One chosen measurable time kernel for every pole, with the same literal
strict-past densities on all finite slabs. No joint pole measurability is asserted. -/
theorem CandidateCanonicalLimitWitness.exists_coherent_canonical_past_kernels
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hsolve : ∀ l < 0, HasBoundedForwardCompactSolutions
      (localSignScaledMetric hn 1 zero_lt_one) l 0) :
    ∃ κ : M → Kernel ℝ M, (∀ p, IsMarkovKernel (κ p)) ∧
      ∀ p, ∃ k : ℝ → M → ℝ,
        (∀ l < 0, IsMinimalConjugateDensity (localSignScaledMetric hn 1 zero_lt_one)
          l 0 p (fun t => κ p t) k) ∧
        (∀ t < 0, κ p t = (riemannianVolumeMeasure 𝓘(ℝ, E) M
          (localSignScaledMetric hn 1 zero_lt_one t)).withDensity
            (fun x => ENNReal.ofReal (k t x))) ∧
        ∀ t, 0 ≤ t → κ p t = Measure.dirac p := by
  choose k κ hκ hmin hrep hfuture using W.exists_coherent_canonical_past_kernel hsolve
  exact ⟨κ,hκ,fun p => ⟨k p,hmin p,hrep p,hfuture p⟩⟩

end RicciFlow.VolumeDichotomy
