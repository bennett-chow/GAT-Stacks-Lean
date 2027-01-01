/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateSubprobability

/-! # Actual canonical finite-past fundamental densities -/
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

/-- The prescribed original comparisons and proved Peng Lu theorem produce
an actual subprobability fundamental density on every finite past slab at
canonical normalization q=1,h=0. No minimality or stochasticity is supplied. -/
theorem CandidateCanonicalLimitWitness.exists_canonical_past_slab_density
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (n : ℕ) (p : M) :
    ∃ k : ℝ → M → ℝ,
      IsConjugateFundamentalDensity (localSignScaledMetric hn 1 zero_lt_one)
        (-((n : ℝ)+1)) 0 p k ∧
      ∀ s ∈ Ioo (-((n : ℝ)+1)) 0, ∫⁻ y, ENNReal.ofReal (k s y)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn 1 zero_lt_one s) ≤ 1 := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  let l := -((n : ℝ)+1)
  let d := 2*scalarSourceDepth n 1+1
  let V := scalarDiagonalTail W.source n 1
  let Φ := W.scalarComparisonMap d V
  have hh : (0 : ℝ) ≤ 1/2 := by norm_num
  let K := fun j => V.scalarDiagonalKernel ((W.tail d).offset+j) zero_lt_one hh
  have hl : l < 0 := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let D := RealTimeInterval.infiniteOpen 1 0 zero_lt_one
  have hsol := scalarBlowupMetric_isSolutionOn hn zero_lt_one D (fun _ ht => ht)
  have hreg : Icc l 0 ⊆ D.regular := fun _ hs => hs.2.trans_lt zero_lt_one
  obtain ⟨_,_,k,hfund,hmass,_⟩ := pengLu_conjugate_kernel_compactness E M N
    l 0 hl (localSignScaledMetric hn 1 zero_lt_one)
    (fun j => V.scalarRecanonicalMetric ((W.tail d).offset+j) zero_lt_one) Φ K
    (nativeRicciFlowOn_of_solutionOn_regular_subset _ hsol hreg)
    (fun j => V.scalarRecanonicalRicciFlowOn (n := n) ((W.tail d).offset+j)
      zero_lt_one hh le_rfl)
    (fun j s hs => V.scalarDiagonalKernel_spec _ zero_lt_one hh s ⟨hs.1.le,hs.2.le⟩ 0
      ⟨hl.le,le_rfl⟩ hs.2.le)
    ⟨W.scalarKernelComparison n zero_lt_one hh V⟩ p id strictMono_id
  exact ⟨k,hfund,hmass⟩

end RicciFlow.VolumeDichotomy
