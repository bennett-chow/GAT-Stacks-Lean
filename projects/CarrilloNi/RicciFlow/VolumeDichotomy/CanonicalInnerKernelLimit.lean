/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PengLuKernelCompactness
import RicciFlow.VolumeDichotomy.InnerCanonicalWindow
import RicciFlow.VolumeDichotomy.ScalarBlowupFlow

/-! # Limiting conjugate kernel on the actual inner comparison maps -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Li--Wang I, Theorem 3.4, in the scaled and time-shifted coordinates.
It asserts that the particular measures used in the moment estimates have
the stochastic minimal density. Stochasticity itself follows separately
from the Markov property of the same original kernel. -/
def HasMinimalRescaledPoleKernels (hn : normalizedGradientRicciSoliton g f)
    (μ : M → ℝ → Measure M) : Prop :=
  ∀ (q l h : ℝ) (hq : 0 < q), l < h → h < q → ∀ p : M, ∃ k : ℝ → M → ℝ,
    IsMinimalConjugateDensity (localSignScaledMetric hn q hq) l h p
      (transportedPoleMeasure hn μ q h p) k

namespace CandidateCanonicalLimitWitness
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)

/-- The compact exhaustion, volume gauge and time-independent pullbacks for
the fixed inner convergence, with the exact two source offsets. -/
def scalarKernelComparison (n : ℕ) {q h : ℝ} (hq : 0 < q) (hh : h ≤ q / 2)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one) :
    let d := 2 * scalarSourceDepth n q + 1
    InnerKernelComparison (-((n : ℝ) + 1)) h (localSignScaledMetric hn q hq)
      (fun j => V.scalarRecanonicalMetric ((W.tail d).offset+j) hq)
      (W.scalarComparisonMap d V) := by
  intro d
  refine {
    reference := scaleMetric (q / 2) (half_pos hq) (Diffeomorph.pullbackMetricCross
      ((pointedCanonicalSlab g f hn o d).S.family.metric 0)
      (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 (-1))).symm)
    extensionMetric := fun j => W.scalarMetricExtension d (V.offset+j) hq
    agrees := ?_
    jets := ?_ }
  · intro C hC
    filter_upwards [W.scalarMetricExtension_agrees_closed_row d V hq hC] with j hj
    obtain ⟨U,ho,hU,hs,hg⟩ := hj
    exact ⟨U,ho,hU,hs,fun s _ => hg s⟩
  · intro C hC m η hη
    obtain ⟨j₀,hj⟩ := W.scalarMetricExtension_converges d hq
      (scalar_old_window_subset_classicalSlab hq hh le_rfl) hC m hη
    filter_upwards [eventually_ge_atTop j₀] with j hi
    exact hj (V.offset+j) (by omega)

/-- Raw closed conjugate kernels converge uniformly on each compact inner
cylinder to the finite minimal model density. The same kernel represents the
transported measure in every moment and cutoff-error estimate. -/
theorem scalar_inner_kernel_uniform (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (n : ℕ) {q h : ℝ} (hq : 0 < q)
    (hh : h ≤ q / 2) (hh₀ : 0 < h)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one) (p : M) :
    let l := -((n : ℝ) + 1)
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := W.scalarComparisonMap d V
    let K := fun j => V.scalarDiagonalKernel ((W.tail d).offset+j) hq hh
    ∃ k : ℝ → M → ℝ, IsMinimalConjugateDensity (localSignScaledMetric hn q hq) l h p
      (transportedPoleMeasure hn μ q h p) k ∧
      ∀ C : Set M, IsCompact C → ∀ a b : ℝ, Icc a b ⊆ Ioo l h → ∀ η : ℝ, 0 < η →
        ∀ᶠ j in atTop, ∀ s ∈ Icc a b, ∀ y ∈ C, |K j (Φ j p) h (Φ j y) s - k s y| < η := by
  intro l d Φ K
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  have hl : l < h := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq' : h < q := hh.trans_lt (half_lt_self hq)
  obtain ⟨k,hk⟩ := hmin q l h hq hl hq' p
  refine ⟨k,hk,?_⟩
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hG := scalarBlowupMetric_isSolutionOn hn hq D (fun _ hs => hs)
  have hreg : Icc l h ⊆ D.regular := fun _ hs => hs.2.trans_lt hq'
  intro C hC a b hwin η hη
  apply raw_kernel_uniform_of_pengLu_minimal hLu l h hl _ _ Φ K
    (nativeRicciFlowOn_of_solutionOn_regular_subset _ hG hreg)
    (fun j => V.scalarRecanonicalRicciFlowOn (n := n) ((W.tail d).offset+j) hq hh le_rfl)
    (fun j s hs => V.scalarDiagonalKernel_spec _ hq hh s ⟨hs.1.le,hs.2.le⟩ h
      ⟨hl.le,le_rfl⟩ hs.2.le)
    (W.scalarKernelComparison n hq hh V) p _ (transportedPoleMeasure_probability hn μ hprob q h p)
    hk C hC a b hwin η hη

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
