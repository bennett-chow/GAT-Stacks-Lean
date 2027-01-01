/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateRows
import RicciFlow.VolumeDichotomy.CanonicalInnerSelection
import RicciFlow.VolumeDichotomy.ScalarClosedDiagonalLimit

/-! # Peng Lu's compactness theorem for actual conjugate fundamental solutions

Theorem 2.1 of arXiv:1005.0871 is used for backward Ricci conjugate heat kernels
in elapsed time from h, with X=0, Q=scalar curvature and mass bound one.
Only its local uniform and subprobability conclusions are needed. For Ricci
flows in time-independent comparison maps the Ricci equation expresses time
derivatives of the metric, and of its scalar curvature, in spatial jets.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pointed smooth inner comparisons through the pole. The metric extension
is required to agree with the actual pullback on a neighborhood of every
chosen compact, uniformly over the closed slab. -/
structure InnerKernelComparison (l h : ℝ)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) where
  reference : SmoothRiemannianMetric 𝓘(ℝ, E) M
  extensionMetric : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M
  agrees : ∀ C : Set M, IsCompact C → ∀ᶠ j in atTop, ∃ U : Set M, IsOpen U ∧ C ⊆ U ∧
    U ⊆ (Φ j).source ∧ ∀ s ∈ Icc l h, ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
      (extensionMetric j s).inner x v w = (g j s).inner (Φ j x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x w)
  jets : ∀ C : Set M, IsCompact C → ∀ m : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    ∀ s ∈ Icc l h, metricDerivNormSupOn C m (extensionMetric j s) (G s) reference < η

/-- External Theorem 2.1, restricted to the original closed flows. No
specified limiting density or convergence to a minimal kernel is assumed.
The point in each closed source is the actual image of x. -/
def PengLuConjugateKernelCompactness (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    [ConnectedSpace M] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], ∀ (l h : ℝ), l < h →
    ∀ (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
      (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N),
      IsRicciFlowOn G (Icc l h) → (∀ j, IsRicciFlowOn (g j) (Icc l h)) →
      (∀ j s, s ∈ Ioo l h → IsEvolvingHeatKernel (g j) s h (K j)) →
      Nonempty (InnerKernelComparison l h G g Φ) → ∀ (p : M) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ k : ℝ → M → ℝ,
        IsConjugateFundamentalDensity G l h p k ∧
        (∀ s ∈ Ioo l h, ∫⁻ y, ENNReal.ofReal (k s y) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s) ≤ 1) ∧
        ∀ C : Set M, IsCompact C → ∀ a b : ℝ, Icc a b ⊆ Ioo l h → ∀ η : ℝ, 0 < η →
          ∀ᶠ i in atTop, ∀ s ∈ Icc a b, ∀ y ∈ C,
            |K (σ (τ i)) (Φ (σ (τ i)) p) h (Φ (σ (τ i)) y) s - k s y| < η

/-- Full sequence convergence of the raw closed kernel on compact cylinders.
Subsequential compactness, probability and minimality imply identification.
The same maps used in the convergence of the metrics occur in both kernel arguments. -/
theorem raw_kernel_uniform_of_pengLu_minimal
    [CompactSpace N] [NeZero (Module.finrank ℝ E)]
    (hLu : PengLuConjugateKernelCompactness E M N)
    (l h : ℝ) (hl : l < h) (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N)
    (hG : IsRicciFlowOn G (Icc l h)) (hg : ∀ j, IsRicciFlowOn (g j) (Icc l h))
    (hK : ∀ j s, s ∈ Ioo l h → IsEvolvingHeatKernel (g j) s h (K j))
    (hcomp : InnerKernelComparison l h G g Φ) (p : M) (ν : ℝ → Measure M)
    (hν : ∀ s, IsProbabilityMeasure (ν s)) {k : ℝ → M → ℝ}
    (hmin : IsMinimalConjugateDensity G l h p ν k) (C : Set M) (hC : IsCompact C)
    (a b : ℝ) (hwin : Icc a b ⊆ Ioo l h) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc a b, ∀ y ∈ C, |K j (Φ j p) h (Φ j y) s - k s y| < η := by
  by_contra hn
  obtain ⟨σ,hσ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  obtain ⟨τ,_,k',hf,hm,hlim⟩ := hLu l h hl G g Φ K hG hg hK ⟨hcomp⟩ p σ hσ
  obtain ⟨i,hi⟩ := (hlim C hC a b hwin η hη).exists
  apply hbad (τ i)
  intro s hs y hy
  rw [hmin.eq_of_subprobability hν hf hm (hwin hs)]
  exact hi s hs y hy

end RicciFlow.VolumeDichotomy
