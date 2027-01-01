/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CandidateFixedWeakRows

/-! # Original native source columns after the actual comparison offset -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- The fixed-tolerance weak-map producer expressed in every sufficiently
late original native column, with the actual comparison offset removed only
from the pole-map index. No inner subsequence is selected. -/
theorem scalar_inner_fixed_tolerance_weaklySplit
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (hdim : Module.finrank ℝ E = 4)
    (n : ℕ) {q h δ : ℝ} (hq : 0 < q) (hh : h ≤ q / 2) (hh₀ : 0 < h)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    (z : M) (v : ℝ → M → ℝ) {C : Set M} (hC : IsCompact C)
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (Iio q ×ˢ univ))
    (hsupp : ∀ s ≤ h, Function.support (v s) ⊆ C)
    (hwin : Icc (splittingStart h δ 1) (splittingEnd h δ 1) ⊆ Ioo (-((n : ℝ) + 1)) h)
    {β : ℝ} (hβ : 0 < β)
    (hsmall : 2 * β * (splittingEnd h δ 1 - splittingStart h δ 1) ≤ δ)
    (hmodel : ∀ t ∈ Icc (splittingStart h δ 1) (splittingEnd h δ 1),
      (∫⁻ x, ENNReal.ofReal (|deriv (fun s => v s x) t -
        laplacian (LeviCivita (localSignScaledMetric hn q hq t))
          (localSignScaledMetric hn q hq t) (v t) x| +
            |normGradSqFun (localSignScaledMetric hn q hq t) (v t) x - 1|)
              ∂transportedPoleMeasure hn μ q h z t) ≤ ENNReal.ofReal β) :
    let : CompactSpace N := ⟨W.source.closed⟩
    let d := 2 * scalarSourceDepth n q + 1
    ∀ᶠ i in atTop, IsWeaklySplit (V.scalarRecanonicalMetric i hq)
      (V.scalarDiagonalKernel i hq hh) h δ 1
      (W.scalarComparisonMap d V (i - (W.tail d).offset) z) 1 := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let d := 2 * scalarSourceDepth n q + 1
  have hw := W.scalar_inner_fixed_tolerance_weak_maps hLu μ hprob hmin hdim n hq hh hh₀
    hδ hδ1 V z v hC hv hsupp hwin hβ hsmall hmodel
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop ((W.tail d).offset + N)] with i hi
  have hidx : (W.tail d).offset + (i - (W.tail d).offset) = i := by omega
  have hj := hN (i - (W.tail d).offset) (by omega)
  rw [hidx] at hj
  exact ⟨_,hj⟩

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
