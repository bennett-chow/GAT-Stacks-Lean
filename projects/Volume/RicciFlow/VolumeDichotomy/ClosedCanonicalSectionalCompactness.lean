/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalSectionalBounds
import RicciFlow.VolumeDichotomy.LocalScalarCompactness

/-! # Actual two-sided scalar compactness from canonical closed-flow cylinders

The existing local compactness engine consumes genuine cylinders. This
module supplies them directly from the canonical test, preserving a fixed
future and past width and the scalar lower bound before the sequence.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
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

/-- One positive scalar floor and one two-sided normalized cylinder radius
work for every escaping low-ratio sequence, using only the canonical
coordinate. The full spatial ball and both closed time edges are retained. -/
theorem CandidateCanonicalLimitWitness.fixed_rescaled_neighborhood_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ m c : ℝ, 0 < m ∧ 0 < c ∧ (∀ y, m ≤ metricScalarAt g y) ∧
      ∀ xs : ℕ → M, Tendsto (fun i => f (xs i)) atTop atTop →
      Tendsto (fun i => metricScalarAt g (xs i)/f (xs i)) atTop (𝓝 0) →
      ∀ᶠ i in atTop, ∃ hQ : 0 < metricScalarAt g (xs i),
        metricScalarAt (scalarBlowupMetric hn hQ 0) (xs i) = 1 ∧
        ∀ s ∈ Icc (-c^2) (c^2), ∀ y ∈ riemannianBallOf (scalarBlowupMetric hn hQ 0) (xs i) c,
          Real.sqrt (Tensor0SBundle.normSq0S (scalarBlowupMetric hn hQ s) y 4
            (metricRm04 (scalarBlowupMetric hn hQ s) y)) ≤ (c⁻¹)^2 := by
  obtain ⟨m,A,σ,c,hm,hA,hσ,hc,hlow,hregion⟩ :=
    W.scalar_scale_cylinders_of_closed_regularity hdim hzero κ hcompare h17 hmin hexclude
  refine ⟨m,c,hm,hc,hlow,?_⟩
  intro xs hf hq
  filter_upwards [hf.eventually_ge_atTop A,hq.eventually (gt_mem_nhds hσ)] with i hi hratio
  have hs := (div_lt_iff₀ (hA.trans_le hi)).1 hratio
  have href : canonicalReferencePoint hn 0 (xs i) = xs i := by
    rw [canonicalReferencePoint,canonicalFlowParameter_zero,canonicalFlowMap_zero]
    rfl
  have hh := hregion 0 (xs i) zero_lt_one
  rw [href] at hh
  obtain ⟨hQ,hw,hC⟩ := hh hi hs.le
  simp only [scalarCanonicalScalar,scalarCanonicalMetric,canonicalMetricFamily_zero,sub_zero]
    at hQ hw hC
  exact ⟨hQ,scalarBlowupMetric_scalar_one hn hQ,
    scalarBlowupMetric_curvature_bound hn hQ hc hw hC⟩

/-- The local Hamilton compactness chart at the start of Appendix B follows
from canonical scalar cylinders and the spatial noncollapse input. No chart,
line, arbitrary-coordinate approximation, or universal regularity is assumed. -/
theorem CandidateCanonicalLimitWitness.exists_twoSided_scalar_chart_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ κ : ℝ, 0 < κ ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) κ)
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ m : ℝ, ∃ hm : 0 < m, ∃ hfloor : ∀ y, m ≤ metricScalarAt g y,
    ∃ h r R : ℝ, ∃ hh : 0 < h, h < m/4 ∧ 0 < r ∧ 0 < R ∧
      Nonempty (CenteredSmoothFlowChart
        (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n)))) x (-h) h
        (by linarith) r R) := by
  obtain ⟨m,c,hm,hc,hfloor,hcyl⟩ := W.fixed_rescaled_neighborhood_of_closed_regularity
    hdim hzero κ hcompare h17 hmin hexclude
  obtain ⟨κ₀,hκ₀,hv⟩ := hvol
  refine ⟨m,hm,hfloor,?_⟩
  apply exists_twoSided_scalar_chart_of_cylinders hn hdim x hm hc hκ₀ (fun n => hfloor (x n)) hv
  filter_upwards [hcyl x hf hq] with n hn'
  obtain ⟨_,_,hh⟩ := hn'
  exact hh

end RicciFlow.VolumeDichotomy
