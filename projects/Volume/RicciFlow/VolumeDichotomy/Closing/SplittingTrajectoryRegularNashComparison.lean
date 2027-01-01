/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashTail
import RicciFlow.VolumeDichotomy.ClosedForwardHeatLaplacian
import RicciFlow.VolumeDichotomy.ClosedForwardHeatDatumRange

/-! # Uniform small-age transition tails on the prescribed closed rows

The comparison is purely geometric: its prescribed maps and actual metric
jets supply the cutoff Laplacian bound. No kernel convergence or entropy
limit is a premise. The chosen original kernels are retained literally.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- One geometric constant precedes the original row, every point in the
cutoff's unit region and every pair of times in the fixed physical window. -/
theorem eventually_original_kernel_cutoff_tail_of_comparison
    {l H a b : ℝ} (hab : a < b)
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {h : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (cmp : InnerKernelComparison l H g h Φ) (hwin : Icc a b ⊆ Ioo l H)
    (hg : MetricFamilyLocallySmoothOn g a b) (K : ℕ → KernelFunction N)
    (hK : ∀ᶠ j in atTop, IsEvolvingHeatKernel (h j) a b (K j))
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφrange : ∀ x, φ x ∈ Icc 0 1)
    {C : Set M} (hC : IsCompact C) (hzero : ∀ x ∉ C, φ x = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop, ∀ p : M, φ p = 1 →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
        (conjugateKernelMeasure (h j) (K j) t (Φ j p) s).real ((Φ j) '' C)ᶜ ≤ D * (t - s) := by
  obtain ⟨D,hD,hbound⟩ := cmp.eventually_closedForwardDatum_laplacian_bound
    hab hwin hg hφ hC hzero
  refine ⟨D,hD,?_⟩
  filter_upwards [hbound, cmp.agrees C hC, hK] with j hj hsource hkernel
  obtain ⟨U,_,hCU,hUs,_⟩ := hsource
  have hCs : C ⊆ (Φ j).source := hCU.trans hUs
  have hsmooth := closedForwardDatum_contMDiff (Φ j) hφ hC hCs hzero
  have himage : IsCompact ((Φ j) '' C) :=
    hC.image_of_continuousOn ((Φ j).contMDiffOn_toFun.continuousOn.mono hCs)
  have hzero' (y : N) (hy : y ∉ (Φ j) '' C) : closedForwardDatum (Φ j) φ y = 0 := by
    exact transportedScalar_eq_zero (Φ j) (fun _ => φ) (S := univ)
      (fun _ _ x hx => hzero x hx) (mem_univ 0) hy
  intro p hp s hs t ht hst
  have hpC : p ∈ C := by
    by_contra hnot
    have hz := hzero p hnot
    linarith
  have hp' : closedForwardDatum (Φ j) φ (Φ j p) = 1 := by
    change transportedScalar (Φ j) (fun _ => φ) 0 (Φ j p) = 1
    rw [transportedScalar_apply (Φ j) (fun _ => φ) (hCs hpC) 0]
    exact hp
  apply original_kernel_tail_le_laplacian_mul_age hkernel hs.1 hst ht.2
    (hsmooth.of_le (by decide)) _
    (fun y => (closedForwardDatum_mem_Icc (Φ j) zero_le_one hφrange y).2)
    (Φ j p) hp' himage.measurableSet hzero'
  intro r hr x
  exact hj r ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩ x

end RicciFlow.VolumeDichotomy.Closing
