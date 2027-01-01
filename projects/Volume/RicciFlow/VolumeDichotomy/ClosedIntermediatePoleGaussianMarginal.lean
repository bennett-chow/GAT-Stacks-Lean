/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedIntermediatePoleGramDecay
import RicciFlow.VolumeDichotomy.ClosedGaussianMarginalGramBound

/-! # Gaussian height marginals at the original intermediate poles -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure RicciFlow.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On each fixed pair of strict-past times, the earlier height under the
kernel at an intermediate pole has the Gaussian cosine integrals in mean
absolute error over the original distribution of those poles. -/
theorem closedStrongLine_gaussian_marginal_at_intermediate_poles
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {s T : ℝ} (hsT : s < T) (hTh : T < h) (k θ : ℝ) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal
      |(∫ a, Real.cos (k*a-θ) ∂ProbabilityTheory.gaussianReal (y n 0 T z)
        (2 * Real.toNNReal (T-s))) -
        ∫ x, Real.cos (k*y n 0 s x-θ) ∂conjugateKernelMeasure (g n) (K n) T z s|
      ∂conjugateKernelMeasure (g n) (K n) h (p n) T) atTop (𝓝 0) := by
  intro K split
  have gram := closedStrongLine_gram_defect_at_intermediate_poles hh g hg p hlim y hsT.le hTh
    (fun _ => T) (.of_forall fun _ => ⟨⟨le_rfl,hTh.le⟩,hsT⟩) split
  have bound := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (k^2)) gram
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at bound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ≥0∞))
    tendsto_const_nhds bound (.of_forall fun _ => bot_le)
  have bands := closedStrongLine_eventually_contains_physical_band hsT.le hTh hlim
  filter_upwards [bands,split] with n inside row
  have src := inside.trans (closedStrongLineAdmissibleDefect_window hh δ n)
  have hs := src (left_mem_Icc.mpr hsT.le)
  have ht := src (right_mem_Icc.mpr hsT.le)
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
    (hg n).locallySmooth s hs T ht hsT.le
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  apply closedLine_gaussian_marginal_gram_bound hK ((hg n).locallySmooth s hs T ht hsT.le)
    le_rfl hsT le_rfl z (y n 0) k θ ((row.smooth 0).mono (prod_mono inside Subset.rfl))
  intro r hr x
  exact (row.heat 0 r (inside (Ioo_subset_Icc_self hr)) x).hasDerivAt
    (mem_of_superset (Icc_mem_nhds hr.1 hr.2) inside)

end RicciFlow.VolumeDichotomy
