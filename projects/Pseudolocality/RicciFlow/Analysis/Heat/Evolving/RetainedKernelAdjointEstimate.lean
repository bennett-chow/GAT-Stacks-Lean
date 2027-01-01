/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelTestIntegrals
import RicciFlow.Analysis.Heat.Evolving.ApproximantInitialEstimates
import RicciFlow.Analysis.Heat.Evolving.AdjointTestError

/-! # One uniform compact-data initial estimate for the retained original sequence -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- One original compact smooth test has one exact adjoint ODE barrier on
all sufficiently large retained cores, uniformly over both times and every
original pole, including poles outside a varying core. -/
theorem exists_retained_kernel_uniform_adjoint_estimate
    (hab : a < b) (hg : LocallySmoothOn g (Icc a b)) (hC : 0 ≤ C)
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop,
      ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
        |(∫ x, (A i).pullbackKernel x t y s * f x
          ∂riemannianVolumeMeasure I M (g t)) - f y| ≤
          RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s) := by
  classical
  have hcores (Q : Set M) (hQ : IsCompact Q) : ∃ n, ∀ i ≥ n, Q ⊆ (A i).source := by
    obtain ⟨n, hn⟩ := hcover Q hQ
    exact ⟨n, fun i hi => (hn i hi).trans (interior_subset.trans (A i).contains)⟩
  obtain ⟨P, hP, n, hn⟩ := exists_uniform_approximant_test_laplacian_bound
    g isCompact_Icc (uniqueDiffOn_Icc hab) hg (fun i => (A i).metric)
    (fun i => (A i).source) (fun i => (A i).target) (fun i => (A i).core)
    (fun i t _ => (A i).pullback t) hcores hf hc
  obtain ⟨B₀, hB₀⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hfB (x : M) : |f x| ≤ B := by
    by_cases hx : x ∈ tsupport f
    · exact (show |f x| ≤ B₀ by simpa only [Real.norm_eq_abs] using hB₀ x hx).trans
        (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact hB
  obtain ⟨m, hm⟩ := hcores (tsupport f) hc
  refine ⟨P + C * B, add_nonneg hP (mul_nonneg hC hB), ?_⟩
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop m] with i hi him
  intro s t has hst htb y
  let q := (Subtype.val : (A i).target → (A i).N).extend
    (fun z : (A i).target => f ((A i).core.symm z).val) 0
  have hq := hn i hi
  have hqB (z : (A i).N) : |q z| ≤ B := by
    by_cases hz : z ∈ (A i).target
    · change |q (⟨z, hz⟩ : (A i).target).val| ≤ B
      have he := Subtype.val_injective.extend_apply
        (fun w : (A i).target => f ((A i).core.symm w).val) (0 : (A i).N → ℝ)
        (⟨z, hz⟩ : (A i).target)
      change q z = _ at he
      rw [he]
      exact hfB _
    · have hzero : q z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hq.2.2.1 h))
      rw [hzero, abs_zero]
      exact hB
  by_cases hy : y ∈ (A i).source
  · let z : (A i).source := ⟨y, hy⟩
    let : SigmaCompactSpace (A i).source := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (A i).source.isOpen)
    have hh := closed_kernel_adjoint_test_error_bound (A i).metric (A i).analytic.adjointData
      hC hP hB (A i).volumeRateBound hq.1 hq.2.2.2.2 hqB has hst htb ((A i).core z).val
    rw [hq.2.2.2.1 z] at hh
    have heq := RicciFlow.Geometry.Metric.integral_core_test_transport (g t) ((A i).metric t)
      (A i).source (A i).target (A i).core ((A i).pullback t) hf hc (hm i him)
      (fun x => (A i).kernel x t ((A i).core z).val s)
    change (∫ x, (A i).kernel x t ((A i).core z).val s * q x
      ∂sliceVolume (A i).metric t) = _ at heq
    rw [heq, ← (A i).integral_pullbackKernel_mul_later_eq z s t f] at hh
    exact hh
  · have hz : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hm i him h))
    have hk (x : M) : (A i).pullbackKernel x t y s = 0 := by
      simp only [ClosedKernelCore.pullbackKernel]
      split_ifs <;> simp_all
    simp only [hk, zero_mul, integral_zero, hz, sub_zero, abs_zero]
    exact RicciFlow.Analysis.ODE.initialBarrier_nonneg hC
      (add_nonneg hP (mul_nonneg hC hB)) (sub_nonneg.mpr hst.le)

end RicciFlow.Analysis.Heat.Evolving
