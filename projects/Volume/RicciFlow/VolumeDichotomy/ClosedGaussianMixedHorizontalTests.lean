/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGaussianRealEnergyPoles
import RicciFlow.VolumeDichotomy.ClosedMixedGaussianInitialData

/-! # Mixed Gaussian heat tests at every prescribed regular comparison point -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure RicciFlow.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- One sequence approaching the specified chart point works for every bounded
horizontal caloric test of uniformly bounded initial energy. The only directional
assumption on the tests is asymptotic orthogonality at the initial slice. -/
theorem closedStrongLine_mixed_gaussian_poles_for_horizontal_tests
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {J : Set ℝ} (R : MetricFlowPair J)
    (φ : R.flow.RegularChart) (t : φ.times) (acc : IsLeftAccumulationTime R.times t.val)
    {s : ℝ} (hst : s < t.val) (hth : t.val < h) (x₀ : φ.Carrier)
    (ξ : ℕ → ℕ) (hξ : Tendsto ξ atTop atTop) :
    let H (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ c : RegularSliceComparison (φ.metric t.val) x₀ (fun i => g (ξ i) t.val)
        (fun i => conjugateKernelMeasure (g (ξ i)) (H (ξ i)) h (p (ξ i)) t.val)
        (fun B => (R.conjugate.probability ⟨t.val,φ.times_subset t.property⟩ : Measure _).real
          (φ.slice t '' B)), ∀ x : c.domain,
    let n (i : ℕ) := ξ (c.seq i)
    let ν i (z : N) r := conjugateKernelMeasure (g (n i)) (H (n i)) t.val z r
    ∃ z : ℕ → c.domain, Tendsto z atTop (𝓝 x) ∧
      ∀ (u : ℕ → ℝ → N → ℝ) (B C : ℝ),
        (∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ) ∞ (uncurry (u i))
          (Icc s t.val ×ˢ univ) ∧ ∀ r ∈ Ioo s t.val, ∀ w,
            HasDerivAt (fun r' => u i r' w) (sliceLaplacian (g (n i)) r (u i r) w) r ∧
              |u i r w| ≤ B) →
        (∀ᶠ i in atTop, (∫ w, normGradSqFun (g (n i) s) (u i s) w
          ∂ν i (c.embed i (z i)) s) ≤ C) →
        Tendsto (fun i => ∫ w, |(g (n i) s).inner w (gradientFun (g (n i) s) (y (n i) 0 s) w)
          (gradientFun (g (n i) s) (u i s) w)| ∂ν i (c.embed i (z i)) s) atTop (𝓝 0) →
        ∀ k θ : ℝ, Tendsto (fun i =>
          u i t.val (c.embed i (z i)) * (∫ a, Real.cos (k*a-θ)
            ∂ProbabilityTheory.gaussianReal (y (n i) 0 t.val (c.embed i (z i)))
              (2 * Real.toNNReal (t.val-s))) -
            ∫ w, u i s w * Real.cos (k*y (n i) 0 s w-θ) ∂ν i (c.embed i (z i)) s) atTop (𝓝 0) := by
  intro H split c x n ν
  obtain ⟨z,hz,gram,hess⟩ := closedStrongLine_exists_poles_with_vanishing_real_energies
    hh g hg p hlim y R φ t acc hst hth x₀ ξ hξ split c x
  refine ⟨z,hz,?_⟩
  intro u B C caloric bounded orth k θ
  have late : Tendsto n atTop atTop := hξ.comp c.strict.tendsto_atTop
  have avail := closedStrongLine_eventually_contains_physical_band hst.le hth hlim
  have rem := (gram.const_mul (B*k^2)).add (((orth.add ((((Real.continuous_sqrt.tendsto 0).comp
    hess).const_mul 2).mul_const (Real.sqrt (C/2)))).const_mul (t.val-s)).const_mul (2*|k|))
  simp only [Real.sqrt_zero,mul_zero,zero_mul,add_zero] at rem
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ rem
  filter_upwards [late.eventually avail,late.eventually split,caloric,bounded] with i inside row
    test en
  have src := inside.trans (closedStrongLineAdmissibleDefect_window hh δ (n i))
  have a := src (left_mem_Icc.mpr hst.le)
  have b := src (right_mem_Icc.mpr hst.le)
  let J := closedPoleSlab (n i) h hh
  let S : SolutionOn (I := 𝓘(ℝ,E)) (M := N) J := {base.metric := g (n i)}
  have ha : -((n i : ℝ)+1) < h := by have := Nat.cast_nonneg (α := ℝ) (n i); linarith
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn ha (hg (n i))
  have hk := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g (n i)) ordConnected_Icc
    (hg (n i)).locallySmooth s a t.val b hst.le
  have est := closedLine_mixed_gaussian_bound_from_initial_seed S hS hk
    ((hg (n i)).locallySmooth s a t.val b hst.le) le_rfl hst le_rfl
    (Ioo_subset_Ioo a.1 b.2) src (c.embed i (z i)) (y (n i) 0) (u i) B k θ
    ⟨(row.smooth 0).mono (prod_mono inside Subset.rfl),fun r hr w =>
      (row.heat 0 r (inside (Ioo_subset_Icc_self hr)) w).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hr.1 hr.2) inside)⟩
    ⟨test.1,fun r hr w => (test.2 r hr w).1⟩ (fun r hr w => (test.2 r hr w).2)
  exact est.trans (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [en]))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) _) (sub_nonneg.mpr hst.le))
    (mul_nonneg (by norm_num) (abs_nonneg _))) _)

end RicciFlow.VolumeDichotomy
