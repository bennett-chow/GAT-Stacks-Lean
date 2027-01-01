/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.SelectedCollapsingKernelGap
import RicciFlow.Pseudolocality.Kernel.SuppliedRescaledDensity
import RicciFlow.Pseudolocality.Compactness.SelectedKernelInputs
import RicciFlow.Pseudolocality.Kernel.SuppliedKernelGap
import RicciFlow.Pseudolocality.Compactness.SelectedNoncollapsingLimit
import RicciFlow.Pseudolocality.Compactness.SelectedCollapsingLimit
import RicciFlow.Geometry.Exponential.PointedEuclideanLimit

/-! # The two complete selected blowup branches with their actual defects -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Pseudolocality.Contradiction
open scoped Manifold ContDiff Topology ENNReal CompactlySupported
namespace RicciFlow.Pseudolocality.Compactness
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Entropy RicciFlow.Geometry.Curvature
private local instance {n : ℕ} (P : PointedRiemannianManifold (𝓡 n)) :
    MeasurableSpace P.M := borel P.M
private local instance {n : ℕ} (P : PointedRiemannianManifold (𝓡 n)) :
    BorelSpace P.M := ⟨rfl⟩
private local instance {n : ℕ} {a δ e : ℝ} (c : CompleteCounterexample n a δ e) :
    MeasurableSpace c.M := borel c.M
private local instance {n : ℕ} {a δ e : ℝ} (c : CompleteCounterexample n a δ e) :
    BorelSpace c.M := ⟨rfl⟩

/-- The actual collapsing branch produces a fixed negative gap for the same
original kernels after both exact parabolic rescalings are undone. Shared
rescaling validity is explicit and no new kernel is selected. -/
theorem exists_collapsing_original_selected_kernel_gap
    {n : ℕ} (hn : 2 ≤ n) {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 ≤ Γ)
    (c : ∀ i : ℕ, ClosedCounterexample.{u} n a (deficit i) (spatialScale n Γ i))
    (s : ∀ i : ℕ, SelectedCounterexample (c i).toCompleteCounterexample
      (internalCoefficient n a) (selectionRadius n Γ i))
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1)
    (hrzero : Tendsto r atTop (𝓝 0))
    (hsmall : ∀ i, 4 * r i ^ 2 ≤ internalCoefficient n a)
    (hInj : letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (by omega : n ≠ 0)⟩
      ∀ i, Geometry.Riemannian.intrinsicInjectivityRadiusOf
        (s (ρ i)).rescaledPointed.metric
        ((s (ρ i)).rescaledPointed_complete (internalCoefficient_bounds hn ha).1)
        (s (ρ i)).rescaledPointed.basepoint = ENNReal.ofReal (r i))
    (K : ∀ i, KernelFunction (c i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (c i).g 0 (s i).time (K i))
    (hscaled1 : ∀ i, IsEvolvingHeatKernel
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
      (-(internalCoefficient n a / 4)) 0
      (rescaledKernel n (K i) (s i).Q (s i).time))
    (hscaled2 : ∀ i, IsEvolvingHeatKernel
      (rescaledMetricFamily
        (rescaledMetricFamily (c (ρ i)).g (s (ρ i)).Q (s (ρ i)).Q_pos (s (ρ i)).time)
        ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) 0) (-1) 0
      (rescaledKernel n (rescaledKernel n (K (ρ i)) (s (ρ i)).Q (s (ρ i)).time) ((r i) ^ 2)⁻¹ 0))
    (hV : ∀ i, ∀ t ∈ Ico 0 (s i).time, ∀ x,
      slicePerelmanV ((c i).g t) (fun y => K i (s i).point (s i).time y t)
        ((s i).time - t) x ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential n (K i) (s i).point (s i).time t (s i).point)
        (𝓝[>] 0) (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (beta : ℝ), StrictMono ψ ∧ 0 < beta ∧
      ∀ᶠ j in atTop,
        let i := ρ (ψ j)
        let tau := ((1 / 2) / ((r (ψ j)) ^ 2)⁻¹) / (s i).Q
        let t := (s i).time - tau
        (∫ x in riemannianBallOf ((c i).g t) (s i).point (Real.sqrt tau),
          slicePerelmanV ((c i).g t) (terminalDensity (K i) (s i).point (s i).time tau) tau x
            ∂riemannianVolumeMeasure (𝓡 n) (c i).M ((c i).g t)) ≤ -beta := by
  let α := internalCoefficient n a
  have hα : 0 < α := (internalCoefficient_bounds hn ha).1
  let Kone : ∀ i, KernelFunction (c i).M :=
    fun i => rescaledKernel n (K i) (s i).Q (s i).time
  have htime (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 (α / 4)) :
      t / (s i).Q < (s i).time := by
    apply (div_lt_iff₀ (s i).Q_pos).mpr
    have hh := (s i).large
    nlinarith [ht.2]
  have htransport (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 (α / 4)) :=
    Kernel.supplied_rescaled_kernel_sign_and_ball_integral (c i).g (K i) (hK i)
      (s i).Q_pos ht.1 (by simpa only [sub_zero] using (htime i t ht).le) (s i).point
      (by
        have hτ : 0 < t / (s i).Q := div_pos ht.1 (s i).Q_pos
        have hh := hV i ((s i).time - t / (s i).Q)
          ⟨sub_nonneg.mpr (htime i t ht).le, sub_lt_self _ hτ⟩
        intro x
        change slicePerelmanV ((c i).g ((s i).time - t / (s i).Q))
          (fun y => K i (s i).point (s i).time y ((s i).time - t / (s i).Q))
          (t / (s i).Q) x ≤ 0
        simpa only [sub_sub_cancel] using hh x)
  have hVone : ∀ i t, t ∈ Ioo 0 (α / 4) → ∀ x,
      slicePerelmanV
        (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time (-t))
        (terminalDensity (Kone i) (s i).point 0 t) t x ≤ 0 := by
    intro i t ht
    simpa only [finrank_euclideanSpace_fin] using (htransport i t ht).1
  have hzone : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential n (Kone i) (s i).point 0 t (s i).point) (𝓝[>] 0) (𝓝 0) :=
    fun i => Kernel.terminal_sqrt_potential_tendsto_rescaled n (K i) (s i).point
      (s i).Q_pos (s i).time (hzero i)
  let g₁ := fun i => rescaledMetricFamily (c (ρ i)).g (s (ρ i)).Q (s (ρ i)).Q_pos (s (ρ i)).time
  let Ktwo : ∀ i, KernelFunction (c (ρ i)).M :=
    fun i => rescaledKernel n (Kone (ρ i)) ((r i) ^ 2)⁻¹ 0
  have htime₂ (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      t / ((r i) ^ 2)⁻¹ ∈ Ioo 0 (α / 4) := by
    rw [div_inv_eq_mul]
    refine ⟨mul_pos ht.1 (sq_pos_of_pos (hr i)), ?_⟩
    have hh := mul_lt_mul_of_pos_right ht.2 (sq_pos_of_pos (hr i))
    have hs := hsmall i
    dsimp only [α]
    nlinarith
  have htransport₂ (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 1) :=
    Kernel.supplied_rescaled_kernel_sign_and_ball_integral (g₁ i) (Kone (ρ i)) (hscaled1 (ρ i))
      (inv_pos.mpr (sq_pos_of_pos (hr i))) ht.1
      (by simpa only [zero_sub, neg_neg] using (htime₂ i t ht).2.le) (s (ρ i)).point
      (by simpa only [zero_sub] using hVone (ρ i) _ (htime₂ i t ht))
  have hVtwo : ∀ i t, t ∈ Ioo 0 1 → ∀ x,
      slicePerelmanV
        (rescaledMetricFamily (g₁ i) ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) 0 (-t))
        (terminalDensity (Ktwo i) (s (ρ i)).point 0 t) t x ≤ 0 := by
    intro i t ht
    simpa only [finrank_euclideanSpace_fin] using (htransport₂ i t ht).1
  have hztwo : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential n (Ktwo i) (s (ρ i)).point 0 t (s (ρ i)).point) (𝓝[>] 0) (𝓝 0) :=
    fun i => Kernel.terminal_sqrt_potential_tendsto_rescaled n (Kone (ρ i)) (s (ρ i)).point
      (inv_pos.mpr (sq_pos_of_pos (hr i))) 0 (hzone (ρ i))
  let : ∀ i, CompactSpace (c i).toCompleteCounterexample.M :=
    fun i => inferInstanceAs (CompactSpace (c i).M)
  obtain ⟨φ, beta, hφ, hbeta, hball⟩ :=
    exists_collapsing_selected_kernel_gap (deficit ∘ ρ) ((spatialScale n Γ) ∘ ρ)
      ((selectionRadius n Γ) ∘ ρ) (fun i => (c (ρ i)).toCompleteCounterexample)
      (fun i => s (ρ i)) hn hα ((schedule_limits hn hΓ).2.2.comp hρ.tendsto_atTop)
      r hr hr1 hrzero hsmall hInj Ktwo hscaled2 hVtwo hztwo
  refine ⟨φ, beta, hφ, hbeta, ?_⟩
  filter_upwards [hball] with j hj
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have heq₂ := (htransport₂ (φ j) (1 / 2) ht).2
  have heq₁ := (htransport (ρ (φ j)) _ (htime₂ (φ j) (1 / 2) ht)).2
  simp only [finrank_euclideanSpace_fin, zero_sub] at heq₂ heq₁
  exact heq₁.symm.le.trans (heq₂.symm.le.trans hj)

end RicciFlow.Pseudolocality.Compactness
