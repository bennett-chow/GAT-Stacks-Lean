/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.SelectedNoncollapsingKernelGap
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

/-- The actual noncollapsing branch gives a fixed negative gap for the same
original kernels. The shared rescaling producer is exposed solely as validity
of the explicitly rescaled kernels on the required smaller slab. -/
theorem exists_noncollapsing_original_selected_kernel_gap
    {n : ℕ} (hn : 2 ≤ n) {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 ≤ Γ)
    (c : ∀ i : ℕ, ClosedCounterexample.{u} n a (deficit i) (spatialScale n Γ i))
    (s : ∀ i : ℕ, SelectedCounterexample (c i).toCompleteCounterexample
      (internalCoefficient n a) (selectionRadius n Γ i))
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ)
    {j : ℝ} (hj : 0 < j)
    (hInj : letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (by omega : n ≠ 0)⟩
      ∀ i, ENNReal.ofReal j ≤ Geometry.Riemannian.intrinsicInjectivityRadiusOf
        (s (ρ i)).rescaledPointed.metric
        ((s (ρ i)).rescaledPointed_complete (internalCoefficient_bounds hn ha).1)
        (s (ρ i)).rescaledPointed.basepoint)
    (K : ∀ i, KernelFunction (c i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (c i).g 0 (s i).time (K i))
    (hscaled : ∀ i, IsEvolvingHeatKernel
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
      (-(internalCoefficient n a / 4)) 0
      (rescaledKernel n (K i) (s i).Q (s i).time))
    (hV : ∀ i, ∀ t ∈ Ico 0 (s i).time, ∀ x,
      slicePerelmanV ((c i).g t) (fun y => K i (s i).point (s i).time y t)
        ((s i).time - t) x ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential n (K i) (s i).point (s i).time t (s i).point)
        (𝓝[>] 0) (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (beta : ℝ), StrictMono ψ ∧ 0 < beta ∧
      ∀ᶠ j in atTop,
        let i := ψ j
        let tau := (internalCoefficient n a / 8) / (s i).Q
        let t := (s i).time - tau
        (∫ x in riemannianBallOf ((c i).g t) (s i).point (Real.sqrt tau),
          slicePerelmanV ((c i).g t) (terminalDensity (K i) (s i).point (s i).time tau) tau x
            ∂riemannianVolumeMeasure (𝓡 n) (c i).M ((c i).g t)) ≤ -beta := by
  let α := internalCoefficient n a
  have hα : 0 < α := (internalCoefficient_bounds hn ha).1
  let Khat : ∀ i, KernelFunction (c i).M :=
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
  have hVhat : ∀ i t, t ∈ Ioo 0 (α / 4) → ∀ x,
      slicePerelmanV
        (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time (-t))
        (terminalDensity (Khat i) (s i).point 0 t) t x ≤ 0 := by
    intro i t ht
    simpa only [finrank_euclideanSpace_fin] using (htransport i t ht).1
  have hzhat : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential n (Khat i) (s i).point 0 t (s i).point) (𝓝[>] 0) (𝓝 0) :=
    fun i => Kernel.terminal_sqrt_potential_tendsto_rescaled n (K i) (s i).point
      (s i).Q_pos (s i).time (hzero i)
  let : ∀ i, CompactSpace (c i).toCompleteCounterexample.M :=
    fun i => inferInstanceAs (CompactSpace (c i).M)
  obtain ⟨D, _hnorm, _hbound, φ, v, hφ, _hv, _hvpos, _hlu,
    χ, beta, hbeta, _hχc, _hχs, _hχ01, _hχint, hball⟩ :=
    exists_noncollapsing_selected_kernel_gap (deficit ∘ ρ) ((spatialScale n Γ) ∘ ρ)
      ((selectionRadius n Γ) ∘ ρ) (fun i => (c (ρ i)).toCompleteCounterexample)
      (fun i => s (ρ i)) hn hα ((schedule_limits hn hΓ).2.2.comp hρ.tendsto_atTop)
      hj hInj (fun i => Khat (ρ i)) (fun i => hscaled (ρ i))
      (fun i => hVhat (ρ i)) (fun i => hzhat (ρ i))
  refine ⟨ρ ∘ D.subseq ∘ φ, beta, hρ.comp (D.strictMono.comp hφ), hbeta, ?_⟩
  filter_upwards [hball] with j hj
  have hb := hj.2.2.2.2.2.2
  have heq := (htransport (ρ (D.subseq (φ j))) (α / 8)
    (show α / 8 ∈ Ioo 0 (α / 4) by constructor <;> linarith)).2
  simp only [finrank_euclideanSpace_fin] at heq
  exact heq.symm.le.trans hb

end RicciFlow.Pseudolocality.Compactness
