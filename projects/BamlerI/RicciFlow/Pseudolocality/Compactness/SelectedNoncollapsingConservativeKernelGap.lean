/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.SelectedBlowupBranches
import RicciFlow.Pseudolocality.Compactness.SelectedKernelInputs
import RicciFlow.Pseudolocality.Kernel.ConservativeKernelGap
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

/-- On the actual noncollapsing selected branch, the same supplied conservative adjoint
kernels give a positive smooth limit and a fixed negative original rescaled-ball
gap. The source scalar bound and terminal rigidity data are derived from the
selected geometry, rather than assumed as independent analytic inputs. -/
theorem exists_noncollapsing_selected_conservative_kernel_gap
    {n : ℕ} {a α : ℝ} (δ e A : ℕ → ℝ)
    (c : ∀ i, CompleteCounterexample.{u} n a (δ i) (e i))
    (s : ∀ i, SelectedCounterexample (c i) α (A i))
    (hn : 2 ≤ n) (hα : 0 < α) (hA : Tendsto A atTop atTop)
    {j : ℝ} (hj : 0 < j)
    (hInj : letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (by omega : n ≠ 0)⟩
      ∀ i, ENNReal.ofReal j ≤ Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (s i).rescaledPointed.metric ((s i).rescaledPointed_complete hα)
      (s i).rescaledPointed.basepoint)
    (K : ∀ i, KernelFunction (c i).M)
    (hK : ∀ i, IsConservativeAdjointKernel
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time) (-(α / 4)) 0 (K i))
    (hV : ∀ i t, t ∈ Ioo 0 (α / 4) → ∀ x,
      slicePerelmanV
        (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time (-t))
        (terminalDensity (K i) (s i).point 0 t) t x ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential n (K i) (s i).point 0 t (s i).point) (𝓝[>] 0) (𝓝 0)) :
    let X : PointedRiemannianSeq.{u, 0, 0} (𝓡 n) := ⟨fun i => (s i).rescaledPointed⟩
    let g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (X.obj i).M :=
      fun i => rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time
    let u := fun i => terminalDensity (K i) (s i).point 0
    ∃ D : ClosedPointedFlowLimit X g (α / 4) (by positivity),
      curvDerivNorm 0 D.space.metric D.space.basepoint = 1 ∧
      (∀ t ∈ Icc (-α / 4) 0, ∀ x : D.space.M, curvDerivNorm 0 (D.flow t) x ≤ 4) ∧
      ∃ (φ : ℕ → ℕ) (v : ℝ × D.space.M → ℝ), StrictMono φ ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 (α / 4) ×ˢ univ) ∧
        (∀ z ∈ Ioo 0 (α / 4) ×ˢ univ, 0 < v z) ∧
        TendstoLocallyUniformlyOn
          (fun j z => u (D.subseq (φ j)) z.1 (D.maps.map (φ j) z.2))
          v atTop (Ioo 0 (α / 4) ×ˢ univ) ∧
    ∃ χ : C^∞⟮𝓡 n, D.space.M; ℝ⟯, ∃ beta : ℝ, 0 < beta ∧
      HasCompactSupport (χ : D.space.M → ℝ) ∧
      tsupport (χ : D.space.M → ℝ) ⊆
        riemannianBallOf (D.flow (-(α / 8))) D.space.basepoint (Real.sqrt (α / 8)) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∫ x, χ x * slicePerelmanV (D.flow (-(α / 8))) (fun y => v (α / 8, y)) (α / 8) x
        ∂riemannianVolumeMeasure (𝓡 n) D.space.M (D.flow (-(α / 8)))) = -2 * beta ∧
      ∀ᶠ j in atTop,
        let i := D.subseq (φ j)
        let e := D.maps.partialDiffeomorph (φ j)
        let q := e.target.indicator (fun y => χ (e.symm y))
        let B := riemannianBallOf (g i (-(α / 8))) (X.obj i).basepoint (Real.sqrt (α / 8))
        let μ := riemannianVolumeMeasure (𝓡 n) (X.obj i).M (g i (-(α / 8)))
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ B ∧
          (∀ x ∈ e.source, q (e x) = χ x) ∧
          (∀ y, q y ∈ Icc (0 : ℝ) 1) ∧
          IntegrableOn (slicePerelmanV (g i (-(α / 8))) (u i (α / 8)) (α / 8)) B μ ∧
          (∫ y in B, slicePerelmanV (g i (-(α / 8))) (u i (α / 8)) (α / 8) y ∂μ) ≤ -beta := by
  let X : PointedRiemannianSeq.{u, 0, 0} (𝓡 n) := ⟨fun i => (s i).rescaledPointed⟩
  let g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (X.obj i).M :=
    fun i => rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time
  obtain ⟨D, hnorm, hbound⟩ := exists_noncollapsing_selected_limit δ e A c s hn hα hA hj hInj
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using (by omega : 0 < n)
  have hsource (i : ℕ) : IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := 𝓡 n) (M := (X.obj i).M)
        (RealTimeInterval.closed (-(α / 4)) 0 (by linarith))) :=
    (s i).rescaled_quarter_isSolutionOn hα
  have hscalar (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 (α / 4))
      (r : ℝ) (hr : r ∈ Ioc 0 t) :
      metricScalarAt (g i (-r)) (X.obj i).basepoint ≤ (n : ℝ) ^ 2 * 4 :=
    (s i).rescaled_base_scalar_le hα ⟨by linarith [hr.2, ht.2], by linarith [hr.1]⟩
  have hsq : ∀ t ∈ Icc (-(α / 4)) 0, ∀ x : D.space.M,
      normSq0S (D.flow t) x 4 (metricRm04At (D.flow t) x) ≤ (4 : ℝ) ^ 2 := by
    intro t ht x
    exact normSqRm_le_sq_of_curvDerivNorm_le _ _
      (hbound t (by simpa only [neg_div] using ht) x)
  have hdefect : Real.sqrt (normSq0S (D.flow 0) D.space.basepoint 4
      (metricRm04At (D.flow 0) D.space.basepoint)) = 1 := by
    rw [← curvDerivNorm_zero_eq_sqrt_normSq, D.terminal]
    exact hnorm
  have hz : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) (K i)
        (X.obj i).basepoint 0 t (X.obj i).basepoint) (𝓝[>] 0) (𝓝 0) := by
    simpa only [X, SelectedCounterexample.rescaledPointed, finrank_euclideanSpace_fin] using hzero
  have hcomplete (i : ℕ) : RiemannianMetricComplete (g i (-(α / 8))) :=
    ((s i).rescaled_cylinder hα).2.1 _ ⟨by linarith, by linarith⟩
  obtain ⟨φ, v, hφ, hv, hvpos, hlu, _hcu, _hcharts, _heq, _hVLim, hgap⟩ :=
    D.exists_positive_conservative_kernel_limit_and_ball_gap hsource hdim K hK hV hz
      (fun _ => (n : ℝ) ^ 2 * 4) hscalar
      (show α / 8 ∈ Ioo 0 (α / 4) by constructor <;> linarith) hcomplete hsq (Or.inl hdefect)
  exact ⟨D, hnorm, hbound, φ, v, hφ, hv, hvpos, hlu, hgap⟩

end RicciFlow.Pseudolocality.Compactness
