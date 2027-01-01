/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.SelectedBlowupBranches
import RicciFlow.Pseudolocality.Compactness.SelectedKernelInputs
import RicciFlow.Pseudolocality.Compactness.SelectedCollapsingKernelInputs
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

/-- The actual collapsing selected branch retains its injectivity normalization
and non-Euclidean flat limit, and the same supplied kernels yield a fixed negative
gap on the original twice-rescaled balls. -/
theorem exists_collapsing_selected_conservative_kernel_gap
    {n : ℕ} {a α : ℝ} (δ e A : ℕ → ℝ)
    (c : ∀ i, CompleteCounterexample.{u} n a (δ i) (e i))
    (s : ∀ i, SelectedCounterexample (c i) α (A i))
    (hn : 2 ≤ n) (hα : 0 < α) (hA : Tendsto A atTop atTop)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1)
    (hrzero : Tendsto r atTop (𝓝 0)) (hsmall : ∀ i, 4 * r i ^ 2 ≤ α)
    (hInj : letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (by omega : n ≠ 0)⟩
      ∀ i, Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (s i).rescaledPointed.metric ((s i).rescaledPointed_complete hα)
      (s i).rescaledPointed.basepoint = ENNReal.ofReal (r i))
    (K : ∀ i, KernelFunction (c i).M)
    (hK : ∀ i, IsConservativeAdjointKernel
      (rescaledMetricFamily
        (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
        ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) 0) (-1) 0 (K i))
    (hV : ∀ i t, t ∈ Ioo 0 1 → ∀ x,
      slicePerelmanV
        (rescaledMetricFamily
          (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
          ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) 0 (-t))
        (terminalDensity (K i) (s i).point 0 t) t x ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential n (K i) (s i).point 0 t (s i).point) (𝓝[>] 0) (𝓝 0)) :
    let g := fun i => rescaledMetricFamily
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
      ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) 0
    ∃ (ψ : ℕ → ℕ) (beta : ℝ), StrictMono ψ ∧ 0 < beta ∧
      ∀ᶠ j in atTop,
        (∫ x in riemannianBallOf (g (ψ j) (-(1 / 2 : ℝ))) (s (ψ j)).point
            (Real.sqrt (1 / 2 : ℝ)),
          slicePerelmanV (g (ψ j) (-(1 / 2 : ℝ)))
            (terminalDensity (K (ψ j)) (s (ψ j)).point 0 (1 / 2)) (1 / 2) x
            ∂riemannianVolumeMeasure (𝓡 n) (c (ψ j)).M (g (ψ j) (-(1 / 2 : ℝ)))) ≤ -beta := by
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (by omega : n ≠ 0)⟩
  let X : PointedRiemannianSeq.{u, 0, 0} (𝓡 n) :=
    ⟨fun i => { M := (s i).rescaledPointed.M
                basepoint := (s i).rescaledPointed.basepoint
                metric := scaleMetric ((r i) ^ 2)⁻¹
                  (inv_pos.mpr (sq_pos_of_pos (hr i))) (s i).rescaledPointed.metric }⟩
  let g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (X.obj i).M :=
    fun i => rescaledMetricFamily
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
      ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) 0
  obtain ⟨_hinj, D, hflat, hne⟩ := exists_collapsing_selected_limit
    δ e A c s hn hα hA r hr hr1 hrzero hsmall hInj
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using (by omega : 0 < n)
  have hsource (i : ℕ) : IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := 𝓡 n) (M := (X.obj i).M)
        (RealTimeInterval.closed (-1) 0 (by norm_num))) :=
    ((s i).injectivity_rescaled_kernel_inputs hα (hr i) (hr1 i) (hsmall i)).1
  have hscalar (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 1)
      (q : ℝ) (hq : q ∈ Ioc 0 t) :
      metricScalarAt (g i (-q)) (X.obj i).basepoint ≤ (n : ℝ) ^ 2 * 4 :=
    ((s i).injectivity_rescaled_kernel_inputs hα (hr i) (hr1 i) (hsmall i)).2
      (-q) ⟨by linarith [hq.2, ht.2], by linarith [hq.1]⟩
  have hsq : ∀ t ∈ Icc (-1) 0, ∀ x : D.space.M,
      normSq0S (D.flow t) x 4 (metricRm04At (D.flow t) x) ≤ (0 : ℝ) ^ 2 := by
    intro t ht x
    exact normSqRm_le_sq_of_curvDerivNorm_le _ _ (hflat t ht x).le
  have hdefect : ¬ ∃ Ψ : D.space.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n),
      Diffeomorph.pullbackMetricCross euclideanMetric Ψ = D.flow 0 := by
    simpa only [D.terminal] using hne
  have hz : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) (K i)
        (X.obj i).basepoint 0 t (X.obj i).basepoint) (𝓝[>] 0) (𝓝 0) := by
    simpa only [X, SelectedCounterexample.rescaledPointed, finrank_euclideanSpace_fin] using hzero
  have hcomplete (i : ℕ) : RiemannianMetricComplete (g i (-(1 / 2 : ℝ))) := by
    have hc := ((s i).rescaled_cylinder hα).2.1 (-(r i)^2 / 2)
      (show -(r i)^2 / 2 ∈ Icc (-α / 2) 0 by
        constructor <;> nlinarith [hsmall i, sq_nonneg (r i)])
    have he : -(1 / 2 : ℝ) / ((r i)^2)⁻¹ = -(r i)^2 / 2 := by
      rw [div_inv_eq_mul]
      ring
    change RiemannianMetricComplete (scaleMetric ((r i)^2)⁻¹
      (inv_pos.mpr (sq_pos_of_pos (hr i)))
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time
        (0 + -(1 / 2 : ℝ) / ((r i)^2)⁻¹)))
    rw [zero_add, he]
    exact hc.scaleMetric _ _
  obtain ⟨φ, v, hφ, _hv, _hvpos, _hlu, _hcu, _hcharts, _heq, _hVLim, hgap⟩ :=
    D.exists_positive_conservative_kernel_limit_and_ball_gap hsource hdim K hK hV hz
      (fun _ => (n : ℝ) ^ 2 * 4) hscalar
      (show (1 / 2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num) hcomplete hsq (Or.inr hdefect)
  obtain ⟨χ, beta, hbeta, _hχc, _hχs, _hχ01, _hχint, hball⟩ := hgap
  refine ⟨D.subseq ∘ φ, beta, D.strictMono.comp hφ, hbeta, ?_⟩
  filter_upwards [hball] with j hj
  exact hj.2.2.2.2.2.2

end RicciFlow.Pseudolocality.Compactness
