/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.WeightedDataEvolution
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataChartEquation
import RicciFlow.Analysis.Parabolic.LocalCylinder.PointwiseSmoothLimit
import RicciFlow.Geometry.Operator.ForwardChartJetBound

/-! # The actual mass has smooth original coordinate heat limits -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology BigOperators NNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s c d R r C : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Locally bounded kernel averages of possibly unbounded nonnegative
continuous data are smooth on smaller original cylinders. Compact cutoffs,
uniform local jets and pointwise convergence preserve the actual heat equation. -/
theorem weightedDataEvolution_chart_smooth_and_equation
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hforward : ∀ t ∈ Ioo s b, ∀ x y, HasDerivWithinAt (fun r => K x r y s)
      (laplacian (LeviCivita (g t)) (g t) (fun z => K z t y s) x) (Icc s b) t)
    (hg : LocallySmoothOn g (Icc c b)) (has : a ≤ s)
    (hsc : s < c) (hcd : c < d) (hdb : d < b)
    (hpos : ∀ t ∈ Ioc s b, ∀ x y, 0 ≤ K x t y s)
    {F : M → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    (hi : ∀ t ∈ Ioc s b, ∀ x,
      Integrable (fun y => K x t y s * F y) (riemannianVolumeMeasure I M (g s)))
    (f : ℕ → M → ℝ) (hf : ∀ n, Continuous (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (hb : ∀ n x, f n x ∈ Icc 0 1) (hmono : ∀ x, Monotone (fun n => f n x))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 1))
    (p : M) (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hr : 0 < r) (hrR : r < R)
    (hball : closedBall x₀ R ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)
    (hC : 0 ≤ C)
    (hlocal : ∀ t ∈ Icc c b, ∀ x ∈ closedBall x₀ R,
      parabolicEuclideanChartRepresentation I p (compactDataEvolution g K s F) t x ≤ C) :
    ContDiffOn ℝ ∞ (Function.uncurry
      (parabolicEuclideanChartRepresentation I p (compactDataEvolution g K s F)))
      (Icc d b ×ˢ ball x₀ r) ∧
      ∀ t ∈ Icc d b, ∀ x ∈ ball x₀ r,
        cylinderOperator d b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
          (fun t x => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
            g p i j (parabolicPoint t x)))
          (fun t x => ∑ i, parabolicChartDriftCoefficient g p i (parabolicPoint t x) •
            EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
          (parabolicEuclideanChartRepresentation I p (compactDataEvolution g K s F)) t x = 0 := by
  let U := (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target
  let A := fun t x => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
    g p i j (parabolicPoint t x))
  let drift := fun t x => ∑ i, parabolicChartDriftCoefficient g p i (parabolicPoint t x) •
    EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i
  let u := fun n => parabolicEuclideanChartRepresentation I p
    (compactDataEvolution g K s (fun y => f n y * F y))
  have hU : IsOpen U := (isOpen_extChartAt_target p).preimage
    (toEuclidean (E := E)).symm.continuous
  have hu (n : ℕ) : ContDiffOn ℝ ∞ (Function.uncurry (u n)) (Icc c b ×ˢ U) :=
    contDiffOn_compactDataEvolution_chart hK has hsc (hcd.trans hdb) le_rfl
      ((hf n).mul hF) ((hc n).mul_right) p
  have heq (n : ℕ) : ∀ t ∈ Icc c b, ∀ x ∈ U,
      cylinderOperator c b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
        A drift (u n) t x = 0 :=
    compactDataEvolution_chart_equation hK hforward hg has hsc
      (hcd.trans hdb) le_rfl ((hf n).mul hF) ((hc n).mul_right) p
  have huBound (n : ℕ) (t : ℝ) (ht : t ∈ Icc c b)
      (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hx : x ∈ closedBall x₀ R) :
      |u n t x| ≤ C := by
    have hh := compactDataEvolution_cutoff_tendsto hF0 hpos hi hf hb hmono hlim
      ⟨hsc.trans_le ht.1, ht.2⟩ ((extChartAt I p).symm ((toEuclidean (E := E)).symm x))
    change |compactDataEvolution g K s (fun y => f n y * F y) t
      ((extChartAt I p).symm ((toEuclidean (E := E)).symm x))| ≤ C
    rw [abs_of_nonneg (hh.1 n)]
    exact (hh.2.1 n).trans (hlocal t ht x hx)
  have hj (k m : ℕ) : ∃ C : ℝ≥0, ∀ n, ∀ t ∈ Icc d b, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
        (fun t => u n t y) (Icc d b) t) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := RicciFlow.Geometry.Operator.exists_uniform_forward_chart_mixed_jet_bound
      g (hcd.trans hdb) hg hcd hdb hrR hC p x₀ hball k m
    exact ⟨C, fun n => hC (u n) (hu n)
      (fun t ht x hx => heq n t ht x (hball (ball_subset_closedBall hx)))
      (fun t ht x hx => huBound n t ht x hx)⟩
  apply smooth_equation_of_pointwise_limit_and_mixed_bounds hcd hdb hr hU x₀
    ((closedBall_subset_closedBall hrR.le).trans hball)
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) A drift u _ hu hj heq
  intro t ht x hx
  exact (compactDataEvolution_cutoff_tendsto hF0 hpos hi hf hb hmono hlim
    ⟨(hsc.trans hcd).trans_le ht.1, ht.2⟩ _).2.2.2


end RicciFlow.Analysis.Heat.Evolving
