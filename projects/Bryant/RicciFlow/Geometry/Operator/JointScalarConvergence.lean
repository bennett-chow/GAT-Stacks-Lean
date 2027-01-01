/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.SpatialPartialConvergence
import RicciFlow.Analysis.Calculus.Compactness.LocalScalarAlgebra
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Algebra
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian

/-! # Compact smooth convergence of actual scalar geometric operators -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Compactness
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual squared metric gradient converges jointly smoothly from actual
inverse-metric and scalar convergence, in the same fixed chart. -/
theorem mapCInfConvergence_joint_gradient_energy
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (g₀ : ℝ → SmoothRiemannianMetric I M)
    (f : ℕ → ℝ → M → ℝ) (f₀ : ℝ → M → ℝ) (p : M)
    {U : Set (ℝ × E)} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target)
    (hA : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n z => chartInvGramOnE (g n z.1) p i j z.2)
      (fun z => chartInvGramOnE (g₀ z.1) p i j z.2))
    (hAs : ∀ n i j, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (g n z.1) p i j z.2) U)
    (hA₀s : ∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (g₀ z.1) p i j z.2) U)
    (hf : MapCInfConvergenceOnCompacts U
      (fun n z => scalarOnE (I := I) p (f n z.1) z.2)
      (fun z => scalarOnE (I := I) p (f₀ z.1) z.2))
    (hfs : ∀ n, ContDiffOn ℝ ∞
      (fun z : ℝ × E => scalarOnE (I := I) p (f n z.1) z.2) U)
    (hf₀s : ContDiffOn ℝ ∞
      (fun z : ℝ × E => scalarOnE (I := I) p (f₀ z.1) z.2) U)
    : MapCInfConvergenceOnCompacts U
      (fun n z => (g n z.1).inner ((extChartAt I p).symm z.2)
        (gradientFun (g n z.1) (f n z.1) ((extChartAt I p).symm z.2))
        (gradientFun (g n z.1) (f n z.1) ((extChartAt I p).symm z.2)))
      (fun z => (g₀ z.1).inner ((extChartAt I p).symm z.2)
        (gradientFun (g₀ z.1) (f₀ z.1) ((extChartAt I p).symm z.2))
        (gradientFun (g₀ z.1) (f₀ z.1) ((extChartAt I p).symm z.2))) := by
  have hd (i : Fin (Module.finrank ℝ E)) :=
    mapCInfConvergence_spatial_partialDeriv hU hf hfs hf₀s i
  have hds (n : ℕ) (i : Fin (Module.finrank ℝ E)) :=
    contDiffOn_spatial_partialDeriv hU (hfs n) i
  have hd₀s (i : Fin (Module.finrank ℝ E)) :=
    contDiffOn_spatial_partialDeriv hU hf₀s i
  have hc := mapCInfConvergence_sum_on hU
    (fun i => mapCInfConvergence_sum_on hU
      (fun j => mapCInfConvergence_mul hU
        (mapCInfConvergence_mul hU (hA i j) (hd j) (fun n => hAs n i j)
          (hA₀s i j) (fun n => hds n j) (hd₀s j)) (hd i)
        (fun n => (hAs n i j).mul (hds n j)) ((hA₀s i j).mul (hd₀s j))
        (fun n => hds n i) (hd₀s i))
      (fun j n => ((hAs n i j).mul (hds n j)).mul (hds n i))
      (fun j => ((hA₀s i j).mul (hd₀s j)).mul (hd₀s i)))
    (fun i n => ContDiffOn.sum fun j _ => ((hAs n i j).mul (hds n j)).mul (hds n i))
    (fun i => ContDiffOn.sum fun j _ => ((hA₀s i j).mul (hd₀s j)).mul (hd₀s i))
  have heq (a : SmoothRiemannianMetric I M) (w : M → ℝ) (z : ℝ × E) (hz : z ∈ U) :
      a.inner ((extChartAt I p).symm z.2)
        (gradientFun a w ((extChartAt I p).symm z.2))
        (gradientFun a w ((extChartAt I p).symm z.2)) =
      ∑ i, ∑ j, chartInvGramOnE a p i j z.2 *
        partialDeriv j (scalarOnE (I := I) p w) z.2 *
        partialDeriv i (scalarOnE (I := I) p w) z.2 := by
    have hbase := extChartAt_symm_mem_trivializationAt_baseSet (I := I) p (hUt z hz)
    have hchart := (extChartAt I p).right_inv (hUt z hz)
    have he := normGradSqFun_eq_chartInvGram_sum a p (f := w) hbase
      (by rw [hchart]; exact (isOpen_extChartAt_target (I := I) p).interior_eq.symm ▸ hUt z hz)
    simpa only [normGradSqFun_def, gradient_eq_gradFun, hchart, chartInvGramOnE_def] using he
  exact hc.congr hU (fun n z hz => heq (g n z.1) (f n z.1) z hz)
    (fun z hz => heq (g₀ z.1) (f₀ z.1) z hz)

/-- The actual Levi-Civita Laplacian converges jointly smoothly from its actual
inverse-metric, Christoffel and scalar two-jet inputs in the same fixed chart. -/
theorem mapCInfConvergence_joint_laplacian [T2Space M]
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (g₀ : ℝ → SmoothRiemannianMetric I M)
    (f : ℕ → ℝ → M → ℝ) (f₀ : ℝ → M → ℝ) (p : M)
    {U : Set (ℝ × E)} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target)
    (hA : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n z => chartInvGramOnE (g n z.1) p i j z.2)
      (fun z => chartInvGramOnE (g₀ z.1) p i j z.2))
    (hAs : ∀ n i j, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (g n z.1) p i j z.2) U)
    (hA₀s : ∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (g₀ z.1) p i j z.2) U)
    (hf : MapCInfConvergenceOnCompacts U
      (fun n z => scalarOnE (I := I) p (f n z.1) z.2)
      (fun z => scalarOnE (I := I) p (f₀ z.1) z.2))
    (hfs : ∀ n, ContDiffOn ℝ ∞
      (fun z : ℝ × E => scalarOnE (I := I) p (f n z.1) z.2) U)
    (hf₀s : ContDiffOn ℝ ∞
      (fun z : ℝ × E => scalarOnE (I := I) p (f₀ z.1) z.2) U)
    (hΓ : ∀ i j k, MapCInfConvergenceOnCompacts U
      (fun n z => chartChristoffel (g n z.1) p i j k z.2)
      (fun z => chartChristoffel (g₀ z.1) p i j k z.2))
    (hΓs : ∀ n i j k, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartChristoffel (g n z.1) p i j k z.2) U)
    (hΓ₀s : ∀ i j k, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartChristoffel (g₀ z.1) p i j k z.2) U)
    (hfslice : ∀ n z, z ∈ U → ContMDiff I 𝓘(ℝ, ℝ) ∞ (f n z.1))
    (hf₀slice : ∀ z, z ∈ U → ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ z.1)) :
    MapCInfConvergenceOnCompacts U
      (fun n z => laplacian (LeviCivita (g n z.1)) (g n z.1) (f n z.1)
        ((extChartAt I p).symm z.2))
      (fun z => laplacian (LeviCivita (g₀ z.1)) (g₀ z.1) (f₀ z.1)
        ((extChartAt I p).symm z.2)) := by
  have hd (i : Fin (Module.finrank ℝ E)) :=
    mapCInfConvergence_spatial_partialDeriv hU hf hfs hf₀s i
  have hds (n : ℕ) (i : Fin (Module.finrank ℝ E)) :=
    contDiffOn_spatial_partialDeriv hU (hfs n) i
  have hd₀s (i : Fin (Module.finrank ℝ E)) :=
    contDiffOn_spatial_partialDeriv hU hf₀s i
  have hdd (i j : Fin (Module.finrank ℝ E)) :=
    mapCInfConvergence_spatial_partialDeriv hU (hd j) (fun n => hds n j) (hd₀s j) i
  have hdds (n : ℕ) (i j : Fin (Module.finrank ℝ E)) :=
    contDiffOn_spatial_partialDeriv hU (hds n j) i
  have hdd₀s (i j : Fin (Module.finrank ℝ E)) :=
    contDiffOn_spatial_partialDeriv hU (hd₀s j) i
  have hb (i j : Fin (Module.finrank ℝ E)) := mapCInfConvergence_sum_on hU
    (fun k => mapCInfConvergence_mul hU (hΓ i j k) (hd k)
      (fun n => hΓs n i j k) (hΓ₀s i j k) (fun n => hds n k) (hd₀s k))
    (fun k n => (hΓs n i j k).mul (hds n k))
    (fun k => (hΓ₀s i j k).mul (hd₀s k))
  have hbs (n : ℕ) (i j : Fin (Module.finrank ℝ E)) :=
    ContDiffOn.sum fun k (_ : k ∈ Finset.univ) => (hΓs n i j k).mul (hds n k)
  have hb₀s (i j : Fin (Module.finrank ℝ E)) :=
    ContDiffOn.sum fun k (_ : k ∈ Finset.univ) => (hΓ₀s i j k).mul (hd₀s k)
  have hc := mapCInfConvergence_sum_on hU
    (fun i => mapCInfConvergence_sum_on hU
      (fun j => mapCInfConvergence_mul hU (hA i j)
        (mapCInfConvergence_sub_on hU (hdd i j) (hb i j)
          (fun n => hdds n i j) (hdd₀s i j) (fun n => hbs n i j) (hb₀s i j))
        (fun n => hAs n i j) (hA₀s i j)
        (fun n => (hdds n i j).sub (hbs n i j)) ((hdd₀s i j).sub (hb₀s i j)))
      (fun j n => (hAs n i j).mul ((hdds n i j).sub (hbs n i j)))
      (fun j => (hA₀s i j).mul ((hdd₀s i j).sub (hb₀s i j))))
    (fun i n => ContDiffOn.sum fun j _ =>
      (hAs n i j).mul ((hdds n i j).sub (hbs n i j)))
    (fun i => ContDiffOn.sum fun j _ =>
      (hA₀s i j).mul ((hdd₀s i j).sub (hb₀s i j)))
  have heq (a : SmoothRiemannianMetric I M) (w : M → ℝ)
      (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (z : ℝ × E) (hz : z ∈ U) :
      laplacian (LeviCivita a) a w ((extChartAt I p).symm z.2) =
      ∑ i, ∑ j, chartInvGramOnE a p i j z.2 *
        (partialDeriv i (partialDeriv j (scalarOnE (I := I) p w)) z.2 -
          ∑ k, chartChristoffel a p i j k z.2 *
            partialDeriv k (scalarOnE (I := I) p w) z.2) := by
    have hsrc : (extChartAt I p).symm z.2 ∈ (chartAt H p).source := by
      simpa only [extChartAt_source] using (extChartAt I p).map_target (hUt z hz)
    rw [laplacian_eq_chart_hessian_trace a p hw hsrc]
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def,
      chartInvGramOnE_def, (extChartAt I p).right_inv (hUt z hz)]
  exact hc.congr hU (fun n z hz => heq (g n z.1) (f n z.1) (hfslice n z hz) z hz)
    (fun z hz => heq (g₀ z.1) (f₀ z.1) (hf₀slice z hz) z hz)

end RicciFlow.Geometry.Operator
