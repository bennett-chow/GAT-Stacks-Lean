/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredLimitMetricEvaluation
import DifferentialGeometry.Geometry.Operator.Gradient.ChartPairing
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalRicciHessian
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Algebra

/-! # Spatial convergence of the directional derivative in the heat commutator -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- On a fixed physical slice the scalar product of the gradients of two signed
fields converges with every spatial derivative in the same comparison chart. -/
theorem closedLine_smooth_directional_pairing_on_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (g R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hm : MetricCInfConvergenceOnCompacts G g R) (p : M)
    (f : Fin 2 → ℕ → M → ℝ) (u : Fin 2 → M → ℝ)
    (hf : ∀ a n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f a n))
    (hu : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u a))
    (hj : ∀ a, MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) p).target
      (fun n => scalarOnE (I := 𝓘(ℝ, E)) p (f a n)) (scalarOnE (I := 𝓘(ℝ, E)) p (u a))) :
    let D (m : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a b : M → ℝ) (x : M) :=
      m.inner x (gradientFun m a x) (gradientFun m b x)
    MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) p).target
      (fun n => scalarOnE (I := 𝓘(ℝ, E)) p (D (G n) (f 0 n) (f 1 n)))
      (scalarOnE (I := 𝓘(ℝ, E)) p (D g (u 0) (u 1))) := by
  intro D
  let I := 𝓘(ℝ, E)
  let V := (extChartAt I p).target
  have hV : IsOpen V := isOpen_extChartAt_target p
  let d (a : M → ℝ) (i : Fin (Module.finrank ℝ E)) :=
    partialDeriv (E := E) i (scalarOnE (I := I) p a)
  have smooth {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) (i : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (d a i) V :=
    ((scalarOnE_contDiffOn p ha).fderiv_of_isOpen hV (m := ∞) (by simp)).clm_apply contDiffOn_const
  have deriv (a : Fin 2) (i : Fin (Module.finrank ℝ E)) :
      MapCInfConvergenceOnCompacts V (fun n => d (f a n) i) (d (u a) i) := by
    have hs (n : ℕ) := scalarOnE_contDiffOn p (hf a n)
    have hs₀ := scalarOnE_contDiffOn p (hu a)
    exact mapCInfConvergence_clm hV (ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E i))
      ((hj a).fderivOn hV hs hs₀) (fun n => (hs n).fderiv_of_isOpen hV (m := ∞) (by simp))
      (hs₀.fderiv_of_isOpen hV (m := ∞) (by simp))
  let A (m : SmoothRiemannianMetric I M) (i j : Fin (Module.finrank ℝ E)) :=
    chartInvGramOnE m p i j
  have coeff := mapCInfConvergence_chartInvGram_of_gram G g p hV Subset.rfl
    (fun i j => chartGram_mapCInf_of_metricConvergence G g R hm p i j)
  have prod (i j : Fin (Module.finrank ℝ E)) := mapCInfConvergence_mul hV
    (mapCInfConvergence_mul hV (coeff i j) (deriv 0 j)
      (fun n => chartInvGramOnE_contDiffOn (G n) p i j) (chartInvGramOnE_contDiffOn g p i j)
      (fun n => smooth (hf 0 n) j) (smooth (hu 0) j)) (deriv 1 i)
    (fun n => (chartInvGramOnE_contDiffOn (G n) p i j).mul (smooth (hf 0 n) j))
    ((chartInvGramOnE_contDiffOn g p i j).mul (smooth (hu 0) j))
    (fun n => smooth (hf 1 n) i) (smooth (hu 1) i)
  have reg (m : SmoothRiemannianMetric I M) (a b : M → ℝ) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
      (hb : ContMDiff I 𝓘(ℝ) ∞ b) (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun y => A m i j y * d a j y * d b i y) V :=
    ((chartInvGramOnE_contDiffOn m p i j).mul (smooth ha j)).mul (smooth hb i)
  have S := mapCInfConvergence_sumOn hV Finset.univ
    (fun i => mapCInfConvergence_sumOn hV Finset.univ (prod i)
      (fun j n => reg (G n) _ _ (hf 0 n) (hf 1 n) i j) (reg g _ _ (hu 0) (hu 1) i))
    (fun i n => ContDiffOn.sum fun j _ => reg (G n) _ _ (hf 0 n) (hf 1 n) i j)
    (fun i => ContDiffOn.sum fun j _ => reg g _ _ (hu 0) (hu 1) i j)
  have eval (m : SmoothRiemannianMetric I M) (a b : M → ℝ) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
      (hb : ContMDiff I 𝓘(ℝ) ∞ b) (y : E) (hy : y ∈ V) :
      scalarOnE (I := I) p (D m a b) y = ∑ i, ∑ j, A m i j y * d a j y * d b i y := by
    have hx := (extChartAt I p).map_target hy
    rw [extChartAt_source_eq_chartAt_source] at hx
    have H := inner_gradientFun_eq_chartGradientBilin m p (ha.mdifferentiable (by simp) _)
      (hb.mdifferentiable (by simp) _) hx
    simpa only [D, scalarOnE, chartGradientBilin_apply, (extChartAt I p).right_inv hy,
      A, d, partialDeriv, chartInvGramOnE_def] using H
  exact S.congr hV (fun n => eval (G n) _ _ (hf 0 n) (hf 1 n)) (eval g _ _ (hu 0) (hu 1))

end RicciFlow.VolumeDichotomy
