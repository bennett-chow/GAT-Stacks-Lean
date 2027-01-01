/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitTensorEvaluation
import RicciFlow.VolumeDichotomy.CenteredLimitGradientJets

/-! # Parallelism of the actual common limiting gradient field -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Coordinate convergence of actual first jets and vanishing actual Hessian
pairings force the limiting section to be parallel. -/
theorem centeredLimit_parallel_of_field_jets
    (g : ℕ → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (Y : ℕ → (y : M) → TangentSpace I y) (V : (y : M) → TangentSpace I y)
    (p x : M) (hx : x ∈ chartLeviCivitaGoodSet (I := I) p)
    (hY : ∀ n, MDifferentiableAt I I.tangent (T% (Y n)) x)
    (hV : MDifferentiableAt I I.tangent (T% V) x)
    (hΓ : ∀ i j k, Tendsto (fun n => chartChristoffel (g n) p i j k (extChartAt I p x)) atTop
      (𝓝 (chartChristoffel gLim p i j k (extChartAt I p x))))
    (hG : ∀ i j, Tendsto (fun n => chartGramMatrix (g n) p x i j) atTop
      (𝓝 (chartGramMatrix gLim p x i j)))
    (hval : ∀ j, Tendsto (fun n => (chartModelBasis E).repr
      (chartESectionRepr (I := I) p (Y n) x) j) atTop
      (𝓝 ((chartModelBasis E).repr (chartESectionRepr (I := I) p V x) j)))
    (hder : ∀ v : TangentSpace I x, Tendsto (fun n =>
      fderiv ℝ (chartESectionRepr (I := I) p (Y n) ∘ (extChartAt I p).symm)
        (extChartAt I p x) (trivToE (I := I) p x v)) atTop
      (𝓝 (fderiv ℝ (chartESectionRepr (I := I) p V ∘ (extChartAt I p).symm)
        (extChartAt I p x) (trivToE (I := I) p x v))))
    (hzero : ∀ v w : TangentSpace I x, Tendsto
      (fun n => (g n).inner x ((LeviCivita (g n)) (Y n) x v) w) atTop (𝓝 0))
    (v : TangentSpace I x) : (LeviCivita gLim) V x v = 0 := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    have hs := (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source p x).mp hx
    simpa only [trivializationAt_baseSet_eq_chartAt_source (I := I),
      ← extChartAt_source_eq_chartAt_source (I := I)] using hs
  have hd := centeredLimit_covariantDerivative_of_vector_jets g gLim Y V p x hx hY hV
    hΓ hval hder v
  have hpair (w : TangentSpace I x) := centeredLimit_tensor_evaluation_tendsto p x hbase
    (fun n => (g n).inner x) (gLim.inner x)
    (fun n => (LeviCivita (g n)) (Y n) x v) (fun _ => w)
    ((LeviCivita gLim) V x v) w hG
    (((trivToE (I := I) p x).continuous.tendsto _).comp hd) tendsto_const_nhds
  have hz (w : TangentSpace I x) : gLim.inner x ((LeviCivita gLim) V x v) w = 0 :=
    tendsto_nhds_unique (hpair w) (hzero v w)
  by_contra hne
  exact (ne_of_gt (gLim.pos x _ hne)) (hz _)

end RicciFlow.VolumeDichotomy
