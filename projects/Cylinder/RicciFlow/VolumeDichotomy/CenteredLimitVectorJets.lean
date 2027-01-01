/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.ConnectionEvaluation

/-! # Passing a common varying vector field through convergent connections -/
noncomputable section
open Bundle Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {α : Type*} {l : Filter α}

/-- Actual coordinate first jets of varying fields and Christoffel convergence
imply convergence of the genuine covariant derivative. -/
theorem centeredLimit_covariantDerivative_of_vector_jets
    (g : α → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (Y : α → (y : M) → TangentSpace I y) (YLim : (y : M) → TangentSpace I y)
    (p x : M) (hx : x ∈ chartLeviCivitaGoodSet (I := I) p)
    (hY : ∀ i, MDifferentiableAt I I.tangent (T% (Y i)) x)
    (hLim : MDifferentiableAt I I.tangent (T% YLim) x)
    (hΓ : ∀ i j k, Tendsto (fun a => chartChristoffel (g a) p i j k (extChartAt I p x)) l
      (𝓝 (chartChristoffel gLim p i j k (extChartAt I p x))))
    (hval : ∀ j, Tendsto (fun a => (chartModelBasis E).repr
      (chartESectionRepr (I := I) p (Y a) x) j) l
      (𝓝 ((chartModelBasis E).repr (chartESectionRepr (I := I) p YLim x) j)))
    (hder : ∀ v : TangentSpace I x, Tendsto (fun a =>
      fderiv ℝ (chartESectionRepr (I := I) p (Y a) ∘ (extChartAt I p).symm)
        (extChartAt I p x) (trivToE (I := I) p x v)) l
      (𝓝 (fderiv ℝ (chartESectionRepr (I := I) p YLim ∘ (extChartAt I p).symm)
        (extChartAt I p x) (trivToE (I := I) p x v))))
    (v : TangentSpace I x) :
    Tendsto (fun a => (LeviCivita (g a)).toFun (Y a) x v) l
      (𝓝 ((LeviCivita gLim).toFun YLim x v)) := by
  simp_rw [LeviCivita_chart_apply _ p hx (hY _) v,
    LeviCivita_chart_apply _ p hx hLim v, chartLeviCivita_apply _ p _ hx v,
    christoffelCorrection_apply]
  apply ((trivFromE (I := I) p x).continuous.tendsto _).comp
  apply (hder v).add
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro k _
  exact ((tendsto_const_nhds.mul (hval j)).mul (hΓ i j k)).smul tendsto_const_nhds

end RicciFlow.VolumeDichotomy
