/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartAmbientApproximationStatement

/-! # Child: almost isometric charts with `C¹`-close coordinates

Deep analytic child of `SliceChartAmbientApproximationStatement`: the same
statement without its Gram-determinant clause, which follows from the other
clauses for `θ ≤ 1/10` (`SliceChartAmbientApproximationGram`). Bamler III
(arXiv:2009.03243v2), Lemma `Lem_almost_eucl_slice_loc` (b) and its proof.
Proposed routes are recorded at the theorem.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Uniform almost isometric ambient charts near the pole in which the
transformed coordinates are `C¹`-close to a coisometry (no Gram clause). -/
def SliceChartC1ApproximationStatement : Prop :=
  ∀ A θ : ℝ, 0 < θ → ∃ η₀ ρ₀ : ℝ, 0 < η₀ ∧ ρ₀ ∈ Ioc (0 : ℝ) (1 / 10) ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ (q : X.data.M) (t η s : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
  t ∈ Icc (-2 : ℝ) (-1) → η ∈ Ioc (0 : ℝ) η₀ → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ splittingStart t η s →
  splittingStart 0 δ 1 ≤ splittingStart t η s →
  t + s ^ 2 ≤ splittingEnd 0 δ 1 →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q t →
  -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η s) t q →
  0 < B.det →
  IsStrongSplittingMap X.data.S.base.metric X.kernel t η s q
    (splittingLinearAction B (poleShiftedCoordinates y t q)) →
  let g4 := (X.data.S.base.metric t).transContinuousLinearEquiv e
  let yt : Fin 2 → X.data.M → ℝ := fun i =>
    splittingLinearAction B (poleShiftedCoordinates y t q) i t
  ∀ x : X.data.M, riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (s / 5) →
  ∃ (ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓘(ℝ, E)).transContinuousLinearEquiv e) (EuclideanSpace ℝ (Fin 4)) X.data.M ∞)
    (Lc : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
    (∀ u, ‖ContinuousLinearMap.adjoint Lc u‖ = ‖u‖) ∧
    ψ 0 = x ∧ Metric.ball 0 (ρ₀ * s) ⊆ ψ.source ∧
    (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * s), ∀ ev,
      (1 - θ) * ‖ev‖ ^ 2 ≤ g4.inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev) ∧
      g4.inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        ≤ (1 + θ) * ‖ev‖ ^ 2) ∧
    (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * s),
      DifferentiableAt ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => yt i (ψ v))) v ∧
      ‖fderiv ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => yt i (ψ v))) v - Lc‖ ≤ θ)

end RicciFlow.Bamler.Structure
