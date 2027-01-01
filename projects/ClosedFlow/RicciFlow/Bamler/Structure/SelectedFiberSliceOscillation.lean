/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SelectedFiberSliceChartStatement
import RicciFlow.Bamler.Structure.ClosedRowPotentialOscillation

/-! # Potential oscillation on selected fibers from the slice charts

Bamler III, Proposition 17.3 (`Prop_Slicing_c`, display `eq_ef4_ef4_diff`),
at a single scale. On a regular two-scalar fiber of an actual closed row, the
uniform slice charts of `SelectedFiberSliceChartStatement` and the coarea
energy of the fiber bound the oscillation of `e^{-f/4}` across the intrinsic
`s/10`-ball by `C(A) s^{1/2} (det B)^{-1/4}`. The chart statement remains a
named hypothesis.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- On a selected fiber, uniform slice charts at `(q, s)` give the intrinsic
oscillation bound for the actual source potential at that scale. -/
theorem ClosedUnitRicciSource.selected_fiber_potential_oscillation_of_slice_charts
    (hChart : SelectedFiberSliceChartStatement.{u, uE}) (hdim : Module.finrank ℝ E = 4)
    (A : ℝ) :
    ∃ a P Q η₀ : ℝ, a ∈ Ioc (0 : ℝ) (1 / 20) ∧ 0 ≤ P ∧ 0 < Q ∧ 0 < η₀ ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
      (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
    X.time = 0 → X.kernelStart ≤ -2 → Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    let g := fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e
    let w := fun t x => ENNReal.ofReal
      (normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2 *
        Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x))
    let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
    ∀ z : RegularTimeTwoScalarFiber (n := 2) g (y 0) (y 1) w 0
      (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
    let θ := kernelPotential X.data.S.base.metric X.kernel z.time 0 X.data.basepoint
    ∀ (q : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second})
      (η s : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
    η ∈ Ioc (0 : ℝ) η₀ → s ∈ Ioc (0 : ℝ) (1 / 10) →
    X.kernelStart ≤ splittingStart z.time η s →
    splittingStart 0 δ 1 ≤ splittingStart z.time η s →
    z.time + s ^ 2 ≤ splittingEnd 0 δ 1 →
    ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q.1.1 z.time →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart z.time η s)
      z.time q.1.1 →
    0 < B.det →
    IsStrongSplittingMap X.data.S.base.metric X.kernel z.time η s q.1.1
      (splittingLinearAction B (poleShiftedCoordinates y z.time q.1.1)) →
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : X.data.M // y 0 z.time x = z.first} => y 1 z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    ∀ p : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second},
      riemannianEDistOf gFiber q p < ENNReal.ofReal (s / 10) →
      |Real.exp (-θ p.1.1 / 4) - Real.exp (-θ q.1.1 / 4)| ≤
        ((Nat.floor (1 / (10 * a)) + 1 : ℕ) : ℝ) *
          RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant *
            (a * s) ^ (1 / 2 : ℝ) *
              (P ^ 2 * Q * ((1 / 256 : ℝ) * (2 / B.det) *
                (((2 * (C + 1) + 2 : ℝ≥0) : ℝ)))) ^ (1 / 4 : ℝ) := by
  obtain ⟨a, P, Q, ha, hP, hQ, η₀, hη₀, hC⟩ := hChart A
  refine ⟨a, P, Q, η₀, ha, hP, hQ, hη₀, ?_⟩
  intro X e δ y htime hstart hJ hy g w C z θ q η s B hη hs hk h1 h2 hR hN hB hBy
  have hcover := hC E hdim X e δ y w _ htime hJ hy z q η s B hη hs hk h1 h2 hR hN hB hBy
  have hosc := X.selected_fiber_potential_oscillation_le e htime hstart (y 0) (y 1) z
  exact hosc.of_chartCover q ha.1 hs.1 hP hQ (by positivity) hcover

end RicciFlow.Bamler.Structure
