/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.VectorProduct
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestLaplacian

/-! # Lower-order coefficients of the drift connection Laplacian in a chart -/

noncomputable section
open Bundle Set Manifold Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DifferentialGeometry.Tensor.Coordinates

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M]
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "V₄" => EuclideanSpace ℝ ι
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
variable (g : SmoothRiemannianMetric I₄ M) (q : C^∞⟮I₄, M; ℝ⟯)

/-- The first-order frame and drift contribution in a chart direction. -/
def chartTestFirstField (X Z : Vec) : Vec :=
  (2 : ℝ) • smoothNablaAlong g X Z -
    smoothSmul (vectorPairing g (gradG g q) X) (vectorPairing g (gradG g q) X).contMDiff Z

/-- The same scalar second-order principal part acts on every field component. -/
theorem weightedVectorLaplacian_componentChartTest (p : M) (X : ι → Vec) (Z : Vec)
    {ψ : V₄ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ componentChartTarget p) {z : V₄} (hz : z ∈ componentChartTarget p)
    (hX : ∀ i, X i (componentChartInverse p z) =
      chartBasisVecFiber (I := I₄) p i (componentChartInverse p z)) :
    let s := componentChartTest p hψ hc hs
    let x := componentChartInverse p z
    weightedVectorLaplacian g q (smoothSmul s s.contMDiff Z) x =
      ΔG g s x • Z x + ∑ i, (∑ j, invGramOnEuclid g p i j z * componentPartial j ψ z) •
        chartTestFirstField g q (X i) Z x + ψ z • weightedVectorLaplacian g q Z x := by
  let x := componentChartInverse p z
  let s := componentChartTest p hψ hc hs
  let c := fun i => ∑ j, invGramOnEuclid g p i j z * componentPartial j ψ z
  have hgrad : gradFun g s x = ∑ i, c i • X i x := by
    simpa only [c, s, x, hX] using componentChartTest_gradient p hψ hc hs g hz
  change weightedVectorLaplacian g q (smoothSmul s s.contMDiff Z) x = _
  rw [weightedVectorLaplacian_smoothSmul, weightedLaplacian_apply, hgrad,
    show s x = ψ z from componentChartTest_apply p hψ hc hs hz]
  rw [map_sum, map_sum, Finset.smul_sum, sub_smul, Finset.sum_smul]
  simp only [map_smul, smul_eq_mul, smul_smul]
  apply congrArg (fun v => v + ψ z • weightedVectorLaplacian g q Z x)
  change (ΔG g s x • Z x - ∑ i, (c i * g.inner x (gradFun g q x) (X i x)) • Z x) +
    (∑ i, (2 * c i) • (LeviCivita g) Z x (X i x)) =
      ΔG g s x • Z x + ∑ i, c i •
        ((2 : ℝ) • (LeviCivita g) Z x (X i x) - g.inner x (gradFun g q x) (X i x) • Z x)
  simp_rw [smul_sub, smul_smul, Finset.sum_sub_distrib, mul_comm (c _) 2]
  abel

/-- The coefficient of the first derivative in direction `j` in a tangent-frame test. -/
def chartFirstCoeff (p : M) (X : ι → Vec) (Z Y : Vec) (j : ι) (z : V₄) : ℝ :=
  let x := componentChartInverse p z
  densityOnEuclid g p z * Real.exp (-q x) *
    ∑ i, invGramOnEuclid g p i j z * vectorPairing g Y (chartTestFirstField g q (X i) Z) x

/-- The zeroth-order coefficient in a tangent-frame test. -/
def chartZerothCoeff (p : M) (Z Y : Vec) (z : V₄) : ℝ :=
  let x := componentChartInverse p z
  densityOnEuclid g p z * Real.exp (-q x) *
    vectorPairing g Y (weightedVectorLaplacianSection g q Z) x

theorem chartFirstCoeff_contDiffOn (p : M) (X : ι → Vec) (Z Y : Vec) (j : ι) :
    ContDiffOn ℝ ∞ (chartFirstCoeff g q p X Z Y j) (componentChartTarget p) := by
  apply ((densityOnEuclid_contDiffOn g p).mul (componentChart_contDiffOn p q).neg.exp).mul
  apply ContDiffOn.sum
  intro i _
  exact (invGramOnEuclid_contDiffOn g p i j).mul (componentChart_contDiffOn p _)

theorem chartZerothCoeff_contDiffOn (p : M) (Z Y : Vec) :
    ContDiffOn ℝ ∞ (chartZerothCoeff g q p Z Y) (componentChartTarget p) :=
  ((densityOnEuclid_contDiffOn g p).mul (componentChart_contDiffOn p q).neg.exp).mul
    (componentChart_contDiffOn p _)

end BryantBlueprint
