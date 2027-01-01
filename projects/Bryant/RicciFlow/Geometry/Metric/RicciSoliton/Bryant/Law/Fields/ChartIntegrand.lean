/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartOperator
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.CurvatureContractions

/-! # The transposed connection system at a point of an orthonormal patch -/

noncomputable section
open Bundle Manifold Set Filter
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

/-- Removing the weight from the leading term before applying the chart
Laplacian formula preserves the ordinary metric principal coefficient. -/
def chartTestFrame (Y : Vec) : Vec :=
  smoothSmul (fun x => Real.exp (q x)) (Real.contDiff_exp.contMDiff.comp q.contMDiff) Y

/-- The principal, first and zeroth terms of a scalar tested component, including
the Riemannian and drift weights. -/
theorem componentChart_paired_test (p : M) (X : ι → Vec) (Y Z : Vec)
    {ψ : V₄ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ componentChartTarget p) {z : V₄} (hz : z ∈ componentChartTarget p)
    (hX : ∀ i, X i (componentChartInverse p z) =
      chartBasisVecFiber (I := I₄) p i (componentChartInverse p z)) :
    let s := componentChartTest p hψ hc hs
    let x := componentChartInverse p z
    let A := fun y i j => weightedInvGramOnEuclid g p i j y
    densityOnEuclid g p z * (Real.exp (-q x) *
      g.inner x (Y x) (weightedVectorLaplacian g q (smoothSmul s s.contMDiff Z) x)) =
        Real.exp (-q x) * g.inner x (Y x) (Z x) *
          (∑ i, componentPartial i (componentTestFlux A ψ i) z) +
        (∑ j, chartFirstCoeff g q p X Z Y j z * componentPartial j ψ z) +
        chartZerothCoeff g q p Z Y z * ψ z := by
  let x := componentChartInverse p z
  let s := componentChartTest p hψ hc hs
  let d := densityOnEuclid g p z
  let h := fun i => g.inner x (Y x) (chartTestFirstField g q (X i) Z x)
  have hswap :
      (∑ i, (∑ j, invGramOnEuclid g p i j z * componentPartial j ψ z) * h i) =
        ∑ j, (∑ i, invGramOnEuclid g p i j z * h i) * componentPartial j ψ z := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => by ring
  change d * (Real.exp (-q x) * g.inner x (Y x) _) = _
  rw [weightedVectorLaplacian_componentChartTest g q p X Z hψ hc hs hz hX]
  simp only [map_add, map_smul, smul_eq_mul, map_sum]
  change d * (Real.exp (-q x) * (ΔG g s x * g.inner x (Y x) (Z x) +
    (∑ i, (∑ j, invGramOnEuclid g p i j z * componentPartial j ψ z) * h i) +
    ψ z * g.inner x (Y x) (weightedVectorLaplacian g q Z x))) = _
  rw [hswap, ← componentChartTest_laplacian p hψ hc hs g hz]
  simp only [chartFirstCoeff, chartZerothCoeff, weightedVectorLaplacianSection_apply,
    vectorPairing, ← mul_assoc]
  change d * Real.exp (-q x) * (_ + (∑ j, _) + _) =
    (Real.exp (-q x) * g.inner x (Y x) (Z x) * d) * ΔG g s x +
    (∑ j, (d * Real.exp (-q x) * (∑ i, invGramOnEuclid g p i j z * h i)) *
      componentPartial j ψ z) +
    d * Real.exp (-q x) * g.inner x (Y x) (weightedVectorLaplacian g q Z x) * ψ z
  simp_rw [mul_assoc (d * Real.exp (-q x)) _ _, ← Finset.mul_sum]
  ring

/-- In a local orthonormal frame the principal term is diagonal. All
coefficients of the lower-order couplings have already been realized as smooth functions. -/
theorem componentChart_transposed_test (p : M) (X Y : ι → Vec) (t : ι)
    {ψ : V₄ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ componentChartTarget p) {z : V₄} (hz : z ∈ componentChartTarget p)
    (hX : ∀ i, X i (componentChartInverse p z) =
      chartBasisVecFiber (I := I₄) p i (componentChartInverse p z))
    (B : Module.Basis ι ℝ (TangentSpace I₄ (componentChartInverse p z)))
    (hB : ∀ i, B i = Y i (componentChartInverse p z))
    (ho : ∀ i j, g.inner (componentChartInverse p z) (B i) (B j) = if i = j then 1 else 0)
    (v : TangentSpace I₄ (componentChartInverse p z)) :
    let x := componentChartInverse p z
    let s := componentChartTest p hψ hc hs
    let Z := chartTestFrame q (Y t)
    let A := fun y i j => weightedInvGramOnEuclid g p i j y
    let u := fun i => g.inner x v (Y i x)
    densityOnEuclid g p z * (Real.exp (-q x) *
      g.inner x v (weightedVectorLaplacian g q (smoothSmul s s.contMDiff Z) x)) =
      u t * (∑ i, componentPartial i (componentTestFlux A ψ i) z) +
        ∑ i, u i * ((∑ j, chartFirstCoeff g q p X Z (Y i) j z * componentPartial j ψ z) +
          chartZerothCoeff g q p Z (Y i) z * ψ z) := by
  let x := componentChartInverse p z
  let u := fun i => g.inner x v (Y i x)
  let s := componentChartTest p hψ hc hs
  let Z := chartTestFrame q (Y t)
  let L := weightedVectorLaplacian g q (smoothSmul s s.contMDiff Z) x
  let A := fun y i j => weightedInvGramOnEuclid g p i j y
  let P := ∑ i, componentPartial i (componentTestFlux A ψ i) z
  let low := fun i => (∑ j, chartFirstCoeff g q p X Z (Y i) j z * componentPartial j ψ z) +
    chartZerothCoeff g q p Z (Y i) z * ψ z
  have hd (i) : Real.exp (-q x) * g.inner x (Y i x) (Z x) = if i = t then 1 else 0 := by
    change Real.exp (-q x) * g.inner x (Y i x) (Real.exp (q x) • Y t x) = _
    rw [map_smul, smul_eq_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul, ← hB i, ← hB t, ho]
  have he : v = ∑ i, u i • Y i x := by
    simpa only [hB, u, x] using tangent_eq_sum_orthonormal g x B ho v
  have htest (i) : densityOnEuclid g p z * (Real.exp (-q x) * g.inner x (Y i x) L) =
      (if i = t then 1 else 0) * P + low i := by
    have h := componentChart_paired_test g q p X (Y i) Z hψ hc hs hz hX
    rw [← hd]
    exact h.trans (add_assoc _ _ _)
  change densityOnEuclid g p z * (Real.exp (-q x) * g.inner x v L) =
    u t * P + ∑ i, u i * low i
  conv_lhs => rw [he, map_sum, sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  calc ∑ i, densityOnEuclid g p z * (Real.exp (-q x) * (u i * g.inner x (Y i x) L)) =
        ∑ i, u i * ((if i = t then 1 else 0) * P + low i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← htest]
          ring
       _ = _ := by
         simp only [mul_add, Finset.sum_add_distrib, mul_ite, ite_mul, one_mul, zero_mul,
           mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end BryantBlueprint
