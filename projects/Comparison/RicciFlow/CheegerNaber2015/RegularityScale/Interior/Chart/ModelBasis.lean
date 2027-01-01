/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.FirstJet
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.CurvatureJet

/-!
# Fixed model basis and inverse metric estimates

The pinned tensor-coordinate formulas choose a finite basis of the model
space. Its norm and dual norm enter constants depending only on the dimension.
-/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry Geometry.Operator Tensor.Coordinates Tensor0SBundle

abbrev modelBasis (n : ℕ) := chartModelBasis (Coordinates n)
abbrev ModelIndex (n : ℕ) := Fin (Module.finrank ℝ (Coordinates n))

def modelBasisBound (n : ℕ) : ℝ :=
  1 + ∑ i : ModelIndex n, (‖modelBasis n i‖ + ‖((modelBasis n).coord i).toContinuousLinearMap‖)

theorem modelBasisBound_pos (n : ℕ) : 0 < modelBasisBound n := by
  unfold modelBasisBound
  positivity

theorem modelBasis_norm_bounds {n : ℕ} (i : ModelIndex n) :
    ‖modelBasis n i‖ ≤ modelBasisBound n ∧
    ‖((modelBasis n).coord i).toContinuousLinearMap‖ ≤ modelBasisBound n := by
  have hi := Finset.single_le_sum (fun j _ => add_nonneg (norm_nonneg (modelBasis n j))
    (norm_nonneg ((modelBasis n).coord j).toContinuousLinearMap)) (Finset.mem_univ i)
  dsimp only [modelBasisBound]
  constructor <;> linarith [norm_nonneg (modelBasis n i),
    norm_nonneg ((modelBasis n).coord i).toContinuousLinearMap]

variable {n : ℕ}

theorem chartBasisVecFiber_coordinateBall (r : ℝ) (a z : coordinateBall n r) (i : ModelIndex n) :
    chartBasisVecFiber (I := 𝓡 n) a i z = modelBasis n i := by
  unfold chartBasisVecFiber
  rw [symmL_opens_model]
  rfl

theorem centeredChartTangentBasis_coordinateBall (r : ℝ) (a : coordinateBall n r)
    (i : ModelIndex n) : centeredChartTangentBasis (I := 𝓡 n) a i = modelBasis n i := by
  rw [← chartBasisVecFiber_coordinateBall r a a i]
  let t := trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) a
  exact congrFun (t.symm_continuousLinearEquivAt_eq (FiberBundle.mem_baseSet_trivializationAt' a))
    (modelBasis n i)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

theorem IsChart.chartGramOnE_eqOn (h : IsChart g o r φ) (a : coordinateBall n r)
    (i j : ModelIndex n) : EqOn (chartGramOnE h.coordinateMetric a i j)
      (fun z => pullbackMetricCoefficients g φ z (modelBasis n i) (modelBasis n j))
      (Metric.ball 0 r) := by
  intro z hz
  let y : coordinateBall n r := ⟨z, hz⟩
  have he := extChartAt_opens_symm_apply (coordinateBall n r) a y
  change (extChartAt (𝓡 n) a).symm z = y at he
  rw [chartGramOnE_def, he, chartGramMatrix_apply, chartBasisVecFiber_coordinateBall,
    chartBasisVecFiber_coordinateBall, h.coordinateMetric_inner]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem IsChart.chartInvGram_bound (h : IsChart g o r φ) {m L : ℝ}
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L)
    (z : coordinateBall n r) (i j : ModelIndex n) :
    |chartInvGramOnE h.coordinateMetric z i j (z : Coordinates n)| ≤
      (modelBasisBound n) ^ 2 / m ^ 2 := by
  classical
  let A : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ := h.coordinateMetric.inner z
  let b := modelBasis n
  let D := modelBasisBound n
  let K (s t : ModelIndex n) := chartInvGramOnE h.coordinateMetric z s t (z : Coordinates n)
  let v := ∑ s : ModelIndex n, K i s • b s
  have hcoord (t : ModelIndex n) : b.coord t v = K i t := by
    simp [v, Module.Basis.coord_apply, Finsupp.single_apply]
  have hrow (t : ModelIndex n) : A v (b t) = if i = t then 1 else 0 := by
    have hh := (chartInvGramOnE_metricInverseInBasis h.coordinateMetric z i t).1
    simp only [centeredChartTangentBasis_coordinateBall] at hh
    dsimp only [v]
    rw [map_sum, sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact hh
  have hmetric : A v v = b.coord i v := by
    conv_lhs => arg 2; rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, hrow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Module.Basis.coord_apply]
  have hdual (s : ModelIndex n) : |b.coord s v| ≤ D * ‖v‖ := by
    exact (((b.coord s).toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (modelBasis_norm_bounds s).2 (norm_nonneg v)))
  have hdist : m ^ 2 * ‖v‖ ^ 2 ≤ D * ‖v‖ := by
    have hh := he.lower (z : Coordinates n) z.property v
    rw [← h.coordinateMetric_inner] at hh
    change _ ≤ A v v at hh
    rw [hmetric] at hh
    exact hh.trans ((le_abs_self _).trans (hdual i))
  have hv : ‖v‖ ≤ D / m ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos he.lower_pos)).mpr
    by_cases hv : ‖v‖ = 0
    · rw [hv, zero_mul]; exact (modelBasisBound_pos n).le
    · apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv))).mp
      calc
        ‖v‖ * m ^ 2 * ‖v‖ = m ^ 2 * ‖v‖ ^ 2 := by ring
        _ ≤ _ := hdist
  change |K i j| ≤ D ^ 2 / m ^ 2
  rw [← hcoord j]
  exact (hdual j).trans ((mul_le_mul_of_nonneg_left hv (modelBasisBound_pos n).le).trans_eq
    (by ring))

end DifferentialGeometry.HarmonicRadius
