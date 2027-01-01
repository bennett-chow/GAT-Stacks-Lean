/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.TestBounds
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.InteriorConvergence
import RicciFlow.CheegerNaber2015.AlmostSplitting.RadialGradient

/-! C¹ convergence of smooth scalar tests from uniform bounds on their intrinsic derivatives. -/
noncomputable section
open Manifold Set Filter Function Metric
open scoped ContDiff Manifold Topology NNReal ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Riemannian
open Tensor0SBundle PoissonHessian
variable {n : ℕ}
local notation "E" => Coordinates n
local notation "Ib" => ModelIndex n

/-- The finite model basis bounds the operator norm of a vector-valued linear map. -/
theorem norm_linear_le_of_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E →L[ℝ] V) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ j, ‖A (modelBasis n j)‖ ≤ C) :
    ‖A‖ ≤ n * modelBasisBound n * C := by
  have hB := (modelBasisBound_pos n).le
  apply A.opNorm_le_bound (by positivity)
  intro x
  have he : A x = ∑ i, ((modelBasis n).repr x i) • A (modelBasis n i) := by
    conv_lhs => rw [← (modelBasis n).sum_repr x]
    simp only [map_sum, map_smul]
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Ib, modelBasisBound n * ‖x‖ * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have h := (((modelBasis n).coord i).toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (modelBasis_norm_bounds i).2 (norm_nonneg x))
      exact mul_le_mul h (hb i) (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))
    _ = _ := by simp [ModelIndex, Coordinates]; ring

theorem norm_bilinear_le_of_entries (A : MetricCoefficients n) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i j, |A (modelBasis n i) (modelBasis n j)| ≤ C) :
    ‖A‖ ≤ (n * modelBasisBound n)^2 * C := by
  have hpos := (modelBasisBound_pos n).le
  apply (norm_linear_le_of_basis A (C := n * modelBasisBound n * C) (by positivity)
    (fun i => norm_linear_le_of_basis _ hC (hb i))).trans_eq
  ring

/-- Bounds for the model test, before any choice of approximating manifold. -/
theorem exists_test_jet_bounds {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {K : Set E} (hK : IsCompact K) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ z ∈ K, ‖fderiv ℝ u z‖ ≤ A) ∧
      ∀ z ∈ K, ∑ i : Ib, ∑ j : Ib, |secondEntry u i j z| ≤ B := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hu.continuous_fderiv (by simp)).continuousOn
  have hc (i j : Ib) : Continuous (secondEntry u i j) :=
    continuousOn_univ.mp (continuousOn_secondEntry isOpen_univ hu.contDiffOn i j)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun z =>
    ∑ i : Ib, ∑ j : Ib, |secondEntry u i j z|) (by fun_prop)
  refine ⟨max A 0, max B 0, le_max_right .., le_max_right ..,
    fun z hz => (hA z hz).trans (le_max_left ..), fun z hz => ?_⟩
  exact (le_abs_self _).trans ((hB z hz).trans (le_max_left ..))

/-- A global intrinsic gradient bound controls distances through the full original manifold. -/
theorem dist_sub_le_of_global_gradient [NeZero (Module.finrank ℝ E)] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, Real.sqrt (normGradSqFun g f x) ≤ C) (x y : M) :
    dist (f y) (f x) ≤ C * (riemannianEDistOf g x y).toReal := by
  let R := (riemannianEDistOf g x y).toReal + 1
  have hy : y ∈ riemannianBallOf g x R :=
    (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g x y)).mpr (by dsimp [R]; linarith)
  rw [Real.dist_eq, mul_comm]
  exact abs_sub_le_radial_dist_mul_of_gradient_bound g hg x hC
    (hf.of_le (by simp)).contMDiffOn (fun z _ => hb z) hy

end DifferentialGeometry.HarmonicRadius
