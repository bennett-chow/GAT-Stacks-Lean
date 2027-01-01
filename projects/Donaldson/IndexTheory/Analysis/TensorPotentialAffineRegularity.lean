import IndexTheory.Analysis.HomTensorL2Action
import IndexTheory.Analysis.TensorAllOrderSmoothRealization
import IndexTheory.Analysis.TensorResolventSobolev

/-! # Smooth realization of affine tensor resolvent solutions

The same completed solution gains two Sobolev orders at every step. Smoothness
is obtained from actual all-order realization, not from finite spectral support.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (s : ℕ)

private theorem realization_of_coeff {σ : ℝ} (hσ : 0 ≤ σ)
    (v : TensorHs g 0 s σ) (u : TensorL2 0 s g)
    (h : ∀ i, v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 s) u i) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 s) hσ v = u := by
  apply (tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g 0 s)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ hσ v) i = _
  rw [tensorHsToL2_tensorL2Coeff]
  exact h i

private theorem affine_even_sobolev
    (Q : HomTensorRSField (E := E) (M := M) 0 s s I)
    (u : TensorL2 0 s g) (F : SmoothCcTensor g 0 s) (a : ℝ)
    (hu : u = tensorResolventL2 g 0 s
      ((F : TensorL2 0 s g) + a • u - homTensorRSFieldL2 g s s Q u)) (k : ℕ) :
    ∃ v : TensorHs g 0 s ((2 * k : ℕ) : ℝ), ∀ i,
      v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 s) u i := by
  let hc := tensorResolventL2_isCompactOperator g 0 s
  induction k with
  | zero =>
    have hzero : ((2 * 0 : ℕ) : ℝ) = 0 := by norm_num
    rw [hzero]
    refine ⟨(tensorHsZeroEquivL2 hc).symm u, ?_⟩
    exact tensorHsZeroEquivL2_symm_coeff hc u
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    have hvL : tensorHsToL2 hc (by positivity) v = u :=
      realization_of_coeff g s (by positivity) v u hv
    let z : TensorHs g 0 s ((2 * k : ℕ) : ℝ) :=
      ccTensorToHs g s ((2 * k : ℕ) : ℝ) F + a • v -
        homTensorRSFieldHs g s s (2 * k) Q v
    have hQL := congrArg (fun L => L v) (homTensorRSFieldHs_toL2 g s s (2 * k) Q)
    simp only [ContinuousLinearMap.comp_apply] at hQL
    have hzL : tensorHsToL2 hc (by positivity) z =
        (F : TensorL2 0 s g) + a • u - homTensorRSFieldL2 g s s Q u := by
      simp only [z, map_sub, map_add, map_smul, tensorHsToL2_ccTensorToHs,
        SmoothCcTensor.toL2_apply]
      rw [hQL, hvL]
    have horder : ((2 * (k + 1) : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    rw [horder]
    refine ⟨tensorHsEquivOfFractionalPower _ _ z, ?_⟩
    have hLift := tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 s
      (by positivity : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ)) z
    rw [hzL, ← hu] at hLift
    intro i
    have hcoeff := congrArg (fun T => tensorL2Coeff hc T i) hLift
    rw [tensorHsToL2_tensorL2Coeff] at hcoeff
    exact hcoeff

/-- Every affine weak solution for a smooth tensor potential has a smooth
representative realizing that same L² solution. No symmetry of the potential
and no orientation or curvature hypothesis is needed for regularity. -/
theorem exists_smooth_tensor_of_affine_potential_resolvent
    (Q : HomTensorRSField (E := E) (M := M) 0 s s I)
    (u : TensorL2 0 s g) (F : SmoothCcTensor g 0 s) (a : ℝ)
    (hu : u = tensorResolventL2 g 0 s
      ((F : TensorL2 0 s g) + a • u - homTensorRSFieldL2 g s s Q u)) :
    ∃ T : SmoothCcTensor g 0 s, (T : TensorL2 0 s g) = u := by
  apply exists_smooth_tensor_of_forall_sobolev g s u
  intro n
  obtain ⟨v, hv⟩ := affine_even_sobolev g s Q u F a hu n
  have hn : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨tensorHsInclusion hn v, realization_of_coeff g s (by positivity) _ u ?_⟩
  intro i
  exact hv i

end IndexTheory.Analysis
