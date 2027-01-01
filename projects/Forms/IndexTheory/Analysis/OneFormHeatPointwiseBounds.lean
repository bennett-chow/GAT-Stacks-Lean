import IndexTheory.Analysis.OneFormHeatKernel
import IndexTheory.Analysis.TensorResolventH2
import IndexTheory.Analysis.TensorResolventSobolev
import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Sobolev and pointwise small-time bounds for the one-form heat flow

One-form (`k = 1`) ports of `TwoFormCurvatureResolventH2`, `TwoFormResolventSobolevPowers`,
`TwoFormHeatSobolevBounds`, `TwoFormHeatSmoothInputBound`, `TwoFormHeatPointwiseBounds`,
`TwoFormHeatInitialConvergence` and `TwoFormHeatInitialJetConvergence` on closed oriented
four-manifolds.
-/

-- ported from TwoFormCurvatureResolventH2

/-! # Spectral H² realization of the weak two-form curvature solution

The full tensor weak equation supplies the adjusted right side for the rough
resolvent. Its spectral H² lift therefore represents the actual alternating L²
solution. Smoothness and chart Sobolev estimates require further regularity.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory
open Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private def curvatureAdjustedRhs (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 1).range →L[ℝ] TensorL2 0 1 g :=
  let U := (tensorL2AlternatingProjection g 1).range.subtypeL.comp
    (oneFormCurvatureShiftedResolvent g)
  (tensorL2AlternatingProjection g 1).range.subtypeL -
    (tensorL2OneFormCurvaturePotential g).comp U -
    ‖alternatingL2OneFormCurvaturePotential g‖ • U

variable [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)

/-- The actual weak curvature solution, lifted to the tensor spectral H² space. -/
def oneFormCurvatureShiftedSolutionH2 :
    (tensorL2AlternatingProjection g 1).range →L[ℝ] TensorHs g 0 1 2 :=
  (tensorResolventToH2 g 0 1).comp (curvatureAdjustedRhs g)

/-- The spectral H² solution represents exactly the actual alternating L² solution. -/
theorem oneFormCurvatureShiftedSolutionH2_toL2_apply
    (f : (tensorL2AlternatingProjection g 1).range) :
    tensorHsToL2
        (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g 0 1)
        (by norm_num : (0 : ℝ) ≤ 2) (oneFormCurvatureShiftedSolutionH2 g f) =
      (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g) := by
  rw [oneFormCurvatureShiftedSolutionH2, ContinuousLinearMap.comp_apply,
    tensorResolventToH2_toL2_apply]
  have h := congrArg (TensorH1ComplToTensorL2 g 0 1)
    (oneFormCurvatureShiftedSolution_eq_tensorResolvent g f)
  exact h.symm

/-- The spectral and alternating realizations commute with their L² inclusions. -/
theorem oneFormCurvatureShiftedSolutionH2_toL2 :
    (tensorHsToL2
        (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g 0 1)
        (by norm_num : (0 : ℝ) ≤ 2)).comp (oneFormCurvatureShiftedSolutionH2 g) =
      (tensorL2AlternatingProjection g 1).range.subtypeL.comp
        (oneFormCurvatureShiftedResolvent g) := by
  ext f
  exact oneFormCurvatureShiftedSolutionH2_toL2_apply g f

end IndexTheory

-- ported from TwoFormResolventSobolevPowers

/-! # Finite-order regularity of actual two-form resolvent powers -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory
open Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

private theorem inclusion_toL2 {σ τ : ℝ} (hστ : σ ≤ τ) (hσ : 0 ≤ σ)
    (v : TensorHs g 0 1 τ) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1) hσ
      (tensorHsInclusion hστ v) =
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1) (hσ.trans hστ) v := by
  apply (tensorResolventHilbertEigenbasisSigma
    (tensorResolventL2_isCompactOperator g 0 1)).repr.injective
  ext i
  change tensorL2Coeff _ _ i = tensorL2Coeff _ _ i
  simp only [tensorHsToL2_tensorL2Coeff]
  rfl

/-- The actual shifted curvature resolvent gains two Sobolev orders from
any even-order Sobolev input, retaining its original alternating L² value. -/
theorem exists_oneFormCurvatureShiftedResolvent_sobolev (n : ℕ)
    (f : (tensorL2AlternatingProjection g 1).range)
    (v : TensorHs g 0 1 ((2 * n : ℕ) : ℝ))
    (hv : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
      (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) v = (f : TensorL2 0 1 g)) :
    ∃ u : TensorHs g 0 1 (((2 * n : ℕ) : ℝ) + 2),
      tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
        (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) + 2) u =
          (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g) := by
  induction n with
  | zero =>
    have hz : (((2 * 0 : ℕ) : ℝ) + 2) ≤ 2 := by norm_num
    refine ⟨tensorHsInclusion hz (oneFormCurvatureShiftedSolutionH2 g f), ?_⟩
    exact (inclusion_toL2 g hz (by positivity) _).trans
      (oneFormCurvatureShiftedSolutionH2_toL2_apply g f)
  | succ n ih =>
    let σ : ℝ := ((2 * n : ℕ) : ℝ)
    have hs : ((2 * (n + 1) : ℕ) : ℝ) = σ + 2 := by dsimp [σ]; push_cast; ring
    have hn : σ ≤ ((2 * (n + 1) : ℕ) : ℝ) := by rw [hs]; linarith
    let v₀ : TensorHs g 0 1 σ := tensorHsInclusion hn v
    have hv₀ : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
        (by positivity : (0 : ℝ) ≤ σ) v₀ = (f : TensorL2 0 1 g) :=
      (inclusion_toL2 g hn (by positivity) v).trans hv
    obtain ⟨u₀, hu₀⟩ := ih v₀ hv₀
    let u : TensorHs g 0 1 ((2 * (n + 1) : ℕ) : ℝ) := tensorHsInclusion hs.le u₀
    have hu : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
        (by positivity : (0 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ)) u =
      (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g) := by
      exact (inclusion_toL2 g hs.le (by positivity) u₀).trans hu₀
    let z := v - tensorHsOneFormCurvaturePotential g (2 * (n + 1)) u -
      ‖alternatingL2OneFormCurvaturePotential g‖ • u
    refine ⟨tensorHsEquivOfFractionalPower _ _ z, ?_⟩
    rw [tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 1 (by positivity)]
    have hV := congrArg (fun L => L u)
      (tensorHsOneFormCurvaturePotential_toL2 g (2 * (n + 1)))
    simp only [ContinuousLinearMap.comp_apply] at hV
    have hz : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
        (by positivity : (0 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ)) z =
      (f : TensorL2 0 1 g) -
        tensorL2OneFormCurvaturePotential g (oneFormCurvatureShiftedResolvent g f) -
        ‖alternatingL2OneFormCurvaturePotential g‖ •
          (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g) := by
      simp only [z, map_sub, map_smul]
      rw [hV, hv, hu]
    rw [hz]
    exact (congrArg (TensorH1ComplToTensorL2 g 0 1)
      (oneFormCurvatureShiftedSolution_eq_tensorResolvent g f)).symm

private theorem exists_power_sobolev (n : ℕ)
    (f : (tensorL2AlternatingProjection g 1).range) :
    ∃ u : TensorHs g 0 1 ((2 * n : ℕ) : ℝ),
      tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
        (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) u =
          ((oneFormCurvatureShiftedResolvent g ^ n) f : TensorL2 0 1 g) := by
  induction n with
  | zero =>
    have hz : ((2 * 0 : ℕ) : ℝ) ≤ 0 := by norm_num
    let u := (tensorHsZeroEquivL2 (tensorResolventL2_isCompactOperator g 0 1)).symm
      (f : TensorL2 0 1 g)
    refine ⟨tensorHsInclusion hz u, ?_⟩
    rw [inclusion_toL2]
    apply (tensorResolventHilbertEigenbasisSigma
      (tensorResolventL2_isCompactOperator g 0 1)).repr.injective
    ext i
    change tensorL2Coeff _ _ i = tensorL2Coeff _ _ i
    rw [tensorHsToL2_tensorL2Coeff, tensorHsZeroEquivL2_symm_coeff]
    rfl
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨u, hu⟩ := exists_oneFormCurvatureShiftedResolvent_sobolev g n _ v hv
    have hn : ((2 * (n + 1) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) + 2 := by push_cast; ring
    refine ⟨tensorHsInclusion hn.le u, ?_⟩
    exact (inclusion_toL2 g hn.le (by positivity) u).trans
      (by simpa only [pow_succ', mul_apply_eq_comp] using hu)

private def powerSobolevLinear (n : ℕ) :
    (tensorL2AlternatingProjection g 1).range →ₗ[ℝ] TensorHs g 0 1 ((2 * n : ℕ) : ℝ) :=
  let J := tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
    (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))
  let L := (tensorL2AlternatingProjection g 1).range.subtypeL.comp
    (oneFormCurvatureShiftedResolvent g ^ n)
  (LinearEquiv.ofInjective J.toLinearMap (tensorHsToL2_injective (by positivity))).symm.toLinearMap.comp
    (L.toLinearMap.codRestrict J.range (exists_power_sobolev g n))

private theorem powerSobolevLinear_toL2 (n : ℕ)
    (f : (tensorL2AlternatingProjection g 1).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
      (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) (powerSobolevLinear g n f) =
        ((oneFormCurvatureShiftedResolvent g ^ n) f : TensorL2 0 1 g) := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective
      (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
        (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))).toLinearMap
      (tensorHsToL2_injective (by positivity))).apply_symm_apply
        ⟨_, exists_power_sobolev g n f⟩)

private theorem powerSobolevLinear_continuous (n : ℕ) :
    Continuous (powerSobolevLinear g n) := by
  let J := tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
    (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))
  let L := (tensorL2AlternatingProjection g 1).range.subtypeL.comp
    (oneFormCurvatureShiftedResolvent g ^ n)
  apply (powerSobolevLinear g n).continuous_of_seq_closed_graph
  intro u x y hux huy
  apply tensorHsToL2_injective (by positivity)
  have hy := (J.continuous.tendsto y).comp huy
  have hx := (L.continuous.tendsto x).comp hux
  have hy' : Filter.Tendsto (fun k => L (u k)) Filter.atTop (nhds (J y)) := by
    change Filter.Tendsto (fun k => J (powerSobolevLinear g n (u k)))
      Filter.atTop (nhds (J y)) at hy
    simp only [J, powerSobolevLinear_toL2] at hy
    exact hy
  exact (tendsto_nhds_unique hy' hx).trans (powerSobolevLinear_toL2 g n x).symm

/-- The n-th power of the actual shifted curvature resolvent, as a bounded
map into tensor Sobolev order 2n. -/
def oneFormCurvatureShiftedResolventPowerHs (n : ℕ) :
    (tensorL2AlternatingProjection g 1).range →L[ℝ] TensorHs g 0 1 ((2 * n : ℕ) : ℝ) :=
  ⟨powerSobolevLinear g n, powerSobolevLinear_continuous g n⟩

/-- The Sobolev lift preserves exactly the original completed resolvent power. -/
theorem oneFormCurvatureShiftedResolventPowerHs_toL2 (n : ℕ)
    (f : (tensorL2AlternatingProjection g 1).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
      (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))
        (oneFormCurvatureShiftedResolventPowerHs g n f) =
      ((oneFormCurvatureShiftedResolvent g ^ n) f : TensorL2 0 1 g) :=
  powerSobolevLinear_toL2 g n f

/-- Sobolev realization and the original completed resolvent powers form the
canonical commuting square of bounded linear maps. -/
theorem oneFormCurvatureShiftedResolventPowerHs_toL2_comp (n : ℕ) :
    (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
      (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))).comp
        (oneFormCurvatureShiftedResolventPowerHs g n) =
      (tensorL2AlternatingProjection g 1).range.subtypeL.comp
        (oneFormCurvatureShiftedResolvent g ^ n) := by
  ext f
  exact oneFormCurvatureShiftedResolventPowerHs_toL2 g n f

end IndexTheory

-- ported from TwoFormHeatSobolevBounds

/-! # Quantitative small-time Sobolev bounds for the actual two-form heat flow -/
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory
open Analysis
private theorem semigroup_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : BoundedC0Semigroup X) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    S s ^ n = S (n * s) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, S.apply_zero]
    rfl
  | succ n ih =>
    rw [pow_succ', ih]
    have he : ((n + 1 : ℕ) : ℝ) * s = s + n * s := by push_cast; ring
    rw [he, S.apply_add s (n * s) hs (mul_nonneg (Nat.cast_nonneg n) hs)]
    rfl

private theorem diagonal_sub_repr {ι X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ι ℝ X)
    (S D : X →L[ℝ] X) (r : ι → ℝ) (c t : ℝ)
    (hS : ∀ f i, b.repr (S f) i = Real.exp (-(r i - c) * t) * b.repr f i)
    (hD : ∀ f i, b.repr (D f) i = (-(r i - c) * Real.exp (-(r i - c) * t)) * b.repr f i)
    (f : X) (i : ι) :
    b.repr ((c • S - D) f) i = r i * Real.exp (-(r i - c) * t) * b.repr f i := by
  change b.repr (c • S f - D f) i = _
  simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hS, hD]
  ring

private theorem diagonal_product {ι X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ι ℝ X)
    (R B S : X →L[ℝ] X) (r w : ι → ℝ)
    (hR : ∀ f i, b.repr (R f) i = r i * b.repr f i)
    (hB : ∀ f i, b.repr (B f) i = (r i)⁻¹ * w i * b.repr f i)
    (hS : ∀ f i, b.repr (S f) i = w i * b.repr f i)
    (hr : ∀ i, r i ≠ 0) : R * B = S := by
  ext f
  apply b.repr.injective
  ext i
  change b.repr (R (B f)) i = b.repr (S f) i
  rw [hR, hB, hS, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hr i), one_mul]

private theorem shifted_derivative_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S D : X →L[ℝ] X) (c d : ℝ) (hc : 0 ≤ c)
    (hS : ‖S‖ ≤ 1) (hD : ‖D‖ ≤ d) : ‖c • S - D‖ ≤ c + d := by
  calc
    _ ≤ ‖c • S‖ + ‖D‖ := norm_sub_le _ _
    _ = c * ‖S‖ + ‖D‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
    _ ≤ c * 1 + d := add_le_add (mul_le_mul_of_nonneg_left hS hc) hD
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private def inverseHeatFactor (s : ℝ) (hs : 0 < s) :
    (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (tensorL2AlternatingProjection g 1).range :=
  (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • oneFormHeatSemigroup g o s -
    oneFormHeatSemigroupDeriv g o s hs

private theorem inverseHeatFactor_repr (s : ℝ) (hs : 0 < s)
    (f : (tensorL2AlternatingProjection g 1).range)
    (i : Σ μ : Module.End.Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (Module.End.eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (oneFormCurvatureShiftedResolventEigenbasis g).repr (inverseHeatFactor g o s hs f) i =
      (i.1 : ℝ)⁻¹ * Real.exp
        (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * s) *
        (oneFormCurvatureShiftedResolventEigenbasis g).repr f i := by
  exact diagonal_sub_repr (oneFormCurvatureShiftedResolventEigenbasis g)
    (oneFormHeatSemigroup g o s) (oneFormHeatSemigroupDeriv g o s hs)
    (fun j => (j.1 : ℝ)⁻¹) (‖alternatingL2OneFormCurvaturePotential g‖ + 1) s
    (oneFormHeatSemigroup_repr_apply g o hs.le)
    (abstractSpectralSemigroupDeriv_repr_apply
      (oneFormCurvatureShiftedResolventEigenbasis g)
      (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))
      (fun j => oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o j.1.property)
      hs) f i

private theorem resolvent_mul_inverseHeatFactor (s : ℝ) (hs : 0 < s) :
    oneFormCurvatureShiftedResolvent g * inverseHeatFactor g o s hs =
      oneFormHeatSemigroup g o s := by
  exact diagonal_product (oneFormCurvatureShiftedResolventEigenbasis g)
    (oneFormCurvatureShiftedResolvent g) (inverseHeatFactor g o s hs)
    (oneFormHeatSemigroup g o s) (fun i => (i.1 : ℝ))
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * s))
    (oneFormCurvatureShiftedResolvent_repr_apply g) (inverseHeatFactor_repr g o s hs)
    (oneFormHeatSemigroup_repr_apply g o hs.le)
    (fun i => ne_of_gt (oneFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))

private theorem resolvent_commute_inverseHeatFactor (s : ℝ) (hs : 0 < s) :
    Commute (oneFormCurvatureShiftedResolvent g) (inverseHeatFactor g o s hs) :=
  (oneFormCurvatureShiftedResolventEigenbasis g).commute_of_repr_apply _ _
    (fun i => (i.1 : ℝ))
    (fun i => (i.1 : ℝ)⁻¹ * Real.exp
      (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * s))
    (oneFormCurvatureShiftedResolvent_repr_apply g) (inverseHeatFactor_repr g o s hs)

private theorem inverseHeatFactor_opNorm_le (s : ℝ) (hs : 0 < s) :
    ‖inverseHeatFactor g o s hs‖ ≤
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) + 1 / s := by
  let : NormedAddCommGroup (TensorL2 0 1 g) := inferInstance
  let : NormedSpace ℝ (TensorL2 0 1 g) := inferInstance
  let : InnerProductSpace ℝ (TensorL2 0 1 g) := inferInstance
  let : NormedAddCommGroup (tensorL2AlternatingProjection g 1).range := inferInstance
  let : InnerProductSpace ℝ (tensorL2AlternatingProjection g 1).range := inferInstance
  have hd : ‖oneFormHeatSemigroupDeriv g o s hs‖ ≤ 1 / (Real.exp 1 * s) :=
    abstractSpectralSemigroupDerivCLM_opNorm_le _ _ s hs
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hd' : ‖oneFormHeatSemigroupDeriv g o s hs‖ ≤ 1 / s :=
    hd.trans (one_div_le_one_div_of_le hs (le_mul_of_one_le_left hs.le he))
  exact shifted_derivative_norm (oneFormHeatSemigroup g o s)
    (oneFormHeatSemigroupDeriv g o s hs) _ _
    (add_nonneg (alternatingL2OneFormCurvaturePotential g).opNorm_nonneg zero_le_one)
    ((oneFormHeatSemigroup g o).opNorm_le_one s hs.le) hd'

private theorem heat_power_factorization (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (oneFormCurvatureShiftedResolvent g ^ n) *
      (inverseHeatFactor g o (t / n) (div_pos ht (by exact_mod_cast hn)) ^ n) =
        oneFormHeatSemigroup g o t := by
  have hs : 0 < t / (n : ℝ) := div_pos ht (by exact_mod_cast hn)
  rw [← (resolvent_commute_inverseHeatFactor g o (t / n) hs).mul_pow,
    resolvent_mul_inverseHeatFactor, semigroup_pow _ hs.le]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

/-- At each finite even Sobolev order, actual heat flow has a uniform
small-time bound with rate t⁻ⁿ. The constants depend on the metric and order,
not on the time or the alternating L² input. -/
theorem exists_oneFormHeatSemigroup_sobolev_bound (n : ℕ) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ f : (tensorL2AlternatingProjection g 1).range,
        ∃ u : TensorHs g 0 1 ((2 * n : ℕ) : ℝ),
          tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
            (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) u =
              (oneFormHeatSemigroup g o t f : TensorL2 0 1 g) ∧
          ‖u‖ ≤ (C / t ^ n) * ‖f‖ := by
  let : NormedAddCommGroup (TensorL2 0 1 g) := inferInstance
  let : NormedSpace ℝ (TensorL2 0 1 g) := inferInstance
  let : InnerProductSpace ℝ (TensorL2 0 1 g) := inferInstance
  let : NormedAddCommGroup (tensorL2AlternatingProjection g 1).range := inferInstance
  let : InnerProductSpace ℝ (tensorL2AlternatingProjection g 1).range := inferInstance
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let A := oneFormCurvatureShiftedResolventPowerHs g n
  let c := ‖alternatingL2OneFormCurvaturePotential g‖ + 1
  by_cases hn : n = 0
  · subst n
    refine ⟨‖A‖, A.opNorm_nonneg, fun t ht _ f => ⟨A (oneFormHeatSemigroup g o t f), ?_, ?_⟩⟩
    · simpa only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using
        oneFormCurvatureShiftedResolventPowerHs_toL2 g 0 (oneFormHeatSemigroup g o t f)
    · simpa only [pow_zero, div_one] using
        (A.le_opNorm (oneFormHeatSemigroup g o t f)).trans
          (mul_le_mul_of_nonneg_left ((oneFormHeatSemigroup g o).norm_apply_le ht.le f) A.opNorm_nonneg)
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    refine ⟨‖A‖ * (c + n) ^ n, by positivity, fun t ht ht1 f => ?_⟩
    have hs : 0 < t / (n : ℝ) := div_pos ht (by exact_mod_cast hnpos)
    let B := inverseHeatFactor g o (t / n) hs
    refine ⟨A ((B ^ n) f), ?_, ?_⟩
    · rw [oneFormCurvatureShiftedResolventPowerHs_toL2]
      exact congrArg (fun L : (tensorL2AlternatingProjection g 1).range →L[ℝ]
        (tensorL2AlternatingProjection g 1).range => (L f : TensorL2 0 1 g))
        (heat_power_factorization g o n hnpos ht)
    · have hB : ‖B‖ ≤ (c + n) / t := by
        apply (inverseHeatFactor_opNorm_le g o (t / n) hs).trans
        have hc : 0 ≤ c := by dsimp [c]; positivity
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        rw [one_div_div]
        apply (le_div_iff₀ ht).mpr
        have hct := mul_le_mul_of_nonneg_left ht1 hc
        field_simp
        nlinarith
      calc
        _ ≤ ‖A‖ * ‖(B ^ n) f‖ := A.le_opNorm _
        _ ≤ ‖A‖ * (‖B ^ n‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left ((B ^ n).le_opNorm f) A.opNorm_nonneg
        _ ≤ ‖A‖ * (‖B‖ ^ n * ‖f‖) := by gcongr; exact norm_pow_le' B hnpos
        _ ≤ ‖A‖ * (((c + n) / t) ^ n * ‖f‖) := by gcongr
        _ = _ := by rw [div_pow]; ring

end IndexTheory

-- ported from TwoFormHeatSmoothInputBound

/-! # Uniform Sobolev control of heat flow from smooth initial forms -/
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory
open Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- Powers of the actual resolvent invert the corresponding shifted Hodge
operator powers on every smooth form. -/
theorem oneFormCurvatureShiftedResolvent_pow_smoothForm (n : ℕ) (α : DifferentialForm I M 1) :
    (oneFormCurvatureShiftedResolvent g ^ n)
      (smoothFormToAlternatingL2 g 1
        (((metricHodgeLaplacianOneForm g o +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ n) α)) =
      smoothFormToAlternatingL2 g 1 α := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ']
    change (oneFormCurvatureShiftedResolvent g ^ n)
      (oneFormCurvatureShiftedResolvent g
        (smoothFormToAlternatingL2 g 1
          (metricHodgeLaplacianOneForm g o
              (((metricHodgeLaplacianOneForm g o +
                (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ n) α) +
            (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
              (((metricHodgeLaplacianOneForm g o +
                (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ n) α)))) = _
    rw [oneFormCurvatureShiftedResolvent_smoothForm]
    exact ih

/-- Every even Sobolev norm of heat flow from a smooth form is uniformly
bounded for all nonnegative times by a fixed shifted Hodge derivative of
that same initial form. There is no singular factor at time zero. -/
theorem exists_oneFormHeatSemigroup_smoothInput_sobolev_bound (n : ℕ) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 ≤ t → ∀ α : DifferentialForm I M 1,
      ∃ u : TensorHs g 0 1 ((2 * n : ℕ) : ℝ),
        tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
          (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) u =
          (oneFormHeatSemigroup g o t (smoothFormToAlternatingL2 g 1 α) : TensorL2 0 1 g) ∧
        ‖u‖ ≤ C * ‖smoothFormToAlternatingL2 g 1
          (((metricHodgeLaplacianOneForm g o +
            (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ n) α)‖ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let A := oneFormCurvatureShiftedResolventPowerHs g n
  refine ⟨‖A‖, A.opNorm_nonneg, fun t ht α => ?_⟩
  let z := smoothFormToAlternatingL2 g 1
    (((metricHodgeLaplacianOneForm g o +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ n) α)
  refine ⟨A (oneFormHeatSemigroup g o t z), ?_, ?_⟩
  · rw [oneFormCurvatureShiftedResolventPowerHs_toL2]
    have hcomm := (oneFormHeatSemigroup_commute_resolvent g o ht).symm.pow_left n
    have he := congrArg (fun L : (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (tensorL2AlternatingProjection g 1).range => L z) hcomm.eq
    change (oneFormCurvatureShiftedResolvent g ^ n) (oneFormHeatSemigroup g o t z) =
      oneFormHeatSemigroup g o t ((oneFormCurvatureShiftedResolvent g ^ n) z) at he
    rw [he, oneFormCurvatureShiftedResolvent_pow_smoothForm]
  · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((oneFormHeatSemigroup g o).norm_apply_le ht z) A.opNorm_nonneg)

end IndexTheory

-- ported from TwoFormHeatPointwiseBounds

/-! # A uniform small-time pointwise bound for two-form heat flow -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory
open Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

include o in
private theorem pointwise_tensor_hs4 [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 1) (x : M),
      riemannianFiberNormSq g 0 1 x (S.toSection x) ≤
        C ^ 2 * ‖ccTensorToHs g 1 4 S‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 1
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g 1 4
  refine ⟨C₀ * C₁, by positivity, fun S x => ?_⟩
  have hp := hpoint S x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj := hjet S
  change (∑ j ∈ Finset.range 5, ‖iteratedCovGrad g 0 1 j S‖) ≤
    C₁ * ‖ccTensorToHs g 1 4 S‖ at hj
  have hj' : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 1 j S‖) ≤
      C₁ * ‖ccTensorToHs g 1 4 S‖ := by
    apply le_trans ?_ hj
    conv_rhs => rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 1 j S‖ ^ 2) ≤
      (C₁ * ‖ccTensorToHs g 1 4 S‖) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj' 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * ‖ccTensorToHs g 1 4 S‖) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

/-- For small positive times, heat flow has a t⁻² pointwise tensor-norm
bound, uniform over the entire manifold and all alternating L² inputs. -/
theorem exists_uniform_oneFormHeat_smallTime_fiberNormSq_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ (f : (tensorL2AlternatingProjection g 1).range) (x : M),
        riemannianFiberNormSq g 0 1 x
          ((smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)).toSection x) ≤
            (C / t ^ 2) ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ := pointwise_tensor_hs4 g o
  obtain ⟨C₁, hC₁, hheat⟩ := exists_oneFormHeatSemigroup_sobolev_bound g o 2
  refine ⟨C₀ * C₁, by positivity, fun t ht ht1 f x => ?_⟩
  obtain ⟨u, hu, hbound⟩ := hheat t ht ht1 f
  let S := smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)
  have hrepr : ccTensorToHs g 1 4 S = u := by
    apply tensorHsToL2_injective (by norm_num : (0 : ℝ) ≤ 4)
    rw [tensorHsToL2_ccTensorToHs, hu]
    exact congrArg Subtype.val (smoothOneFormHeatSemigroup_toL2 g o t ht f)
  have hp := hpoint S x
  rw [hrepr] at hp
  calc
    _ ≤ C₀ ^ 2 * ((C₁ / t ^ 2) * ‖f‖) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (sq_nonneg _))
    _ = _ := by ring

/-- Heat flow from a smooth form has a pointwise bound independent of positive
time, controlled by two powers of the actual shifted Hodge Laplacian of that
same initial form. -/
theorem exists_uniform_oneFormHeat_smoothInput_fiberNormSq_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t)
      (α : DifferentialForm I M 1) (x : M),
      riemannianFiberNormSq g 0 1 x
        ((smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht
          (smoothFormToAlternatingL2 g 1 α))).toSection x) ≤
        C ^ 2 * ‖smoothFormToAlternatingL2 g 1
          (((metricHodgeLaplacianOneForm g o +
            (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) α)‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ := pointwise_tensor_hs4 g o
  obtain ⟨C₁, hC₁, hheat⟩ := exists_oneFormHeatSemigroup_smoothInput_sobolev_bound g o 2
  refine ⟨C₀ * C₁, by positivity, fun t ht α x => ?_⟩
  obtain ⟨u, hu, hbound⟩ := hheat t ht.le α
  let S := smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht
    (smoothFormToAlternatingL2 g 1 α))
  have hrepr : ccTensorToHs g 1 4 S = u := by
    apply tensorHsToL2_injective (by norm_num : (0 : ℝ) ≤ 4)
    rw [tensorHsToL2_ccTensorToHs, hu]
    exact congrArg Subtype.val (smoothOneFormHeatSemigroup_toL2 g o t ht _)
  have hp := hpoint S x
  rw [hrepr] at hp
  exact (hp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (sq_nonneg _))).trans_eq (by ring)

end IndexTheory

-- ported from TwoFormHeatInitialConvergence

/-! # Strong Sobolev initial convergence of the actual two-form heat flow -/
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory
open Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
variable [NeZero (Module.finrank ℝ E)]

private theorem smooth_initial_resolvent_lift (n : ℕ) (α : DifferentialForm I M 1) :
    oneFormCurvatureShiftedResolventPowerHs g n
      (smoothFormToAlternatingL2 g 1
        (((metricHodgeLaplacianOneForm g o +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ n) α)) =
      ccTensorToHs g 1 ((2 * n : ℕ) : ℝ) (smoothFormToTensor g α) := by
  apply tensorHsToL2_injective (by positivity)
  rw [oneFormCurvatureShiftedResolventPowerHs_toL2, tensorHsToL2_ccTensorToHs,
    oneFormCurvatureShiftedResolvent_pow_smoothForm]
  rfl

private theorem smooth_heat_resolvent_lift (n : ℕ) (α : DifferentialForm I M 1)
    (t : ℝ) (ht : 0 < t) :
    oneFormCurvatureShiftedResolventPowerHs g n
      (oneFormHeatSemigroup g o t (smoothFormToAlternatingL2 g 1
        (((metricHodgeLaplacianOneForm g o +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ n) α))) =
      ccTensorToHs g 1 ((2 * n : ℕ) : ℝ)
        (smoothFormToTensor g
          (smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α))) := by
  apply tensorHsToL2_injective (by positivity)
  rw [oneFormCurvatureShiftedResolventPowerHs_toL2, tensorHsToL2_ccTensorToHs]
  let z := smoothFormToAlternatingL2 g 1
    (((metricHodgeLaplacianOneForm g o +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ n) α)
  have hcomm := (oneFormHeatSemigroup_commute_resolvent g o ht.le).symm.pow_left n
  have he := congrArg (fun L : (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (tensorL2AlternatingProjection g 1).range => L z) hcomm.eq
  change (oneFormCurvatureShiftedResolvent g ^ n) (oneFormHeatSemigroup g o t z) =
    oneFormHeatSemigroup g o t ((oneFormCurvatureShiftedResolvent g ^ n) z) at he
  rw [oneFormCurvatureShiftedResolvent_pow_smoothForm] at he
  exact (congrArg Subtype.val he).trans
    (congrArg Subtype.val (smoothOneFormHeatSemigroup_toL2 g o t ht
      (smoothFormToAlternatingL2 g 1 α))).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- Heat flow from a smooth two-form converges to that same form in every
nonnegative even Sobolev order as positive time tends to zero. The extension at
nonpositive times is the initial form and does not change the one-sided limit. -/
theorem tendsto_smoothOneFormHeatSemigroup_toHs_zero (n : ℕ)
    (α : DifferentialForm I M 1) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    Filter.Tendsto (fun t : ℝ => if ht : 0 < t then
        ccTensorToHs g 1 ((2 * n : ℕ) : ℝ)
          (smoothFormToTensor g
            (smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α)))
      else ccTensorToHs g 1 ((2 * n : ℕ) : ℝ) (smoothFormToTensor g α))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ccTensorToHs g 1 ((2 * n : ℕ) : ℝ) (smoothFormToTensor g α))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let z := smoothFormToAlternatingL2 g 1
    (((metricHodgeLaplacianOneForm g o +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ n) α)
  have hS : Filter.Tendsto (fun t => oneFormHeatSemigroup g o t z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
    have h := ((oneFormHeatSemigroup g o).continuousOn_apply z 0 (by simp)).tendsto
    rw [(oneFormHeatSemigroup g o).apply_zero] at h
    exact h.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hA := ((oneFormCurvatureShiftedResolventPowerHs g n).continuous.tendsto z).comp hS
  rw [smooth_initial_resolvent_lift g o n α] at hA
  apply hA.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [dite_eq_left ht']
  exact smooth_heat_resolvent_lift g o n α t ht'

end IndexTheory

-- ported from TwoFormHeatInitialJetConvergence

/-! # Uniform covariant-jet initial convergence of smooth two-form heat flow -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory
open Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
variable [NeZero (Module.finrank ℝ E)]

include o in
private theorem covariant_jet_sobolev_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 1) (x : M),
      riemannianFiberNormSq g 0 (1 + n) x ((iteratedCovGrad g 0 1 n S).toSection x) ≤
        C ^ 2 * ‖ccTensorToHs g 1 ((3 + n : ℕ) : ℝ) S‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (1 + n)
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g (1 + n) 3
  obtain ⟨C₂, hC₂, hgrad⟩ := ccGrad_le g 1 n 3
  refine ⟨C₀ * C₁ * C₂, by positivity, fun S x => ?_⟩
  let D := iteratedCovGrad g 0 1 n S
  have hp := hpoint D x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (1 + n) j D‖) ≤
      C₁ * (C₂ * ‖ccTensorToHs g 1 ((3 + n : ℕ) : ℝ) S‖) :=
    (hjet D).trans (mul_le_mul_of_nonneg_left (hgrad S) hC₁)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (1 + n) j D‖ ^ 2) ≤
      (C₁ * (C₂ * ‖ccTensorToHs g 1 ((3 + n : ℕ) : ℝ) S‖)) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (C₂ * ‖ccTensorToHs g 1 ((3 + n : ℕ) : ℝ) S‖)) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] in
/-- Every covariant derivative of heat flow from a smooth two-form tends
uniformly to the corresponding derivative of that same initial form. This
uses the actual metric norm, uniformly over the entire compact manifold. -/
theorem tendstoUniformly_oneFormHeat_covariantDerivative_zero (n : ℕ)
    (α : DifferentialForm I M 1) :
    TendstoUniformly (fun t : ℝ => fun x : M => if ht : 0 < t then
        riemannianFiberNormSq g 0 (1 + n) x
          ((iteratedCovGrad g 0 1 n (smoothFormToTensor g
            (smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α) - α))).toSection x)
      else 0) (fun _ => 0) (nhdsWithin 0 (Set.Ioi 0)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let σ : ℝ := ((2 * (n + 2) : ℕ) : ℝ)
  let τ : ℝ := ((3 + n : ℕ) : ℝ)
  have hτσ : τ ≤ σ := by dsimp [τ, σ]; exact_mod_cast (by omega : 3 + n ≤ 2 * (n + 2))
  let A : TensorHs g 0 1 σ →L[ℝ] TensorHs g 0 1 τ := tensorHsInclusion hτσ
  let u₀ := ccTensorToHs g 1 σ (smoothFormToTensor g α)
  let u : ℝ → TensorHs g 0 1 σ := fun t => if ht : 0 < t then
    ccTensorToHs g 1 σ (smoothFormToTensor g
      (smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α))) else u₀
  have hu : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u₀) :=
    tendsto_smoothOneFormHeatSemigroup_toHs_zero g o (n + 2) α
  have hdiff : Filter.Tendsto (fun t => A (u t - u₀)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using (A.continuous.tendsto (u₀ - u₀)).comp
      (hu.sub tendsto_const_nhds)
  obtain ⟨C, _, hbound⟩ := covariant_jet_sobolev_bound g o n
  have hmajor : Filter.Tendsto (fun t => C ^ 2 * ‖A (u t - u₀)‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (hdiff.norm.pow 2).const_mul (C ^ 2)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hmajor.eventually (eventually_lt_nhds hε), self_mem_nhdsWithin] with t ht hpos
  have hpos' : 0 < t := hpos
  intro x
  rw [dite_eq_left hpos', dist_zero_left, Real.norm_eq_abs,
    abs_of_nonneg (riemannianFiberNormSq_nonneg g 0 (1 + n) x _)]
  have he : A (u t - u₀) = ccTensorToHs g 1 τ (smoothFormToTensor g
      (smoothOneFormHeatSemigroup g o t hpos' (smoothFormToAlternatingL2 g 1 α) - α)) := by
    rw [map_sub]
    dsimp only [A, u, u₀]
    rw [dite_eq_left hpos', tensorHsInclusion_ccTensorToHs, tensorHsInclusion_ccTensorToHs]
    exact (map_sub ((ccToHsLin g 1 τ).comp (smoothFormToTensor g)) _ _).symm
  exact (hbound _ x).trans_lt (by simpa only [he] using ht)

end IndexTheory
