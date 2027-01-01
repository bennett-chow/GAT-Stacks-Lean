import IndexTheory.Analysis.TwoFormCurvatureResolventH2
import IndexTheory.Analysis.TwoFormCurvaturePotentialHs
import IndexTheory.Analysis.TensorResolventSobolev
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Finite-order regularity of actual two-form resolvent powers -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

private theorem inclusion_toL2 {σ τ : ℝ} (hστ : σ ≤ τ) (hσ : 0 ≤ σ)
    (v : TensorHs g 0 2 τ) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hσ
      (tensorHsInclusion hστ v) =
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) (hσ.trans hστ) v := by
  apply (tensorResolventHilbertEigenbasisSigma
    (tensorResolventL2_isCompactOperator g 0 2)).repr.injective
  ext i
  change tensorL2Coeff _ _ i = tensorL2Coeff _ _ i
  simp only [tensorHsToL2_tensorL2Coeff]
  rfl

/-- The actual shifted curvature resolvent gains two Sobolev orders from
any even-order Sobolev input, retaining its original alternating L² value. -/
theorem exists_twoFormCurvatureShiftedResolvent_sobolev (n : ℕ)
    (f : (tensorL2AlternatingProjection g 2).range)
    (v : TensorHs g 0 2 ((2 * n : ℕ) : ℝ))
    (hv : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
      (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) v = (f : TensorL2 0 2 g)) :
    ∃ u : TensorHs g 0 2 (((2 * n : ℕ) : ℝ) + 2),
      tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
        (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) + 2) u =
          (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g) := by
  induction n with
  | zero =>
    have hz : (((2 * 0 : ℕ) : ℝ) + 2) ≤ 2 := by norm_num
    refine ⟨tensorHsInclusion hz (twoFormCurvatureShiftedSolutionH2 g f), ?_⟩
    exact (inclusion_toL2 g hz (by positivity) _).trans
      (twoFormCurvatureShiftedSolutionH2_toL2_apply g f)
  | succ n ih =>
    let σ : ℝ := ((2 * n : ℕ) : ℝ)
    have hs : ((2 * (n + 1) : ℕ) : ℝ) = σ + 2 := by dsimp [σ]; push_cast; ring
    have hn : σ ≤ ((2 * (n + 1) : ℕ) : ℝ) := by rw [hs]; linarith
    let v₀ : TensorHs g 0 2 σ := tensorHsInclusion hn v
    have hv₀ : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
        (by positivity : (0 : ℝ) ≤ σ) v₀ = (f : TensorL2 0 2 g) :=
      (inclusion_toL2 g hn (by positivity) v).trans hv
    obtain ⟨u₀, hu₀⟩ := ih v₀ hv₀
    let u : TensorHs g 0 2 ((2 * (n + 1) : ℕ) : ℝ) := tensorHsInclusion hs.le u₀
    have hu : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
        (by positivity : (0 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ)) u =
      (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g) := by
      exact (inclusion_toL2 g hs.le (by positivity) u₀).trans hu₀
    let z := v - tensorHsTwoFormCurvaturePotential g (2 * (n + 1)) u -
      ‖alternatingL2TwoFormCurvaturePotential g‖ • u
    refine ⟨tensorHsEquivOfFractionalPower _ _ z, ?_⟩
    rw [tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 2 (by positivity)]
    have hV := congrArg (fun L => L u)
      (tensorHsTwoFormCurvaturePotential_toL2 g (2 * (n + 1)))
    simp only [ContinuousLinearMap.comp_apply] at hV
    have hz : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
        (by positivity : (0 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ)) z =
      (f : TensorL2 0 2 g) -
        tensorL2TwoFormCurvaturePotential g (twoFormCurvatureShiftedResolvent g f) -
        ‖alternatingL2TwoFormCurvaturePotential g‖ •
          (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g) := by
      simp only [z, map_sub, map_smul]
      rw [hV, hv, hu]
    rw [hz]
    exact (congrArg (TensorH1ComplToTensorL2 g 0 2)
      (twoFormCurvatureShiftedSolution_eq_tensorResolvent g f)).symm

private theorem exists_power_sobolev (n : ℕ)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ∃ u : TensorHs g 0 2 ((2 * n : ℕ) : ℝ),
      tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
        (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) u =
          ((twoFormCurvatureShiftedResolvent g ^ n) f : TensorL2 0 2 g) := by
  induction n with
  | zero =>
    have hz : ((2 * 0 : ℕ) : ℝ) ≤ 0 := by norm_num
    let u := (tensorHsZeroEquivL2 (tensorResolventL2_isCompactOperator g 0 2)).symm
      (f : TensorL2 0 2 g)
    refine ⟨tensorHsInclusion hz u, ?_⟩
    rw [inclusion_toL2]
    apply (tensorResolventHilbertEigenbasisSigma
      (tensorResolventL2_isCompactOperator g 0 2)).repr.injective
    ext i
    change tensorL2Coeff _ _ i = tensorL2Coeff _ _ i
    rw [tensorHsToL2_tensorL2Coeff, tensorHsZeroEquivL2_symm_coeff]
    rfl
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨u, hu⟩ := exists_twoFormCurvatureShiftedResolvent_sobolev g n _ v hv
    have hn : ((2 * (n + 1) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) + 2 := by push_cast; ring
    refine ⟨tensorHsInclusion hn.le u, ?_⟩
    exact (inclusion_toL2 g hn.le (by positivity) u).trans
      (by simpa only [pow_succ', mul_apply_eq_comp] using hu)

private def powerSobolevLinear (n : ℕ) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ] TensorHs g 0 2 ((2 * n : ℕ) : ℝ) :=
  let J := tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
    (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))
  let L := (tensorL2AlternatingProjection g 2).range.subtypeL.comp
    (twoFormCurvatureShiftedResolvent g ^ n)
  (LinearEquiv.ofInjective J.toLinearMap (tensorHsToL2_injective (by positivity))).symm.toLinearMap.comp
    (L.toLinearMap.codRestrict J.range (exists_power_sobolev g n))

private theorem powerSobolevLinear_toL2 (n : ℕ)
    (f : (tensorL2AlternatingProjection g 2).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
      (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) (powerSobolevLinear g n f) =
        ((twoFormCurvatureShiftedResolvent g ^ n) f : TensorL2 0 2 g) := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective
      (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
        (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))).toLinearMap
      (tensorHsToL2_injective (by positivity))).apply_symm_apply
        ⟨_, exists_power_sobolev g n f⟩)

private theorem powerSobolevLinear_continuous (n : ℕ) :
    Continuous (powerSobolevLinear g n) := by
  let J := tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
    (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))
  let L := (tensorL2AlternatingProjection g 2).range.subtypeL.comp
    (twoFormCurvatureShiftedResolvent g ^ n)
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
def twoFormCurvatureShiftedResolventPowerHs (n : ℕ) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ] TensorHs g 0 2 ((2 * n : ℕ) : ℝ) :=
  ⟨powerSobolevLinear g n, powerSobolevLinear_continuous g n⟩

/-- The Sobolev lift preserves exactly the original completed resolvent power. -/
theorem twoFormCurvatureShiftedResolventPowerHs_toL2 (n : ℕ)
    (f : (tensorL2AlternatingProjection g 2).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
      (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))
        (twoFormCurvatureShiftedResolventPowerHs g n f) =
      ((twoFormCurvatureShiftedResolvent g ^ n) f : TensorL2 0 2 g) :=
  powerSobolevLinear_toL2 g n f

/-- Sobolev realization and the original completed resolvent powers form the
canonical commuting square of bounded linear maps. -/
theorem twoFormCurvatureShiftedResolventPowerHs_toL2_comp (n : ℕ) :
    (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
      (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))).comp
        (twoFormCurvatureShiftedResolventPowerHs g n) =
      (tensorL2AlternatingProjection g 2).range.subtypeL.comp
        (twoFormCurvatureShiftedResolvent g ^ n) := by
  ext f
  exact twoFormCurvatureShiftedResolventPowerHs_toL2 g n f

end IndexTheory.Analysis
