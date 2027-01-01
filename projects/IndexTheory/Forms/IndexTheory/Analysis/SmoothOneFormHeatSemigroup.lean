import IndexTheory.Analysis.SmoothOneFormEigenbasis
import IndexTheory.Analysis.CompactSelfAdjointReducedResolvent
import IndexTheory.Analysis.HilbertBasisSpectralCutoff
import IndexTheory.Analysis.TensorResolventH2
import IndexTheory.Analysis.TensorResolventSobolev
import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.SemigroupContinuity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.TimeDerivative
import DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# Green operator, spectral gap and heat semigroup for one-forms

The one-form (`k = 1`) analogues of the two-form spectral layers: the Green operator of the
self-adjoint `L²` Hodge Laplacian `Δ₁`, its spectral gap, its spectral subspaces, the heat
semigroup `e^{-tΔ₁}` with smoothing into actual smooth one-forms.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory
open Analysis


section PortOneFormCurvatureGreen
open Bundle Manifold Module.End
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

omit [I.Boundaryless] in
private theorem curvatureShift_ne_zero_K1TwoFormCurvatureGreen : ‖alternatingL2OneFormCurvaturePotential g‖ + 1 ≠ 0 := by
  positivity

private def curvatureReducedResolvent_K1TwoFormCurvatureGreen :=
  compactSelfAdjointReducedResolvent (oneFormCurvatureShiftedResolvent g)
    (oneFormCurvatureShiftedResolvent_isCompactOperator g)
    (oneFormCurvatureShiftedResolvent_isSelfAdjoint g)
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹
    (inv_ne_zero (curvatureShift_ne_zero_K1TwoFormCurvatureGreen g))

private theorem curvatureReducedResolvent_commute_K1TwoFormCurvatureGreen :
    Commute (oneFormCurvatureShiftedResolvent g) (curvatureReducedResolvent_K1TwoFormCurvatureGreen g) := by
  have hl := compactSelfAdjointReducedResolvent_left
    (oneFormCurvatureShiftedResolvent g) (oneFormCurvatureShiftedResolvent_isCompactOperator g)
    (oneFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero_K1TwoFormCurvatureGreen g))
  have hr := compactSelfAdjointReducedResolvent_right
    (oneFormCurvatureShiftedResolvent g) (oneFormCurvatureShiftedResolvent_isCompactOperator g)
    (oneFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero_K1TwoFormCurvatureGreen g))
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun L => L x) (hl.trans hr.symm)
  change (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ •
      curvatureReducedResolvent_K1TwoFormCurvatureGreen g x -
      oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x) =
    curvatureReducedResolvent_K1TwoFormCurvatureGreen g
      ((‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ • x -
        oneFormCurvatureShiftedResolvent g x) at h
  rw [map_sub, map_smul] at h
  exact sub_right_inj.mp h

/-- The Green operator of the actual weak connection-plus-curvature operator. -/
def oneFormCurvatureGreen :
    (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (tensorL2AlternatingProjection g 1).range :=
  (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ •
    (oneFormCurvatureShiftedResolvent g ∘L curvatureReducedResolvent_K1TwoFormCurvatureGreen g)

/-- The Green operator is self-adjoint. -/
theorem oneFormCurvatureGreen_isSelfAdjoint : IsSelfAdjoint (oneFormCurvatureGreen g) := by
  have hR := oneFormCurvatureShiftedResolvent_isSelfAdjoint g
  have hS := compactSelfAdjointReducedResolvent_isSelfAdjoint
    (oneFormCurvatureShiftedResolvent g) (oneFormCurvatureShiftedResolvent_isCompactOperator g)
    hR _ (inv_ne_zero (curvatureShift_ne_zero_K1TwoFormCurvatureGreen g))
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  change inner ℝ ((‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ •
      oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x)) y =
    inner ℝ x ((‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ •
      oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g y))
  rw [real_inner_smul_left
    (oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x)) y
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹,
    real_inner_smul_right x
      (oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g y))
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹]
  have hr : inner ℝ (oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x)) y =
      inner ℝ (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x) (oneFormCurvatureShiftedResolvent g y) :=
    hR.isSymmetric (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x) y
  have hs' : inner ℝ (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x) (oneFormCurvatureShiftedResolvent g y) =
      inner ℝ x (curvatureReducedResolvent_K1TwoFormCurvatureGreen g (oneFormCurvatureShiftedResolvent g y)) :=
    hS.isSymmetric x (oneFormCurvatureShiftedResolvent g y)
  have hc' : oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g y) =
      curvatureReducedResolvent_K1TwoFormCurvatureGreen g (oneFormCurvatureShiftedResolvent g y) :=
    congrArg (fun L => L y) (curvatureReducedResolvent_commute_K1TwoFormCurvatureGreen g).eq
  rw [hr, hs', hc']

/-- The Green operator is the actual shifted resolvent of its affine right side. -/
theorem oneFormCurvatureGreen_resolvent :
    oneFormCurvatureGreen g = oneFormCurvatureShiftedResolvent g ∘L
      (1 - (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection +
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • oneFormCurvatureGreen g) := by
  have hl := compactSelfAdjointReducedResolvent_left
    (oneFormCurvatureShiftedResolvent g) (oneFormCurvatureShiftedResolvent_isCompactOperator g)
    (oneFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero_K1TwoFormCurvatureGreen g))
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun L => L x) hl
  change (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ • curvatureReducedResolvent_K1TwoFormCurvatureGreen g x -
      oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x) =
    x - (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection x at h
  change (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ •
      oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x) =
    oneFormCurvatureShiftedResolvent g ((x -
      (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection x) +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
        ((‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ •
          oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x)))
  rw [smul_smul, mul_inv_cancel₀ (curvatureShift_ne_zero_K1TwoFormCurvatureGreen g), one_smul, ← h,
    sub_add_cancel, map_smul]

/-- The Green operator takes values orthogonal to the zero eigenspace of the weak operator. -/
theorem oneFormCurvatureGreen_projection_left :
    (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection ∘L
      oneFormCurvatureGreen g = 0 := by
  have hp := compactSelfAdjointReducedResolvent_projection_left
    (oneFormCurvatureShiftedResolvent g) (oneFormCurvatureShiftedResolvent_isCompactOperator g)
    (oneFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero_K1TwoFormCurvatureGreen g))
  apply ContinuousLinearMap.ext
  intro x
  have hp' := congrArg (fun L => L (oneFormCurvatureShiftedResolvent g x)) hp
  change (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection
    (curvatureReducedResolvent_K1TwoFormCurvatureGreen g (oneFormCurvatureShiftedResolvent g x)) = 0 at hp'
  change (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection
    ((‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ •
      oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x)) = 0
  have hc' : oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g x) =
      curvatureReducedResolvent_K1TwoFormCurvatureGreen g (oneFormCurvatureShiftedResolvent g x) :=
    congrArg (fun L => L x) (curvatureReducedResolvent_commute_K1TwoFormCurvatureGreen g).eq
  rw [map_smul, hc', hp', smul_zero]

/-- The Green operator vanishes on the zero eigenspace of the weak operator. -/
theorem oneFormCurvatureGreen_projection_right :
    oneFormCurvatureGreen g ∘L
      (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection = 0 := by
  have hp := compactSelfAdjointReducedResolvent_projection_right
    (oneFormCurvatureShiftedResolvent g) (oneFormCurvatureShiftedResolvent_isCompactOperator g)
    (oneFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero_K1TwoFormCurvatureGreen g))
  apply ContinuousLinearMap.ext
  intro x
  have hp' := congrArg (fun L => L x) hp
  change curvatureReducedResolvent_K1TwoFormCurvatureGreen g
    ((eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection x) = 0 at hp'
  change (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ •
    oneFormCurvatureShiftedResolvent g (curvatureReducedResolvent_K1TwoFormCurvatureGreen g
      ((eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection x)) = 0
  rw [hp', map_zero, smul_zero]

/-- The Green operator with values in the actual alternating energy space. -/
def oneFormCurvatureGreenSolution :
    (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (tensorH1AlternatingProjection g 1).range :=
  oneFormCurvatureShiftedSolution g ∘L
    (1 - (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • oneFormCurvatureGreen g)

/-- The energy solution realizes the bounded L² Green operator. -/
theorem oneFormCurvatureGreenSolution_inclusion :
    alternatingTensorInclusion g 1 ∘L oneFormCurvatureGreenSolution g =
      oneFormCurvatureGreen g := by
  rw [oneFormCurvatureGreen_resolvent g]
  rfl

/-- The unshifted variational Green identity against every alternating energy test. -/
theorem oneFormCurvatureGreenSolution_spec
    (f : (tensorL2AlternatingProjection g 1).range)
    (v : (tensorH1AlternatingProjection g 1).range) :
    let u := oneFormCurvatureGreenSolution g f
    ⟪u, v⟫ + ⟪alternatingL2OneFormCurvaturePotential g
      (alternatingTensorInclusion g 1 u), alternatingTensorInclusion g 1 v⟫ -
      ⟪alternatingTensorInclusion g 1 u, alternatingTensorInclusion g 1 v⟫ =
    ⟪f - (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection f,
      alternatingTensorInclusion g 1 v⟫ := by
  have h := oneFormCurvatureShiftedSolution_spec g
    (f - (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection f +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • oneFormCurvatureGreen g f) v
  change ⟪oneFormCurvatureGreenSolution g f, v⟫ +
    ⟪alternatingL2OneFormCurvaturePotential g
      (alternatingTensorInclusion g 1 (oneFormCurvatureGreenSolution g f)),
      alternatingTensorInclusion g 1 v⟫ +
    ‖alternatingL2OneFormCurvaturePotential g‖ *
      ⟪alternatingTensorInclusion g 1 (oneFormCurvatureGreenSolution g f),
        alternatingTensorInclusion g 1 v⟫ = _ at h
  have hu := congrArg (fun L => L f) (oneFormCurvatureGreenSolution_inclusion g)
  simp only [ContinuousLinearMap.comp_apply] at hu
  rw [inner_add_left, real_inner_smul_left (oneFormCurvatureGreen g f)
    (alternatingTensorInclusion g 1 v) (‖alternatingL2OneFormCurvaturePotential g‖ + 1)] at h
  dsimp only
  rw [hu] at h ⊢
  linarith

end PortOneFormCurvatureGreen


section PortHodgeLaplacianOneFormGreen
open Bundle Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace


private theorem green_right_of_left_K1HodgeLaplacianTwoFormGreen
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : V →ₗ.[ℝ] V) (G P : V →L[ℝ] V)
    (hA : IsSelfAdjoint A) (hG : IsSelfAdjoint G) (hP : IsSelfAdjoint P)
    (hmem : ∀ f, G f ∈ A.domain) (hleft : ∀ f, A ⟨G f, hmem f⟩ = f - P f)
    (u : A.domain) : G (A u) = (u : V) - P u := by
  have hformal : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    change A.adjoint = A at hA
    rwa [hA] at h
  apply ext_inner_right ℝ
  intro f
  have hPsym : ⟪P (u : V), f⟫ = ⟪(u : V), P f⟫ := hP.isSymmetric _ _
  calc
    _ = ⟪A u, G f⟫ := hG.isSymmetric _ _
    _ = ⟪(u : V), A ⟨G f, hmem f⟩⟫ := hformal u ⟨G f, hmem f⟩
    _ = ⟪(u : V), f - P f⟫ := by rw [hleft]
    _ = _ := by rw [inner_sub_right, inner_sub_left, hPsym]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- The kernel of the closed Hodge operator is the reciprocal-shift resolvent eigenspace. -/
theorem hodgeLaplacianOneFormL2_ker (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianOneFormL2 g).ker =
      eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹ := by
  let c := ‖alternatingL2OneFormCurvaturePotential g‖ + 1
  have hc : c ≠ 0 := by dsimp [c]; positivity
  ext f
  constructor
  · intro hf
    obtain ⟨u, rfl, hu⟩ := LinearPMap.mem_ker_iff.mp hf
    have h := oneFormCurvatureShiftedResolvent_hodgeLaplacianOneFormL2 g u
    rw [hu, zero_add, map_smul] at h
    apply mem_eigenspace_iff.mpr
    change oneFormCurvatureShiftedResolvent g u = c⁻¹ •
      (u : (tensorL2AlternatingProjection g 1).range)
    calc
      _ = c⁻¹ • (c • oneFormCurvatureShiftedResolvent g u) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = _ := congrArg (fun v => c⁻¹ • v) h
  · intro hf
    have he : oneFormCurvatureShiftedResolvent g f = c⁻¹ • f :=
      mem_eigenspace_iff.mp hf
    have hR : oneFormCurvatureShiftedResolvent g (c • f) = f := by
      rw [map_smul, he, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hd : f ∈ (hodgeLaplacianOneFormL2 g).domain := by
      rw [hodgeLaplacianOneFormL2_domain]
      exact ⟨c • f, hR⟩
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨f, hd⟩, rfl, ?_⟩
    apply oneFormCurvatureShiftedResolvent_injective g
    have h := oneFormCurvatureShiftedResolvent_hodgeLaplacianOneFormL2 g ⟨f, hd⟩
    change oneFormCurvatureShiftedResolvent g
      (hodgeLaplacianOneFormL2 g ⟨f, hd⟩ + c • f) = f at h
    rw [map_add, hR] at h
    exact (add_right_cancel (h.trans (zero_add f).symm)).trans (map_zero _).symm

/-- The bounded Green operator lands in the domain of the closed Hodge operator. -/
theorem oneFormCurvatureGreen_mem_hodgeLaplacianOneFormL2_domain
    (g : SmoothRiemannianMetric I M) (f : (tensorL2AlternatingProjection g 1).range) :
    oneFormCurvatureGreen g f ∈ (hodgeLaplacianOneFormL2 g).domain := by
  rw [hodgeLaplacianOneFormL2_domain]
  refine ⟨f - (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection f +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • oneFormCurvatureGreen g f, ?_⟩
  exact congrArg (fun L => L f) (oneFormCurvatureGreen_resolvent g).symm

/-- Applying the actual Hodge operator to Green gives the complementary projection. -/
theorem hodgeLaplacianOneFormL2_oneFormCurvatureGreen
    (g : SmoothRiemannianMetric I M) (f : (tensorL2AlternatingProjection g 1).range) :
    hodgeLaplacianOneFormL2 g
        ⟨oneFormCurvatureGreen g f,
          oneFormCurvatureGreen_mem_hodgeLaplacianOneFormL2_domain g f⟩ =
      f - (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection f := by
  have h := oneFormCurvatureShiftedResolvent_hodgeLaplacianOneFormL2 g
    ⟨oneFormCurvatureGreen g f,
      oneFormCurvatureGreen_mem_hodgeLaplacianOneFormL2_domain g f⟩
  have hG := congrArg (fun L => L f) (oneFormCurvatureGreen_resolvent g)
  have hinj := oneFormCurvatureShiftedResolvent_injective g (h.trans hG)
  exact add_right_cancel hinj

/-- Green is the inverse modulo the zero eigenspace on the full operator domain. -/
theorem oneFormCurvatureGreen_hodgeLaplacianOneFormL2
    (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianOneFormL2 g).domain) :
    oneFormCurvatureGreen g (hodgeLaplacianOneFormL2 g u) =
      (u : (tensorL2AlternatingProjection g 1).range) -
        (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection
            (u : (tensorL2AlternatingProjection g 1).range) := by
  exact green_right_of_left_K1HodgeLaplacianTwoFormGreen (hodgeLaplacianOneFormL2 g)
    (oneFormCurvatureGreen g)
    ((eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection)
    (hodgeLaplacianOneFormL2_isSelfAdjoint g)
    (oneFormCurvatureGreen_isSelfAdjoint g)
    (Submodule.starProjection_isSymmetric _).isSelfAdjoint
    (oneFormCurvatureGreen_mem_hodgeLaplacianOneFormL2_domain g)
    (hodgeLaplacianOneFormL2_oneFormCurvatureGreen g) u

end PortHodgeLaplacianOneFormGreen


section PortHodgeLaplacianOneFormSpectralGap
open Bundle Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace


private theorem lower_bound_of_green_eigenvector_K1HodgeLaplacianTwoFormSpectralGap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : V →L[ℝ] V) {a : ℝ} (ha : 0 ≤ a) {v : V} (hv : v ≠ 0)
    (h : a • G v = v) : (‖G‖ + 1)⁻¹ ≤ a := by
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he := congrArg norm h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at he
  have hbound : 1 ≤ a * ‖G‖ := by
    apply (mul_le_mul_iff_left₀ hnorm).mp
    calc
      1 * ‖v‖ = a * ‖G v‖ := by rw [one_mul, he]
      _ ≤ a * (‖G‖ * ‖v‖) := mul_le_mul_of_nonneg_left (G.le_opNorm v) ha
      _ = (a * ‖G‖) * ‖v‖ := (mul_assoc _ _ _).symm
  have hc : 0 < ‖G‖ + 1 := by positivity
  rw [← one_div]
  apply (div_le_iff₀ hc).mpr
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private theorem green_eigenvector_nonzero_rate_K1HodgeLaplacianTwoFormSpectralGap
    (g : SmoothRiemannianMetric I M) {μ : ℝ} (hμ : μ ≠ 0)
    (f : (tensorL2AlternatingProjection g 1).range)
    (hf : oneFormCurvatureShiftedResolvent g f = μ • f)
    (ha : μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) ≠ 0) :
    (μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) •
      oneFormCurvatureGreen g f = f := by
  let c := ‖alternatingL2OneFormCurvaturePotential g‖ + 1
  let K := eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap c⁻¹
  have hm : c⁻¹ ≠ μ := by
    intro he
    apply ha
    rw [← he, inv_inv, sub_self]
  have hp : K.starProjection f = 0 := by
    apply (K.starProjection_apply_eq_zero_iff).mpr
    intro w hw
    have hs := (oneFormCurvatureShiftedResolvent_isSelfAdjoint g).isSymmetric
    exact hs.orthogonalFamily_eigenspaces hm ⟨w, hw⟩ ⟨f, mem_eigenspace_iff.mpr hf⟩
  have hR : oneFormCurvatureShiftedResolvent g (μ⁻¹ • f) = f := by
    rw [map_smul, hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hd : f ∈ (hodgeLaplacianOneFormL2 g).domain := by
    rw [hodgeLaplacianOneFormL2_domain]
    exact ⟨μ⁻¹ • f, hR⟩
  have hA : hodgeLaplacianOneFormL2 g ⟨f, hd⟩ = (μ⁻¹ - c) • f := by
    have h := hodgeLaplacianOneFormL2_apply_resolvent g (μ⁻¹ • f)
    have harg :
        (⟨oneFormCurvatureShiftedResolvent g (μ⁻¹ • f),
          by rw [hodgeLaplacianOneFormL2_domain]; exact ⟨μ⁻¹ • f, rfl⟩⟩ :
          (hodgeLaplacianOneFormL2 g).domain) = ⟨f, hd⟩ := Subtype.ext hR
    rw [harg, hR] at h
    exact h.trans (sub_smul _ _ _).symm
  have h := oneFormCurvatureGreen_hodgeLaplacianOneFormL2 g ⟨f, hd⟩
  rw [hA, map_smul] at h
  change (μ⁻¹ - c) • oneFormCurvatureGreen g f = f - K.starProjection f at h
  simpa only [hp, sub_zero] using h

/-- The nonzero Hodge rates have a uniform positive lower bound, produced from
compact geometry and the actual bounded Green operator. -/
theorem exists_hodgeLaplacianOneFormL2_spectralGap
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ,
      HasEigenvalue (oneFormCurvatureShiftedResolvent g).toLinearMap μ →
        μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) = 0 ∨
          δ ≤ μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) := by
  refine ⟨(‖oneFormCurvatureGreen g‖ + 1)⁻¹, by positivity, ?_⟩
  intro μ hμ
  by_cases ha : μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) = 0
  · exact Or.inl ha
  right
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  exact lower_bound_of_green_eigenvector_K1HodgeLaplacianTwoFormSpectralGap (oneFormCurvatureGreen g)
    (oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o hμ) hf.2
    (green_eigenvector_nonzero_rate_K1HodgeLaplacianTwoFormSpectralGap g
      (ne_of_gt (oneFormCurvatureShiftedResolvent_eigenvalue_pos g hμ)) f
      hf.apply_eq_smul ha)

end PortHodgeLaplacianOneFormSpectralGap


section PortHodgeLaplacianOneFormSpectralAction
open Bundle Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace


private theorem inverse_coefficient_K1HodgeLaplacianTwoFormSpectralAction {μ c x y : ℝ} (hμ : μ ≠ 0)
    (h : μ * (x + c * y) = y) : x = (μ⁻¹ - c) * y := by
  have hi : x + c * y = μ⁻¹ * y := by
    calc
      x + c * y = (μ⁻¹ * μ) * (x + c * y) := by rw [inv_mul_cancel₀ hμ, one_mul]
      _ = μ⁻¹ * y := (mul_assoc _ _ _).trans (congrArg (fun z : ℝ => μ⁻¹ * z) h)
  calc
    x = (x + c * y) - c * y := by ring
    _ = μ⁻¹ * y - c * y := congrArg (fun z : ℝ => z - c * y) hi
    _ = (μ⁻¹ - c) * y := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- On its full operator domain, the Hodge Laplacian multiplies each coefficient
by the eigenvalue determined by the actual shifted resolvent. -/
theorem hodgeLaplacianOneFormL2_repr_apply
    (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianOneFormL2 g).domain)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (oneFormCurvatureShiftedResolventEigenbasis g).repr
        (hodgeLaplacianOneFormL2 g u) i =
      ((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) *
        (oneFormCurvatureShiftedResolventEigenbasis g).repr
          (u : (tensorL2AlternatingProjection g 1).range) i := by
  have h := congrArg (fun v => (oneFormCurvatureShiftedResolventEigenbasis g).repr v i)
    (oneFormCurvatureShiftedResolvent_hodgeLaplacianOneFormL2 g u)
  have hr := (oneFormCurvatureShiftedResolvent_repr_apply g
    (hodgeLaplacianOneFormL2 g u +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
        (u : (tensorL2AlternatingProjection g 1).range)) i).symm.trans h
  have hc : (oneFormCurvatureShiftedResolventEigenbasis g).repr
      (hodgeLaplacianOneFormL2 g u +
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
          (u : (tensorL2AlternatingProjection g 1).range)) i =
      (oneFormCurvatureShiftedResolventEigenbasis g).repr (hodgeLaplacianOneFormL2 g u) i +
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1) *
          (oneFormCurvatureShiftedResolventEigenbasis g).repr
            (u : (tensorL2AlternatingProjection g 1).range) i := by
    simp only [map_add, map_smul, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  exact inverse_coefficient_K1HodgeLaplacianTwoFormSpectralAction (ne_of_gt
    (oneFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))
      ((congrArg (fun z : ℝ => (i.1 : ℝ) * z) hc).symm.trans hr)

/-- Every member of the actual resolvent eigenbasis lies in the Hodge operator domain. -/
theorem oneFormCurvatureShiftedResolventEigenbasis_mem_hodgeLaplacianOneFormL2_domain
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    oneFormCurvatureShiftedResolventEigenbasis g i ∈
      (hodgeLaplacianOneFormL2 g).domain := by
  rw [hodgeLaplacianOneFormL2_domain]
  refine ⟨(i.1 : ℝ)⁻¹ • oneFormCurvatureShiftedResolventEigenbasis g i, ?_⟩
  change oneFormCurvatureShiftedResolvent g
    ((i.1 : ℝ)⁻¹ • oneFormCurvatureShiftedResolventEigenbasis g i) = _
  calc
    _ = (i.1 : ℝ)⁻¹ • oneFormCurvatureShiftedResolvent g
        (oneFormCurvatureShiftedResolventEigenbasis g i) := map_smul _ _ _
    _ = (i.1 : ℝ)⁻¹ • ((i.1 : ℝ) • oneFormCurvatureShiftedResolventEigenbasis g i) :=
      congrArg (fun v => (i.1 : ℝ)⁻¹ • v)
        (oneFormCurvatureShiftedResolventEigenbasis_apply g i)
    _ = _ := inv_smul_smul₀ (ne_of_gt
      (oneFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property)) _

end PortHodgeLaplacianOneFormSpectralAction


section PortHodgeLaplacianOneFormDomain
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff RealInnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private theorem inner_projection_left_K1HodgeLaplacianTwoFormDomain
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (P : X →L[ℝ] X) (hP : IsStarProjection P) (u : X) {v : X} (hv : v ∈ P.range) :
    ⟪P u, v⟫ = ⟪u, v⟫ := by
  obtain ⟨w, rfl⟩ := hv
  have hi : P (P w) = P w := congrArg (fun A : X →L[ℝ] X => A w) hP.isIdempotentElem
  simpa only [ContinuousLinearMap.coe_coe, hi] using hP.isSelfAdjoint.isSymmetric u (P w)

private theorem mem_curvature_range_of_mem_rough_range_K1HodgeLaplacianTwoFormDomain
    (g : SmoothRiemannianMetric I M) (u : (tensorL2AlternatingProjection g 1).range)
    (hu : (u : TensorL2 0 1 g) ∈ (tensorResolventL2 g 0 1).range) :
    u ∈ (oneFormCurvatureShiftedResolvent g).range := by
  obtain ⟨z, hz⟩ := hu
  change tensorResolventL2 g 0 1 z = (u : TensorL2 0 1 g) at hz
  let v := (tensorH1AlternatingProjection g 1).rangeRestrict (tensorResolvent g 0 1 z)
  have hjv : alternatingTensorInclusion g 1 v = u := by
    apply Subtype.ext
    change TensorH1ComplToTensorL2 g 0 1
      (tensorH1AlternatingProjection g 1 (tensorResolvent g 0 1 z)) = u
    have hc := congrArg (fun L : TensorH1Compl g 0 1 →L[ℝ] TensorL2 0 1 g =>
      L (tensorResolvent g 0 1 z)) (tensorAlternatingProjection_inclusion g 1)
    change TensorH1ComplToTensorL2 g 0 1
      (tensorH1AlternatingProjection g 1 (tensorResolvent g 0 1 z)) =
      tensorL2AlternatingProjection g 1 (tensorResolventL2 g 0 1 z) at hc
    rw [hc, hz]
    obtain ⟨w, hw⟩ := u.property
    rw [← hw]
    exact tensorL2AlternatingProjection_idem g 1 w
  let f := (tensorL2AlternatingProjection g 1).rangeRestrict
    (z + tensorL2OneFormCurvaturePotential g u +
      ‖alternatingL2OneFormCurvaturePotential g‖ • (u : TensorL2 0 1 g))
  have hv : v = oneFormCurvatureShiftedSolution g f := by
    apply oneFormCurvatureShiftedSolution_unique
    intro w
    rw [hjv]
    change ⟪tensorH1AlternatingProjection g 1 (tensorResolvent g 0 1 z),
        (w : TensorH1Compl g 0 1)⟫ +
      ⟪tensorL2OneFormCurvaturePotential g u,
        (alternatingTensorInclusion g 1 w : TensorL2 0 1 g)⟫ +
      ‖alternatingL2OneFormCurvaturePotential g‖ *
        ⟪(u : TensorL2 0 1 g), (alternatingTensorInclusion g 1 w : TensorL2 0 1 g)⟫ =
      ⟪tensorL2AlternatingProjection g 1
        (z + tensorL2OneFormCurvaturePotential g u +
          ‖alternatingL2OneFormCurvaturePotential g‖ • (u : TensorL2 0 1 g)),
        (alternatingTensorInclusion g 1 w : TensorL2 0 1 g)⟫
    rw [inner_projection_left_K1HodgeLaplacianTwoFormDomain _ (tensorH1AlternatingProjection_isStarProjection g 1)
      _ w.property, tensorResolvent_inner_eq_lpFunctional,
      inner_projection_left_K1HodgeLaplacianTwoFormDomain _ (tensorL2AlternatingProjection_isStarProjection g 1)
        _ (alternatingTensorInclusion g 1 w).property,
      inner_add_left, inner_add_left, real_inner_smul_left]
    have hcomm : ⟪TensorH1ComplToTensorL2 g 0 1 w, z⟫ =
        ⟪z, (alternatingTensorInclusion g 1 w : TensorL2 0 1 g)⟫ := real_inner_comm _ _
    rw [hcomm]
  exact ⟨f, (congrArg (alternatingTensorInclusion g 1) hv).symm.trans hjv⟩

/-- The Hodge operator domain is precisely the alternating part of the actual
rough tensor resolvent range. -/
theorem hodgeLaplacianOneFormL2_domain_eq_roughResolventRange
    (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianOneFormL2 g).domain =
      (tensorResolventL2 g 0 1).range.comap
        (tensorL2AlternatingProjection g 1).range.subtype := by
  rw [hodgeLaplacianOneFormL2_domain]
  ext u
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(f : TensorL2 0 1 g) - tensorL2OneFormCurvaturePotential g
      (oneFormCurvatureShiftedResolvent g f) -
        ‖alternatingL2OneFormCurvaturePotential g‖ •
          (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g), ?_⟩
    exact (congrArg (TensorH1ComplToTensorL2 g 0 1)
      (oneFormCurvatureShiftedSolution_eq_tensorResolvent g f)).symm
  · exact mem_curvature_range_of_mem_rough_range_K1HodgeLaplacianTwoFormDomain g u

variable [NeZero (Module.finrank ℝ E)]

private theorem fractionalPower_toL2_of_order_K1HodgeLaplacianTwoFormDomain
    (g : SmoothRiemannianMetric I M) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (horder : τ = σ + 2) (v : TensorHs g 0 1 σ) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1) hτ
        (tensorHsEquivOfFractionalPower σ τ v) =
      tensorResolventL2 g 0 1
        (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1) hσ v) := by
  subst τ
  exact tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 1 hσ v

/-- Spectral H² is the exact domain of the actual Hodge operator after restriction
to alternating L² tensors. -/
theorem hodgeLaplacianOneFormL2_domain_eq_spectralH2
    (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianOneFormL2 g).domain =
      (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
        (by norm_num : (0 : ℝ) ≤ 2)).range.comap
          (tensorL2AlternatingProjection g 1).range.subtype := by
  rw [hodgeLaplacianOneFormL2_domain_eq_roughResolventRange]
  congr 1
  ext u
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨tensorResolventToH2 g 0 1 f, tensorResolventToH2_toL2_apply g 0 1 f⟩
  · rintro ⟨f, rfl⟩
    let z := (tensorHsEquivOfFractionalPower (g := g) (r := 0) (s := 1) 0 2).symm f
    refine ⟨tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1) (by norm_num) z, ?_⟩
    have h := fractionalPower_toL2_of_order_K1HodgeLaplacianTwoFormDomain g (σ := 0) (τ := 2)
      (by norm_num) (by norm_num) (by norm_num) z
    dsimp only [z] at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm

/-- The completed Hodge operator controls the spectral H² norm with a constant
produced from its actual bounded curvature potential. -/
theorem hodgeLaplacianOneFormL2_spectralH2_estimate
    (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianOneFormL2 g).domain) :
    ∃ v : TensorHs g 0 1 2,
      tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
          (by norm_num : (0 : ℝ) ≤ 2) v =
        ((u : (tensorL2AlternatingProjection g 1).range) : TensorL2 0 1 g) ∧
      ‖v‖ ≤ ‖hodgeLaplacianOneFormL2 g u‖ +
        (‖tensorL2OneFormCurvaturePotential g‖ + 1) *
          ‖(u : (tensorL2AlternatingProjection g 1).range)‖ := by
  let f := hodgeLaplacianOneFormL2 g u +
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
      (u : (tensorL2AlternatingProjection g 1).range)
  have hf : oneFormCurvatureShiftedResolvent g f = u :=
    oneFormCurvatureShiftedResolvent_hodgeLaplacianOneFormL2 g u
  let z : TensorL2 0 1 g := (hodgeLaplacianOneFormL2 g u : TensorL2 0 1 g) +
    ((u : (tensorL2AlternatingProjection g 1).range) : TensorL2 0 1 g) -
      tensorL2OneFormCurvaturePotential g u
  have hR := congrArg (TensorH1ComplToTensorL2 g 0 1)
    (oneFormCurvatureShiftedSolution_eq_tensorResolvent g f)
  change (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g) =
    tensorResolventL2 g 0 1 ((f : TensorL2 0 1 g) -
      tensorL2OneFormCurvaturePotential g (oneFormCurvatureShiftedResolvent g f) -
      ‖alternatingL2OneFormCurvaturePotential g‖ •
        (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g)) at hR
  rw [hf] at hR
  have hz : (f : TensorL2 0 1 g) - tensorL2OneFormCurvaturePotential g u -
      ‖alternatingL2OneFormCurvaturePotential g‖ •
        ((u : (tensorL2AlternatingProjection g 1).range) : TensorL2 0 1 g) = z := by
    change ((hodgeLaplacianOneFormL2 g u : TensorL2 0 1 g) +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
        ((u : (tensorL2AlternatingProjection g 1).range) : TensorL2 0 1 g)) -
      tensorL2OneFormCurvaturePotential g u -
      ‖alternatingL2OneFormCurvaturePotential g‖ •
        ((u : (tensorL2AlternatingProjection g 1).range) : TensorL2 0 1 g) = _
    dsimp only [z]
    module
  rw [hz] at hR
  refine ⟨tensorResolventToH2 g 0 1 z, ?_, ?_⟩
  · rw [tensorResolventToH2_toL2_apply]
    exact hR.symm
  rw [tensorResolventToH2_norm]
  calc
    ‖z‖ ≤ ‖(hodgeLaplacianOneFormL2 g u : TensorL2 0 1 g) +
        ((u : (tensorL2AlternatingProjection g 1).range) : TensorL2 0 1 g)‖ +
        ‖tensorL2OneFormCurvaturePotential g u‖ := norm_sub_le _ _
    _ ≤ (‖hodgeLaplacianOneFormL2 g u‖ +
        ‖(u : (tensorL2AlternatingProjection g 1).range)‖) +
        ‖tensorL2OneFormCurvaturePotential g‖ *
          ‖(u : (tensorL2AlternatingProjection g 1).range)‖ :=
      add_le_add (norm_add_le _ _) ((tensorL2OneFormCurvaturePotential g).le_opNorm _)
    _ = _ := by ring

end PortHodgeLaplacianOneFormDomain


section PortOneFormSpectralSubspace
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff RealInnerProductSpace ENNReal


private theorem repr_eq_zero_of_mem_span_K1TwoFormSpectralSubspace
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (s : Set ι) {v : V}
    (hv : v ∈ Submodule.span ℝ (b '' s)) {i : ι} (hi : i ∉ s) : b.repr v i = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [b.repr_self, lp.single_apply, hij]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, lp.coeFn_add, Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx => simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, hx, smul_zero]

private theorem norm_le_of_repr_bound_K1TwoFormSpectralSubspace
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (x y : V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖b.repr x i‖ ≤ C * ‖b.repr y i‖) : ‖x‖ ≤ C * ‖y‖ := by
  have hp : ‖b.repr x‖ ≤ ‖C • b.repr y‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hC] using h i
  simpa only [b.repr.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hp

private theorem norm_le_on_spectral_span_K1TwoFormSpectralSubspace
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    {L : ℝ} (hL : 0 ≤ L) (x y : V)
    (hx : x ∈ Submodule.span ℝ (b '' {i | rate i ≤ L}))
    (hy : ∀ i, b.repr y i = rate i * b.repr x i) : ‖y‖ ≤ L * ‖x‖ := by
  apply norm_le_of_repr_bound_K1TwoFormSpectralSubspace b y x hL
  intro i
  rw [hy, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hrate i)]
  by_cases hi : rate i ≤ L
  · exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  · rw [repr_eq_zero_of_mem_span_K1TwoFormSpectralSubspace b _ hx hi, norm_zero, mul_zero, mul_zero]

private theorem finite_subfamily_of_finiteDimensional_span_K1TwoFormSpectralSubspace
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (s : Set ι)
    [FiniteDimensional ℝ (Submodule.span ℝ (b '' s))] : s.Finite := by
  let v : s → Submodule.span ℝ (b '' s) := fun i =>
    ⟨b i, Submodule.subset_span ⟨i, i.property, rfl⟩⟩
  have hi : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (Submodule.span ℝ (b '' s)).subtype
      (b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective)
  let : Finite s := hi.finite
  exact Set.toFinite s

private theorem card_subfamily_eq_finrank_span_K1TwoFormSpectralSubspace
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (s : Set ι) (hs : s.Finite) :
    Nat.card s = Module.finrank ℝ (Submodule.span ℝ (b '' s)) := by
  let : Fintype s := hs.fintype
  have hi := b.orthonormal.linearIndependent.comp (Subtype.val : s → ι) Subtype.val_injective
  have hrange : Set.range (b ∘ (Subtype.val : s → ι)) = b '' s := by
    ext v
    simp only [Set.mem_range, Function.comp_apply, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hi, hrange]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- The span of the actual one-form modes with Hodge eigenvalue at most `L`. -/
def oneFormSpectralSubspace (g : SmoothRiemannianMetric I M) (L : ℝ) :
    Submodule ℝ (tensorL2AlternatingProjection g 1).range :=
  Submodule.span ℝ (oneFormCurvatureShiftedResolventEigenbasis g ''
    {i | (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) ≤ L})

/-- Finite linear combinations of low modes belong to the actual operator domain. -/
theorem oneFormSpectralSubspace_le_hodgeLaplacianOneFormL2_domain
    (g : SmoothRiemannianMetric I M) (L : ℝ) :
    oneFormSpectralSubspace g L ≤ (hodgeLaplacianOneFormL2 g).domain := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, _, rfl⟩
  exact oneFormCurvatureShiftedResolventEigenbasis_mem_hodgeLaplacianOneFormL2_domain g i

/-- The Hodge operator is bounded by the cutoff on its actual low spectral subspace. -/
theorem norm_hodgeLaplacianOneFormL2_le_of_mem_spectralSubspace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) (u : (hodgeLaplacianOneFormL2 g).domain)
    (hu : (u : (tensorL2AlternatingProjection g 1).range) ∈ oneFormSpectralSubspace g L) :
    ‖hodgeLaplacianOneFormL2 g u‖ ≤ L * ‖(u : (tensorL2AlternatingProjection g 1).range)‖ := by
  exact norm_le_on_spectral_span_K1TwoFormSpectralSubspace (oneFormCurvatureShiftedResolventEigenbasis g)
    (fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))
    (fun i => oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o i.1.property) hL _ _ hu (fun i => hodgeLaplacianOneFormL2_repr_apply g u i)

private theorem spectralSubspace_weighted_bound_K1TwoFormSpectralSubspace [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L)
    (v : (oneFormSpectralSubspace g L).map (tensorL2AlternatingProjection g 1).range.subtype) :
    let hc := tensorResolventL2_isCompactOperator g 0 1
    And (Summable (fun i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx g 0 1 =>
      (1 + DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda i) ^ 2 * (tensorL2Coeff hc (v : TensorL2 0 1 g) i) ^ 2))
    ((∑' i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx g 0 1,
      (1 + DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda i) ^ 2 * (tensorL2Coeff hc (v : TensorL2 0 1 g) i) ^ 2) ≤
      (L + ‖tensorL2OneFormCurvaturePotential g‖ + 1) ^ 2 * ‖(v : TensorL2 0 1 g)‖ ^ 2) := by
  obtain ⟨u, hu, huv⟩ := v.property
  let ud : (hodgeLaplacianOneFormL2 g).domain :=
    ⟨u, oneFormSpectralSubspace_le_hodgeLaplacianOneFormL2_domain g L hu⟩
  obtain ⟨z, hz, hnz⟩ := hodgeLaplacianOneFormL2_spectralH2_estimate g ud
  have hvz : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
      (by norm_num : (0 : ℝ) ≤ 2) z = (v : TensorL2 0 1 g) := hz.trans huv
  have hcoeff (i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx g 0 1) :
      tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 1) (v : TensorL2 0 1 g) i =
        z.coeff i := by rw [← hvz, tensorHsToL2_tensorL2Coeff]
  have hn : ‖z‖ ≤ (L + ‖tensorL2OneFormCurvaturePotential g‖ + 1) *
      ‖(v : TensorL2 0 1 g)‖ := by
    have hA := norm_hodgeLaplacianOneFormL2_le_of_mem_spectralSubspace g o hL ud hu
    have huvnorm : ‖u‖ = ‖(v : TensorL2 0 1 g)‖ := congrArg norm huv
    change ‖z‖ ≤ _ at hnz
    calc
      ‖z‖ ≤ ‖hodgeLaplacianOneFormL2 g ud‖ +
          (‖tensorL2OneFormCurvaturePotential g‖ + 1) * ‖u‖ := hnz
      _ ≤ L * ‖u‖ + (‖tensorL2OneFormCurvaturePotential g‖ + 1) * ‖u‖ :=
        add_le_add hA (le_refl _)
      _ = _ := by rw [huvnorm]; ring
  constructor
  · simpa only [hcoeff, tensorSobolevWeight, Real.rpow_two] using z.weighted_summable
  · have heq : (∑' i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx g 0 1,
        (1 + DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda i) ^ 2 *
          (tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 1)
            (v : TensorL2 0 1 g) i) ^ 2) = ‖z‖ ^ 2 := by
      rw [TensorHs.norm_sq_eq_tsum]
      apply tsum_congr
      intro i
      rw [hcoeff, tensorSobolevWeight, Real.rpow_two]
    rw [heq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hn 2

/-- A rough spectral cutoff quantitatively bounds the dimension of the actual
low Hodge spectral subspace. The threshold includes the produced curvature norm. -/
theorem oneFormSpectralSubspace_finrank_le_roughModeCount
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) :
    Module.finrank ℝ (oneFormSpectralSubspace g L) ≤
      Nat.card {i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx g 0 1 //
        1 + DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda i < L + ‖tensorL2OneFormCurvaturePotential g‖ + 2} := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let S := (oneFormSpectralSubspace g L).map (tensorL2AlternatingProjection g 1).range.subtype
  have hb := (tensorResolventHilbertEigenbasisSigma
      (tensorResolventL2_isCompactOperator g 0 1)).finrank_le_card_of_weighted_bound S
    (fun i => 1 + DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda i)
    (L + ‖tensorL2OneFormCurvaturePotential g‖ + 1)
    (L + ‖tensorL2OneFormCurvaturePotential g‖ + 2)
    (by positivity) (by linarith)
    (tensorEigenIdx_one_add_lambda_lt_finite g 0 1 _)
    (fun u => (spectralSubspace_weighted_bound_K1TwoFormSpectralSubspace g o hL u).1)
    (fun u => (spectralSubspace_weighted_bound_K1TwoFormSpectralSubspace g o hL u).2)
  simpa only [S, Submodule.finrank_map_subtype_eq] using hb

/-- The actual one-form spectral subspace below any nonnegative cutoff is finite-dimensional. -/
theorem oneFormSpectralSubspace_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) : FiniteDimensional ℝ (oneFormSpectralSubspace g L) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let S := (oneFormSpectralSubspace g L).map (tensorL2AlternatingProjection g 1).range.subtype
  let : FiniteDimensional ℝ S := (tensorResolventHilbertEigenbasisSigma
      (tensorResolventL2_isCompactOperator g 0 1)).finiteDimensional_of_weighted_bound S
    (fun i => 1 + DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda i)
    (L + ‖tensorL2OneFormCurvaturePotential g‖ + 1)
    (L + ‖tensorL2OneFormCurvaturePotential g‖ + 2)
    (by positivity) (by linarith)
    (tensorEigenIdx_one_add_lambda_lt_finite g 0 1 _)
    (fun u => (spectralSubspace_weighted_bound_K1TwoFormSpectralSubspace g o hL u).1)
    (fun u => (spectralSubspace_weighted_bound_K1TwoFormSpectralSubspace g o hL u).2)
  exact FiniteDimensional.of_injective
    (Submodule.equivMapOfInjective (tensorL2AlternatingProjection g 1).range.subtype
      Subtype.val_injective (oneFormSpectralSubspace g L)).toLinearMap
    (LinearEquiv.injective _)

/-- Only finitely many actual Hodge eigenmodes lie below a fixed nonnegative cutoff,
including their finite multiplicities. -/
theorem oneFormEigenmodes_le_finite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) :
    {i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ)) |
      (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) ≤ L}.Finite := by
  let s : Set (Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :=
    {i | (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) ≤ L}
  let : FiniteDimensional ℝ
      (Submodule.span ℝ (oneFormCurvatureShiftedResolventEigenbasis g '' s)) :=
    oneFormSpectralSubspace_finiteDimensional g o hL
  exact finite_subfamily_of_finiteDimensional_span_K1TwoFormSpectralSubspace (oneFormCurvatureShiftedResolventEigenbasis g) s

/-- Counting actual Hodge modes, with multiplicity, is controlled by the canonical
rough tensor cutoff and the norm of the geometric curvature potential. -/
theorem oneFormEigenmodes_count_le_roughModeCount
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) :
    Nat.card {i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ)) //
      (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) ≤ L} ≤
      Nat.card {i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx g 0 1 //
        1 + DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda i < L + ‖tensorL2OneFormCurvaturePotential g‖ + 2} := by
  have hc := card_subfamily_eq_finrank_span_K1TwoFormSpectralSubspace (oneFormCurvatureShiftedResolventEigenbasis g)
    _ (oneFormEigenmodes_le_finite g o hL)
  exact hc.trans_le (oneFormSpectralSubspace_finrank_le_roughModeCount g o hL)

end PortOneFormSpectralSubspace


section PortOneFormHeatSemigroup
open Bundle Manifold Module.End
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The contraction semigroup determined by the actual one-form resolvent. -/
def oneFormHeatSemigroup : BoundedC0Semigroup (tensorL2AlternatingProjection g 1).range :=
  let b := oneFormCurvatureShiftedResolventEigenbasis g
  let rate := fun i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
    (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)
  let hrate : ∀ i, 0 ≤ rate i := fun i =>
    oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o i.1.property
  { toFun := abstractSpectralSemigroup b hrate
    apply_zero := abstractSpectralSemigroup_apply_zero b hrate
    apply_add := fun _ _ ht hs => abstractSpectralSemigroup_apply_add b hrate ht hs
    opNorm_le_one := fun t _ => abstractSpectralSemigroup_opNorm_le_one b hrate t
    continuousOn_apply := abstractSpectralSemigroup_continuousOn b hrate }

/-- Every actual spectral coefficient evolves by its nonnegative heat rate. -/
theorem oneFormHeatSemigroup_repr_apply {t : ℝ} (ht : 0 ≤ t)
    (f : (tensorL2AlternatingProjection g 1).range)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (oneFormCurvatureShiftedResolventEigenbasis g).repr (oneFormHeatSemigroup g o t f) i =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) *
        (oneFormCurvatureShiftedResolventEigenbasis g).repr f i := by
  exact abstractSpectralSemigroup_repr_apply (oneFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))
    (fun j => oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o j.1.property) ht f i

/-- The semigroup acts exponentially on the actual resolvent eigenbasis. -/
theorem oneFormHeatSemigroup_apply_basis {t : ℝ} (ht : 0 ≤ t)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    oneFormHeatSemigroup g o t (oneFormCurvatureShiftedResolventEigenbasis g i) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) •
        oneFormCurvatureShiftedResolventEigenbasis g i := by
  exact abstractSpectralSemigroup_apply_basis (oneFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))
    (fun j => oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o j.1.property) ht i

end PortOneFormHeatSemigroup


section PortOneFormHeatSemigroupEigenforms
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- Heat flow commutes with the actual shifted curvature resolvent. -/
theorem oneFormHeatSemigroup_commute_resolvent {t : ℝ} (ht : 0 ≤ t) :
    Commute (oneFormHeatSemigroup g o t) (oneFormCurvatureShiftedResolvent g) := by
  exact (oneFormCurvatureShiftedResolventEigenbasis g).commute_of_repr_apply
    (oneFormHeatSemigroup g o t) (oneFormCurvatureShiftedResolvent g)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t))
    (fun i => (i.1 : ℝ)) (fun f i => oneFormHeatSemigroup_repr_apply g o ht f i)
    (oneFormCurvatureShiftedResolvent_repr_apply g)

/-- Heat flow acts exponentially on every actual resolvent eigenvector, not just chosen basis vectors. -/
theorem oneFormHeatSemigroup_apply_of_resolvent_eigenvector
    {t : ℝ} (ht : 0 ≤ t) {μ : ℝ} (f : (tensorL2AlternatingProjection g 1).range)
    (hf : oneFormCurvatureShiftedResolvent g f = μ • f) :
    oneFormHeatSemigroup g o t f =
      Real.exp (-(μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) • f := by
  exact (oneFormCurvatureShiftedResolventEigenbasis g).apply_eigenvector_of_repr_apply
    (oneFormCurvatureShiftedResolvent g) (oneFormHeatSemigroup g o t)
    (fun i => (i.1 : ℝ))
    (fun z => Real.exp (-(z⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t))
    (oneFormCurvatureShiftedResolvent_repr_apply g)
    (fun x i => oneFormHeatSemigroup_repr_apply g o ht x i) f hf

/-- A smooth Hodge eigenform evolves by its actual differential eigenvalue. -/
theorem oneFormHeatSemigroup_apply_smooth_eigenform
    {t : ℝ} (ht : 0 ≤ t) {ν : ℝ} (α : DifferentialForm I M 1)
    (hα : metricHodgeLaplacianOneForm g o α = ν • α) :
    oneFormHeatSemigroup g o t (smoothFormToAlternatingL2 g 1 α) =
      Real.exp (-ν * t) • smoothFormToAlternatingL2 g 1 α := by
  by_cases hz : α = 0
  · subst α
    simp only [map_zero, smul_zero]
  have hν : 0 ≤ ν := metricHodgeLaplacianOneForm_eigenvalue_nonneg g o
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hα, hz⟩)
  let c := ‖alternatingL2OneFormCurvaturePotential g‖ + 1
  have hc : ν + c ≠ 0 := by dsimp [c]; positivity
  have he : oneFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 1 α) =
      (ν + c)⁻¹ • smoothFormToAlternatingL2 g 1 α := by
    have h := oneFormCurvatureShiftedResolvent_smoothForm g o α
    rw [hα, ← add_smul, map_smul, map_smul] at h
    calc
      _ = (ν + c)⁻¹ • ((ν + c) • oneFormCurvatureShiftedResolvent g
          (smoothFormToAlternatingL2 g 1 α)) := (inv_smul_smul₀ hc _).symm
      _ = _ := congrArg (fun u => (ν + c)⁻¹ • u) h
  rw [oneFormHeatSemigroup_apply_of_resolvent_eigenvector g o ht _ he]
  simp only [inv_inv, c, add_sub_cancel_right]

/-- Every smooth harmonic one-form is fixed by the actual heat semigroup. -/
theorem oneFormHeatSemigroup_apply_harmonic
    {t : ℝ} (ht : 0 ≤ t) (α : (metricHodgeLaplacianOneForm g o).ker) :
    oneFormHeatSemigroup g o t (smoothFormToAlternatingL2 g 1 α) =
      smoothFormToAlternatingL2 g 1 α := by
  have hα : metricHodgeLaplacianOneForm g o α = (0 : ℝ) • (α : DifferentialForm I M 1) := by
    simpa only [zero_smul] using LinearMap.mem_ker.mp α.property
  rw [oneFormHeatSemigroup_apply_smooth_eigenform g o ht _ hα]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]

end PortOneFormHeatSemigroupEigenforms


section PortOneFormHeatEquation
open Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff RealInnerProductSpace


private theorem resolvent_diagonal_derivative_K1TwoFormHeatEquation
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (R S D : V →L[ℝ] V) (r : ι → ℝ) (c : ℝ)
    (hR : ∀ x i, b.repr (R x) i = r i * b.repr x i)
    (hD : ∀ x i, b.repr (D x) i = -((r i)⁻¹ - c) * b.repr (S x) i)
    (hr : ∀ i, r i ≠ 0) (f : V) : R (c • S f - D f) = S f := by
  apply b.repr.injective
  ext i
  rw [hR, map_sub, map_smul]
  simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hD]
  field_simp [hr i]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The bounded positive-time derivative of the actual one-form heat semigroup. -/
def oneFormHeatSemigroupDeriv (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (tensorL2AlternatingProjection g 1).range :=
  abstractSpectralSemigroupDerivCLM (oneFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))
    (fun i => oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o i.1.property) t ht

private theorem heatDerivative_repr_apply_K1TwoFormHeatEquation {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (oneFormCurvatureShiftedResolventEigenbasis g).repr
        (oneFormHeatSemigroupDeriv g o t ht f) i =
      (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) *
        Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t)) *
        (oneFormCurvatureShiftedResolventEigenbasis g).repr f i :=
  abstractSpectralSemigroupDeriv_repr_apply (oneFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))
    (fun j => oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o j.1.property) ht f i

private theorem heat_resolvent_derivative_K1TwoFormHeatEquation {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) :
    oneFormCurvatureShiftedResolvent g
        ((‖alternatingL2OneFormCurvaturePotential g‖ + 1) • oneFormHeatSemigroup g o t f -
          oneFormHeatSemigroupDeriv g o t ht f) = oneFormHeatSemigroup g o t f := by
  refine resolvent_diagonal_derivative_K1TwoFormHeatEquation
    (oneFormCurvatureShiftedResolventEigenbasis g)
    (oneFormCurvatureShiftedResolvent g) (oneFormHeatSemigroup g o t)
    (oneFormHeatSemigroupDeriv g o t ht) (fun i => (i.1 : ℝ))
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1)
    (oneFormCurvatureShiftedResolvent_repr_apply g) ?_
    (fun i => ne_of_gt (oneFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property)) f
  intro x i
  exact (heatDerivative_repr_apply_K1TwoFormHeatEquation g o ht x i).trans
    ((mul_assoc _ _ _).trans
      (congrArg (fun z => -((i.1 : ℝ)⁻¹ -
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * z)
        (oneFormHeatSemigroup_repr_apply g o ht.le x i).symm))

/-- At every positive time heat flow lies in the actual self-adjoint Hodge domain. -/
theorem oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 1).range) :
    oneFormHeatSemigroup g o t f ∈ (hodgeLaplacianOneFormL2 g).domain := by
  rw [hodgeLaplacianOneFormL2_domain]
  exact ⟨(‖alternatingL2OneFormCurvaturePotential g‖ + 1) • oneFormHeatSemigroup g o t f -
    oneFormHeatSemigroupDeriv g o t ht f, heat_resolvent_derivative_K1TwoFormHeatEquation g o ht f⟩

/-- The self-adjoint Hodge action equals minus the bounded heat derivative. -/
theorem hodgeLaplacianOneFormL2_heatSemigroup
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 1).range) :
    hodgeLaplacianOneFormL2 g
        ⟨oneFormHeatSemigroup g o t f,
          oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o ht f⟩ =
      -oneFormHeatSemigroupDeriv g o t ht f := by
  let v := (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • oneFormHeatSemigroup g o t f -
    oneFormHeatSemigroupDeriv g o t ht f
  have he : oneFormCurvatureShiftedResolvent g v = oneFormHeatSemigroup g o t f :=
    heat_resolvent_derivative_K1TwoFormHeatEquation g o ht f
  have ha :
      (⟨oneFormCurvatureShiftedResolvent g v,
        by rw [hodgeLaplacianOneFormL2_domain]; exact ⟨v, rfl⟩⟩ :
          (hodgeLaplacianOneFormL2 g).domain) =
      ⟨oneFormHeatSemigroup g o t f,
        oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o ht f⟩ := Subtype.ext he
  have h := hodgeLaplacianOneFormL2_apply_resolvent g v
  rw [ha, he] at h
  rw [h]
  dsimp only [v]
  abel

/-- Heat flow solves the actual Hodge heat equation in L² at every positive time. -/
theorem oneFormHeatSemigroup_hasDerivAt
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 1).range) :
    HasDerivAt (fun s => oneFormHeatSemigroup g o s f)
      (-hodgeLaplacianOneFormL2 g
        ⟨oneFormHeatSemigroup g o t f,
          oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o ht f⟩) t := by
  rw [hodgeLaplacianOneFormL2_heatSemigroup g o ht f, neg_neg]
  exact abstractSpectralSemigroup_hasDerivAt (oneFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))
    (fun i => oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o i.1.property) ht f

/-- The positive-time derivative has the universal spectral operator-norm bound. -/
theorem oneFormHeatSemigroupDeriv_opNorm_le (t : ℝ) (ht : 0 < t) :
    ‖oneFormHeatSemigroupDeriv g o t ht‖ ≤ 1 / (Real.exp 1 * t) :=
  abstractSpectralSemigroupDerivCLM_opNorm_le (oneFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))
    (fun i => oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o i.1.property) t ht

end PortOneFormHeatEquation


section PortOneFormHeatSmoothing
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private theorem heat_resolvent_factorization_K1TwoFormHeatSmoothing {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) :
    oneFormHeatSemigroup g o t f = oneFormCurvatureShiftedResolvent g
      (oneFormHeatSemigroup g o (t / 2)
        ((‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
          oneFormHeatSemigroup g o (t / 2) f -
          oneFormHeatSemigroupDeriv g o (t / 2) (half_pos ht) f)) := by
  let B := (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
    oneFormHeatSemigroup g o (t / 2) f -
    oneFormHeatSemigroupDeriv g o (t / 2) (half_pos ht) f
  have h := oneFormCurvatureShiftedResolvent_hodgeLaplacianOneFormL2 g
    ⟨oneFormHeatSemigroup g o (t / 2) f,
      oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o (half_pos ht) f⟩
  rw [hodgeLaplacianOneFormL2_heatSemigroup g o (half_pos ht) f] at h
  have hb : oneFormCurvatureShiftedResolvent g B = oneFormHeatSemigroup g o (t / 2) f := by
    simpa only [B, sub_eq_add_neg, add_comm] using h
  calc
    _ = oneFormHeatSemigroup g o (t / 2) (oneFormHeatSemigroup g o (t / 2) f) := by
      have ha := congrArg (fun L => L f) ((oneFormHeatSemigroup g o).apply_add
        (t / 2) (t / 2) (half_pos ht).le (half_pos ht).le)
      simpa only [add_halves, ContinuousLinearMap.comp_apply] using ha
    _ = oneFormHeatSemigroup g o (t / 2) (oneFormCurvatureShiftedResolvent g B) :=
      congrArg (oneFormHeatSemigroup g o (t / 2)) hb.symm
    _ = _ := congrArg (fun L => L B)
      (oneFormHeatSemigroup_commute_resolvent g o (half_pos ht).le).eq

variable [NeZero (Module.finrank ℝ E)]

private theorem heat_realization_of_coeff_K1TwoFormHeatSmoothing {σ : ℝ} (hσ : 0 ≤ σ)
    (v : TensorHs g 0 1 σ) (u : TensorL2 0 1 g)
    (h : ∀ i, v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 1) u i) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1) hσ v = u := by
  apply (tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g 0 1)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ hσ v) i = _
  rw [tensorHsToL2_tensorL2Coeff]
  exact h i

private theorem heat_even_sobolev_K1TwoFormHeatSmoothing (k : ℕ) :
    ∀ {t : ℝ}, 0 < t → ∀ f : (tensorL2AlternatingProjection g 1).range,
      ∃ v : TensorHs g 0 1 ((2 * k : ℕ) : ℝ), ∀ i,
        v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 1)
          (oneFormHeatSemigroup g o t f : TensorL2 0 1 g) i := by
  let hc := tensorResolventL2_isCompactOperator g 0 1
  induction k with
  | zero =>
    intro t ht f
    have hzero : ((2 * 0 : ℕ) : ℝ) = 0 := by norm_num
    rw [hzero]
    refine ⟨(tensorHsZeroEquivL2 hc).symm (oneFormHeatSemigroup g o t f), ?_⟩
    exact tensorHsZeroEquivL2_symm_coeff hc _
  | succ k ih =>
    intro t ht f
    let B := (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
      oneFormHeatSemigroup g o (t / 2) f -
      oneFormHeatSemigroupDeriv g o (t / 2) (half_pos ht) f
    let F := oneFormHeatSemigroup g o (t / 2) B
    let u : TensorL2 0 1 g := oneFormHeatSemigroup g o t f
    have huR : oneFormHeatSemigroup g o t f = oneFormCurvatureShiftedResolvent g F :=
      heat_resolvent_factorization_K1TwoFormHeatSmoothing g o ht f
    obtain ⟨v, hv⟩ := ih ht f
    obtain ⟨w, hw⟩ := ih (half_pos ht) B
    have hvL : tensorHsToL2 hc (by positivity) v = u :=
      heat_realization_of_coeff_K1TwoFormHeatSmoothing g (by positivity) v u hv
    have hwL : tensorHsToL2 hc (by positivity) w = (F : TensorL2 0 1 g) :=
      heat_realization_of_coeff_K1TwoFormHeatSmoothing g (by positivity) w F hw
    let z : TensorHs g 0 1 ((2 * k : ℕ) : ℝ) :=
      w - tensorHsOneFormCurvaturePotential g (2 * k) v -
        ‖alternatingL2OneFormCurvaturePotential g‖ • v
    have hVL := congrArg (fun L => L v) (tensorHsOneFormCurvaturePotential_toL2 g (2 * k))
    simp only [ContinuousLinearMap.comp_apply] at hVL
    have hzL : tensorHsToL2 hc (by positivity) z =
        (F : TensorL2 0 1 g) - tensorL2OneFormCurvaturePotential g u -
          ‖alternatingL2OneFormCurvaturePotential g‖ • u := by
      simp only [z, map_sub, map_smul]
      rw [hVL, hvL, hwL]
    have hR : u = tensorResolventL2 g 0 1
        ((F : TensorL2 0 1 g) - tensorL2OneFormCurvaturePotential g u -
          ‖alternatingL2OneFormCurvaturePotential g‖ • u) := by
      have h := congrArg (TensorH1ComplToTensorL2 g 0 1)
        (oneFormCurvatureShiftedSolution_eq_tensorResolvent g F)
      change (oneFormCurvatureShiftedResolvent g F : TensorL2 0 1 g) =
        tensorResolventL2 g 0 1 ((F : TensorL2 0 1 g) -
          tensorL2OneFormCurvaturePotential g (oneFormCurvatureShiftedResolvent g F) -
          ‖alternatingL2OneFormCurvaturePotential g‖ •
            (oneFormCurvatureShiftedResolvent g F : TensorL2 0 1 g)) at h
      rw [← huR] at h
      exact h
    have horder : ((2 * (k + 1) : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    rw [horder]
    refine ⟨tensorHsEquivOfFractionalPower _ _ z, ?_⟩
    have hLift := tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 1
      (by positivity : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ)) z
    rw [hzL, ← hR] at hLift
    intro i
    have hcoeff := congrArg (fun T => tensorL2Coeff hc T i) hLift
    rw [tensorHsToL2_tensorL2Coeff] at hcoeff
    exact hcoeff

private theorem heat_smooth_tensor_K1TwoFormHeatSmoothing {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) :
    ∃ T : SmoothCcTensor g 0 1,
      (T : TensorL2 0 1 g) = (oneFormHeatSemigroup g o t f : TensorL2 0 1 g) := by
  apply spectralSmoothRealizesAsSmooth_holdsK1 g
  intro σ hσ
  obtain ⟨k, hk⟩ := exists_nat_gt σ
  obtain ⟨v, hv⟩ := heat_even_sobolev_K1TwoFormHeatSmoothing g o k ht f
  have hσk : σ ≤ ((2 * k : ℕ) : ℝ) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨tensorHsInclusion hσk v, heat_realization_of_coeff_K1TwoFormHeatSmoothing g hσ _ _ ?_⟩
  intro i
  exact hv i

omit [NeZero (Module.finrank ℝ E)] in
/-- At every positive time, heat flow of an arbitrary alternating L² input has
an actual smooth one-form representative with exactly the same L² value. -/
theorem exists_smooth_oneFormHeatSemigroup {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) :
    ∃ α : DifferentialForm I M 1, smoothFormToAlternatingL2 g 1 α =
      oneFormHeatSemigroup g o t f := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨T, hT⟩ := heat_smooth_tensor_K1TwoFormHeatSmoothing g o ht f
  refine ⟨smoothTensorAlternatingForm g T, Subtype.ext ?_⟩
  rw [smoothFormToAlternatingL2_coe, smoothFormToTensor_smoothTensorAlternatingForm,
    ← tensorL2AlternatingProjection_coe, hT]
  obtain ⟨v, hv⟩ := (oneFormHeatSemigroup g o t f).property
  rw [← hv]
  exact tensorL2AlternatingProjection_idem g 1 v

omit [NeZero (Module.finrank ℝ E)] in
/-- The positive-time heat operator with values in actual smooth one-forms. -/
def smoothOneFormHeatSemigroup (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 1).range →ₗ[ℝ] DifferentialForm I M 1 :=
  (LinearEquiv.ofInjective (smoothFormToAlternatingL2 g 1)
    (smoothFormToAlternatingL2_injective g 1)).symm.toLinearMap.comp
      ((oneFormHeatSemigroup g o t).toLinearMap.codRestrict
        (smoothFormToAlternatingL2 g 1).range (exists_smooth_oneFormHeatSemigroup g o ht))

omit [NeZero (Module.finrank ℝ E)] in
/-- The smooth heat operator realizes exactly the original completed heat flow. -/
theorem smoothOneFormHeatSemigroup_toL2 (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) :
    smoothFormToAlternatingL2 g 1 (smoothOneFormHeatSemigroup g o t ht f) =
      oneFormHeatSemigroup g o t f := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (smoothFormToAlternatingL2 g 1)
      (smoothFormToAlternatingL2_injective g 1)).apply_symm_apply
        ⟨oneFormHeatSemigroup g o t f, exists_smooth_oneFormHeatSemigroup g o ht f⟩)

omit [NeZero (Module.finrank ℝ E)] in
/-- The smooth realization is compatible with the original heat semigroup law. -/
theorem smoothOneFormHeatSemigroup_apply_add (t s : ℝ) (ht : 0 < t) (hs : 0 ≤ s)
    (f : (tensorL2AlternatingProjection g 1).range) :
    smoothOneFormHeatSemigroup g o (t + s) (by linarith) f =
      smoothOneFormHeatSemigroup g o t ht (oneFormHeatSemigroup g o s f) := by
  apply smoothFormToAlternatingL2_injective g 1
  rw [smoothOneFormHeatSemigroup_toL2, smoothOneFormHeatSemigroup_toL2]
  exact congrArg (fun L => L f) ((oneFormHeatSemigroup g o).apply_add t s ht.le hs)

end PortOneFormHeatSmoothing





section PortSmoothOneFormEigenbasis
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

/-- The smooth heat evolution of an actual basis vector is its smooth
representative multiplied by the corresponding heat weight. -/
theorem smoothOneFormHeatSemigroup_eigenbasis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    smoothOneFormHeatSemigroup g o t ht (oneFormCurvatureShiftedResolventEigenbasis g i) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) •
        hodgeOneFormEigenform g o i := by
  apply smoothFormToAlternatingL2_injective g 1
  rw [smoothOneFormHeatSemigroup_toL2, map_smul, hodgeOneFormEigenform_toL2]
  exact oneFormHeatSemigroup_apply_basis g o ht.le i

end PortSmoothOneFormEigenbasis

end IndexTheory
