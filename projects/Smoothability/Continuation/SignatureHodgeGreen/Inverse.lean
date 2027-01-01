import Continuation.SignatureHodgeRealization.Realization
import Continuation.SignatureHodgeGreen.Variational

/-! # Green identities on the domain of the L² Hodge operator

The bounded Green operator takes values in the actual closed operator domain.
Both inverse identities hold there, without assuming a smooth representative.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis

private theorem green_right_of_left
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
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M]

omit [BoundarylessManifold I M] in
/-- The kernel of the closed Hodge operator is the reciprocal-shift resolvent eigenspace. -/
theorem hodgeLaplacianTwoFormL2_ker (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianTwoFormL2 g).ker =
      eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ := by
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  have hc : c ≠ 0 := by dsimp [c]; positivity
  ext f
  constructor
  · intro hf
    obtain ⟨u, rfl, hu⟩ := LinearPMap.mem_ker_iff.mp hf
    have h := twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g u
    rw [hu, zero_add, map_smul] at h
    apply mem_eigenspace_iff.mpr
    change twoFormCurvatureShiftedResolvent g u = c⁻¹ •
      (u : (tensorL2AlternatingProjection g 2).range)
    calc
      _ = c⁻¹ • (c • twoFormCurvatureShiftedResolvent g u) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = _ := congrArg (fun v => c⁻¹ • v) h
  · intro hf
    have he : twoFormCurvatureShiftedResolvent g f = c⁻¹ • f :=
      mem_eigenspace_iff.mp hf
    have hR : twoFormCurvatureShiftedResolvent g (c • f) = f := by
      rw [map_smul, he, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hd : f ∈ (hodgeLaplacianTwoFormL2 g).domain := by
      rw [hodgeLaplacianTwoFormL2_domain]
      exact ⟨c • f, hR⟩
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨f, hd⟩, rfl, ?_⟩
    apply twoFormCurvatureShiftedResolvent_injective g
    have h := twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g ⟨f, hd⟩
    change twoFormCurvatureShiftedResolvent g
      (hodgeLaplacianTwoFormL2 g ⟨f, hd⟩ + c • f) = f at h
    rw [map_add, hR] at h
    exact (add_right_cancel (h.trans (zero_add f).symm)).trans (map_zero _).symm

/-- The bounded Green operator lands in the domain of the closed Hodge operator. -/
theorem twoFormCurvatureGreen_mem_hodgeLaplacianTwoFormL2_domain
    (g : SmoothRiemannianMetric I M) (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormCurvatureGreen g f ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [hodgeLaplacianTwoFormL2_domain]
  refine ⟨f - (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection f +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormCurvatureGreen g f, ?_⟩
  exact congrArg (fun L => L f) (twoFormCurvatureGreen_resolvent g).symm

/-- Applying the actual Hodge operator to Green gives the complementary projection. -/
theorem hodgeLaplacianTwoFormL2_twoFormCurvatureGreen
    (g : SmoothRiemannianMetric I M) (f : (tensorL2AlternatingProjection g 2).range) :
    hodgeLaplacianTwoFormL2 g
        ⟨twoFormCurvatureGreen g f,
          twoFormCurvatureGreen_mem_hodgeLaplacianTwoFormL2_domain g f⟩ =
      f - (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection f := by
  have h := twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g
    ⟨twoFormCurvatureGreen g f,
      twoFormCurvatureGreen_mem_hodgeLaplacianTwoFormL2_domain g f⟩
  have hG := congrArg (fun L => L f) (twoFormCurvatureGreen_resolvent g)
  have hinj := twoFormCurvatureShiftedResolvent_injective g (h.trans hG)
  exact add_right_cancel hinj

/-- Green is the inverse modulo the zero eigenspace on the full operator domain. -/
theorem twoFormCurvatureGreen_hodgeLaplacianTwoFormL2
    (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianTwoFormL2 g).domain) :
    twoFormCurvatureGreen g (hodgeLaplacianTwoFormL2 g u) =
      (u : (tensorL2AlternatingProjection g 2).range) -
        (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
            (u : (tensorL2AlternatingProjection g 2).range) := by
  exact green_right_of_left (hodgeLaplacianTwoFormL2 g)
    (twoFormCurvatureGreen g)
    ((eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection)
    (hodgeLaplacianTwoFormL2_isSelfAdjoint g)
    (twoFormCurvatureGreen_isSelfAdjoint g)
    (Submodule.starProjection_isSymmetric _).isSelfAdjoint
    (twoFormCurvatureGreen_mem_hodgeLaplacianTwoFormL2_domain g)
    (hodgeLaplacianTwoFormL2_twoFormCurvatureGreen g) u

end IndexTheory.Analysis
