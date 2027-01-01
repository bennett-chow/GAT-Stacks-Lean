import Continuation.SignatureRoughSobolev.Realization
import Continuation.SignatureRoughCompactness.Assembly

/-! The actual full rough resolvent realizes an onto isometry from L² to spectral H². -/
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable (hc : IsCompactOperator (tensorResolventL2 g r s))

private theorem roughResolvent_coeff (f : TensorL2 r s g) (i : TensorEigenIdx g r s) :
    tensorL2Coeff hc (tensorResolventL2 g r s f) i = i.1.val * tensorL2Coeff hc f i := by
  rw [tensorL2Coeff_eq_inner, ← tensorResolventL2_symm,
    tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector,
    real_inner_smul_left, ← tensorL2Coeff_eq_inner]

/-- The full rough eigenbasis followed by inverse Sobolev rescaling. Its L² realization is R. -/
def roughResolventEquivH2 : TensorL2 r s g ≃ₗᵢ[ℝ] TensorHs g r s 2 :=
  (tensorResolventHilbertEigenbasisSigma hc).repr.trans TensorHs.rescaleEquivL2.symm

private theorem sqrt_weight_two_mul_val (i : TensorEigenIdx g r s) :
    Real.sqrt (tensorSobolevWeight i 2) * i.1.val = 1 := by
  rw [tensorSobolevWeight, Real.rpow_two, Real.sqrt_sq (one_le_one_add_lambda i |>.trans'
    (by norm_num : (0 : ℝ) ≤ 1))]
  dsimp only [TensorEigenIdx.lambda, tensorLaplacianEigenvalueOf]
  field_simp [i.1.val_ne_zero]
  ring

/-- The original Sobolev-to-L² map sends the refined rough solution to the original L² solution. -/
theorem tensorHsToL2_roughResolventEquivH2 (f : TensorL2 r s g) :
    tensorHsToL2 hc (by norm_num : (0 : ℝ) ≤ 2) (roughResolventEquivH2 hc f) =
      tensorResolventL2 g r s f := by
  apply (tensorResolventHilbertEigenbasisSigma hc).repr.injective
  ext i
  change tensorL2Coeff hc _ i = tensorL2Coeff hc _ i
  rw [tensorHsToL2_tensorL2Coeff, roughResolvent_coeff]
  let v := roughResolventEquivH2 hc f
  have h : TensorHs.rescaleEquivL2 v = (tensorResolventHilbertEigenbasisSigma hc).repr f :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have he := congrArg (fun z : lp (fun _ : TensorEigenIdx g r s => ℝ) 2 => z i) h
  change Real.sqrt (tensorSobolevWeight i 2) * v.coeff i = tensorL2Coeff hc f i at he
  change v.coeff i = i.1.val * tensorL2Coeff hc f i
  rw [← he, ← mul_assoc, mul_comm i.1.val, sqrt_weight_two_mul_val, one_mul]

/-- The actual H² inclusion has precisely the image of the original L² rough resolvent. -/
theorem tensorHsToL2_two_range_eq_roughResolventRange :
    (tensorHsToL2 hc (by norm_num : (0 : ℝ) ≤ 2)).range = (tensorResolventL2 g r s).range := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨f, rfl⟩ := (roughResolventEquivH2 hc).surjective v
    exact ⟨f, (tensorHsToL2_roughResolventEquivH2 hc f).symm⟩
  · rintro ⟨f, rfl⟩
    exact ⟨roughResolventEquivH2 hc f, tensorHsToL2_roughResolventEquivH2 hc f⟩

/-- The domain of the original unshifted Hodge Laplacian is the alternating part of the
original rough spectral H² realization on all ordered two-tensors. -/
theorem hodgeLaplacianTwoFormL2_domain_eq_spectralH2 [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianTwoFormL2 g).domain =
      (tensorHsToL2 (tensorResolventL2_covariant_isCompactOperator g 2)
        (by norm_num : (0 : ℝ) ≤ 2)).range.comap
          (tensorL2AlternatingProjection g 2).range.subtype := by
  rw [tensorHsToL2_two_range_eq_roughResolventRange,
    hodgeLaplacianTwoFormL2_domain_eq_roughResolventRange]

end IndexTheory.Analysis
