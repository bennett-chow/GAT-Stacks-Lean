import IndexTheory.Analysis.TensorPotentialAffineRegularity
import IndexTheory.Analysis.AlternatingSobolevInclusion
import IndexTheory.Analysis.SmoothFormAlternatingL2
import IndexTheory.Analysis.ShiftedPotentialResolvent
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.Defs

/-! # Weak regularity on the actual alternating tensor ranges

Orthogonal antisymmetrization extends the actual alternating weak equation to
all tensor tests. A smooth coefficient field then gives a smooth representative
of the original affine-resolvent solution in every degree.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (k : ℕ)

private theorem inner_projection_of_mem_range
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (P : X →L[ℝ] X) (hP : IsStarProjection P) {u : X} (hu : u ∈ P.range) (v : X) :
    ⟪u, P v⟫ = ⟪u, v⟫ := by
  obtain ⟨w, rfl⟩ := hu
  have hi : P (P w) = P w := congrArg (fun A : X →L[ℝ] X => A w) hP.isIdempotentElem
  have hs := hP.isSelfAdjoint.isSymmetric (P w) v
  simpa only [ContinuousLinearMap.coe_coe, hi] using hs.symm

/-- The alternating variational equation, tested through the compatible H¹/L²
orthogonal projections, identifies the full rough-tensor resolvent. -/
theorem alternatingPotentialSolution_eq_tensorResolvent
    (W : (tensorL2AlternatingProjection g k).range →L[ℝ]
      (tensorL2AlternatingProjection g k).range)
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c) (f : (tensorL2AlternatingProjection g k).range) :
    let u := shiftedPotentialSolution (alternatingTensorInclusion g k) W hc f
    (u : TensorH1Compl g 0 k) = tensorResolvent g 0 k
      ((f : TensorL2 0 k g) - (W (alternatingTensorInclusion g k u) : TensorL2 0 k g) -
        (c - 1) • TensorH1ComplToTensorL2 g 0 k (u : TensorH1Compl g 0 k)) := by
  let u := shiftedPotentialSolution (alternatingTensorInclusion g k) W hc f
  apply ext_inner_right ℝ
  intro v
  have h := shiftedPotentialSolution_spec (alternatingTensorInclusion g k) W hc f
    ((tensorH1AlternatingProjection g k).rangeRestrict v)
  change ⟪(u : TensorH1Compl g 0 k), tensorH1AlternatingProjection g k v⟫ +
      ⟪(W (alternatingTensorInclusion g k u) : TensorL2 0 k g),
        TensorH1ComplToTensorL2 g 0 k (tensorH1AlternatingProjection g k v)⟫ +
      (c - 1) * ⟪TensorH1ComplToTensorL2 g 0 k (u : TensorH1Compl g 0 k),
        TensorH1ComplToTensorL2 g 0 k (tensorH1AlternatingProjection g k v)⟫ =
      ⟪(f : TensorL2 0 k g),
        TensorH1ComplToTensorL2 g 0 k (tensorH1AlternatingProjection g k v)⟫ at h
  have hjv : TensorH1ComplToTensorL2 g 0 k (tensorH1AlternatingProjection g k v) =
      tensorL2AlternatingProjection g k (TensorH1ComplToTensorL2 g 0 k v) :=
    congrArg (fun A : TensorH1Compl g 0 k →L[ℝ] TensorL2 0 k g => A v)
      (tensorAlternatingProjection_inclusion g k)
  rw [hjv, inner_projection_of_mem_range _ (tensorH1AlternatingProjection_isStarProjection g k)
    u.property v] at h
  have hju : TensorH1ComplToTensorL2 g 0 k (u : TensorH1Compl g 0 k) ∈
      (tensorL2AlternatingProjection g k).range := (alternatingTensorInclusion g k u).property
  rw [inner_projection_of_mem_range _ (tensorL2AlternatingProjection_isStarProjection g k)
      (W (alternatingTensorInclusion g k u)).property,
    inner_projection_of_mem_range _ (tensorL2AlternatingProjection_isStarProjection g k) hju,
    inner_projection_of_mem_range _ (tensorL2AlternatingProjection_isStarProjection g k) f.property] at h
  rw [tensorResolvent_inner_eq_lpFunctional,
    real_inner_comm _ (TensorH1ComplToTensorL2 g 0 k v)]
  simp only [inner_sub_left, inner_smul_left, conj_trivial]
  linarith

variable [NeZero (Module.finrank ℝ E)]

/-- Smooth coefficients regularize the actual affine shifted solution on
alternating k-tensors. The compatibility premise identifies the bounded
potential with its particular smooth field; the conclusion realizes the same u. -/
theorem exists_smooth_of_alternatingPotentialResolvent_eq
    (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
    (W : (tensorL2AlternatingProjection g k).range →L[ℝ]
      (tensorL2AlternatingProjection g k).range)
    (hW : ∀ w : (tensorL2AlternatingProjection g k).range,
      homTensorRSFieldL2 g k k Q (w : TensorL2 0 k g) = (W w : TensorL2 0 k g))
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c)
    (u : (tensorL2AlternatingProjection g k).range) (α : DifferentialForm I M k) (a : ℝ)
    (hu : u = shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc
      (smoothFormToAlternatingL2 g k α + a • u)) :
    ∃ β : DifferentialForm I M k, smoothFormToAlternatingL2 g k β = u := by
  have hR := congrArg (TensorH1ComplToTensorL2 g 0 k)
    (alternatingPotentialSolution_eq_tensorResolvent g k W hc
      (smoothFormToAlternatingL2 g k α + a • u))
  have hju : alternatingTensorInclusion g k
      (shiftedPotentialSolution (alternatingTensorInclusion g k) W hc
        (smoothFormToAlternatingL2 g k α + a • u)) = u := hu.symm
  have hR' : (u : TensorL2 0 k g) = tensorResolventL2 g 0 k
      ((smoothFormToTensor g α : TensorL2 0 k g) + (a - c + 1) • (u : TensorL2 0 k g) -
        homTensorRSFieldL2 g k k Q (u : TensorL2 0 k g)) := by
    let U := shiftedPotentialSolution (alternatingTensorInclusion g k) W hc
      (smoothFormToAlternatingL2 g k α + a • u)
    change (alternatingTensorInclusion g k U : TensorL2 0 k g) =
      tensorResolventL2 g 0 k
        (((smoothFormToAlternatingL2 g k α + a • u :
            (tensorL2AlternatingProjection g k).range) : TensorL2 0 k g) -
          (W (alternatingTensorInclusion g k U) : TensorL2 0 k g) -
          (c - 1) • (alternatingTensorInclusion g k U : TensorL2 0 k g)) at hR
    rw [hju, ← hW] at hR
    calc
      (u : TensorL2 0 k g) = tensorResolventL2 g 0 k
          ((smoothFormToTensor g α : TensorL2 0 k g) + a • (u : TensorL2 0 k g) -
            homTensorRSFieldL2 g k k Q (u : TensorL2 0 k g) -
            (c - 1) • (u : TensorL2 0 k g)) := hR
      _ = _ := by
        congr 1
        module
  obtain ⟨T, hT⟩ := exists_smooth_tensor_of_affine_potential_resolvent g k Q
    (u : TensorL2 0 k g) (smoothFormToTensor g α) (a - c + 1) hR'
  refine ⟨smoothTensorAlternatingForm g T, ?_⟩
  apply Subtype.ext
  rw [smoothFormToAlternatingL2_coe, smoothFormToTensor_smoothTensorAlternatingForm,
    ← tensorL2AlternatingProjection_coe, hT]
  obtain ⟨v, hv⟩ := u.property
  rw [← hv]
  exact tensorL2AlternatingProjection_idem g k v

end IndexTheory.Analysis
