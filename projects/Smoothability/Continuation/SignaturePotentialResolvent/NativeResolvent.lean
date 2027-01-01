import Continuation.SignatureAlternatingH1.Inclusion
import Continuation.SignaturePotentialResolvent.TensorResolvent
import Continuation.SignaturePotentialResolvent.Potential
import Continuation.SignaturePotentialResolvent.AbstractResolvent

/-! # Shifted variational resolvent of the two-form curvature potential

The shift is the norm of the actual alternating curvature potential plus one.
The solution uses the actual alternating H¹ and L² spaces. Its weak equation
holds against all tensor H¹ tests. Identification with the differential Hodge
Laplacian requires a separate Weitzenböck formula.
-/
noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

variable (g : SmoothRiemannianMetric I M)

/-- The alternating H¹ solution at the canonical coercive curvature shift. -/
def twoFormCurvatureShiftedSolution :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorH1AlternatingProjection g 2).range :=
  shiftedPotentialSolution (alternatingTensorInclusion g 2)
    (alternatingL2TwoFormCurvaturePotential g) le_rfl

/-- The actual weak equation on the alternating energy space. -/
theorem twoFormCurvatureShiftedSolution_spec
    (f : (tensorL2AlternatingProjection g 2).range)
    (v : (tensorH1AlternatingProjection g 2).range) :
    ⟪twoFormCurvatureShiftedSolution g f, v⟫ +
        ⟪alternatingL2TwoFormCurvaturePotential g
          (alternatingTensorInclusion g 2 (twoFormCurvatureShiftedSolution g f)),
          alternatingTensorInclusion g 2 v⟫ +
        ‖alternatingL2TwoFormCurvaturePotential g‖ *
          ⟪alternatingTensorInclusion g 2 (twoFormCurvatureShiftedSolution g f),
            alternatingTensorInclusion g 2 v⟫ =
      ⟪f, alternatingTensorInclusion g 2 v⟫ := by
  simpa only [twoFormCurvatureShiftedSolution, shiftedPotentialForm_apply,
    add_sub_cancel_right] using
    shiftedPotentialSolution_spec (alternatingTensorInclusion g 2)
      (alternatingL2TwoFormCurvaturePotential g) le_rfl f v

/-- The weak equation determines the alternating energy solution uniquely. -/
theorem twoFormCurvatureShiftedSolution_unique
    (f : (tensorL2AlternatingProjection g 2).range)
    (u : (tensorH1AlternatingProjection g 2).range)
    (hu : ∀ v : (tensorH1AlternatingProjection g 2).range,
      ⟪u, v⟫ +
          ⟪alternatingL2TwoFormCurvaturePotential g (alternatingTensorInclusion g 2 u),
            alternatingTensorInclusion g 2 v⟫ +
          ‖alternatingL2TwoFormCurvaturePotential g‖ *
            ⟪alternatingTensorInclusion g 2 u, alternatingTensorInclusion g 2 v⟫ =
        ⟪f, alternatingTensorInclusion g 2 v⟫) :
    u = twoFormCurvatureShiftedSolution g f := by
  apply shiftedPotentialSolution_unique
  intro v
  simpa only [shiftedPotentialForm_apply, add_sub_cancel_right] using hu v

private theorem inner_projection_of_mem_range
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (P : X →L[ℝ] X) (hP : IsStarProjection P) {u : X} (hu : u ∈ P.range) (v : X) :
    ⟪u, P v⟫ = ⟪u, v⟫ := by
  obtain ⟨w, rfl⟩ := hu
  have hi : P (P w) = P w := congrArg (fun A : X →L[ℝ] X => A w) hP.isIdempotentElem
  have hs := hP.isSelfAdjoint.isSymmetric (P w) v
  simpa only [ContinuousLinearMap.coe_coe, hi] using hs.symm

/-- Orthogonal antisymmetrization extends the weak equation to every tensor test. -/
theorem twoFormCurvatureShiftedSolution_tensor_spec
    (f : (tensorL2AlternatingProjection g 2).range) (v : TensorH1Compl g 0 2) :
    let u : TensorH1Compl g 0 2 := twoFormCurvatureShiftedSolution g f
    ⟪u, v⟫ +
        ⟪tensorL2TwoFormCurvaturePotential g (TensorH1ComplToTensorL2 g 0 2 u),
          TensorH1ComplToTensorL2 g 0 2 v⟫ +
        ‖alternatingL2TwoFormCurvaturePotential g‖ *
          ⟪TensorH1ComplToTensorL2 g 0 2 u, TensorH1ComplToTensorL2 g 0 2 v⟫ =
      ⟪(f : TensorL2 0 2 g), TensorH1ComplToTensorL2 g 0 2 v⟫ := by
  let u := twoFormCurvatureShiftedSolution g f
  have h := twoFormCurvatureShiftedSolution_spec g f
    ((tensorH1AlternatingProjection g 2).rangeRestrict v)
  change ⟪(u : TensorH1Compl g 0 2), tensorH1AlternatingProjection g 2 v⟫ +
      ⟪tensorL2TwoFormCurvaturePotential g
          (TensorH1ComplToTensorL2 g 0 2 (u : TensorH1Compl g 0 2)),
        TensorH1ComplToTensorL2 g 0 2 (tensorH1AlternatingProjection g 2 v)⟫ +
      ‖alternatingL2TwoFormCurvaturePotential g‖ *
        ⟪TensorH1ComplToTensorL2 g 0 2 (u : TensorH1Compl g 0 2),
          TensorH1ComplToTensorL2 g 0 2 (tensorH1AlternatingProjection g 2 v)⟫ =
    ⟪(f : TensorL2 0 2 g),
      TensorH1ComplToTensorL2 g 0 2 (tensorH1AlternatingProjection g 2 v)⟫ at h
  have hc : TensorH1ComplToTensorL2 g 0 2 (tensorH1AlternatingProjection g 2 v) =
      tensorL2AlternatingProjection g 2 (TensorH1ComplToTensorL2 g 0 2 v) :=
    congrArg (fun A : TensorH1Compl g 0 2 →L[ℝ] TensorL2 0 2 g => A v)
      (tensorAlternatingProjection_inclusion g 2)
  rw [hc, inner_projection_of_mem_range _ (tensorH1AlternatingProjection_isStarProjection g 2)
    u.property v] at h
  have hj : TensorH1ComplToTensorL2 g 0 2 (u : TensorH1Compl g 0 2) ∈
      (tensorL2AlternatingProjection g 2).range :=
    (alternatingTensorInclusion g 2 u).property
  have hW : tensorL2TwoFormCurvaturePotential g
      (TensorH1ComplToTensorL2 g 0 2 (u : TensorH1Compl g 0 2)) ∈
      (tensorL2AlternatingProjection g 2).range :=
    (alternatingL2TwoFormCurvaturePotential g (alternatingTensorInclusion g 2 u)).property
  rw [inner_projection_of_mem_range _ (tensorL2AlternatingProjection_isStarProjection g 2) hW,
    inner_projection_of_mem_range _ (tensorL2AlternatingProjection_isStarProjection g 2) hj,
    inner_projection_of_mem_range _
      (tensorL2AlternatingProjection_isStarProjection g 2) f.property] at h
  exact h

/-- The weak solution is the actual rough tensor resolvent of its adjusted right side. -/
theorem twoFormCurvatureShiftedSolution_eq_tensorResolvent
    (f : (tensorL2AlternatingProjection g 2).range) :
    let u : TensorH1Compl g 0 2 := twoFormCurvatureShiftedSolution g f
    u = tensorResolvent g 0 2
      ((f : TensorL2 0 2 g) -
        tensorL2TwoFormCurvaturePotential g (TensorH1ComplToTensorL2 g 0 2 u) -
        ‖alternatingL2TwoFormCurvaturePotential g‖ • TensorH1ComplToTensorL2 g 0 2 u) := by
  apply ext_inner_right ℝ
  intro v
  rw [tensorResolvent_inner_eq_lpFunctional,
    real_inner_comm _ (TensorH1ComplToTensorL2 g 0 2 v)]
  simp only [inner_sub_left, inner_smul_left, conj_trivial]
  have h := twoFormCurvatureShiftedSolution_tensor_spec g f v
  dsimp only at h ⊢
  linarith

/-- The shifted variational curvature resolvent on the actual alternating L² space. -/
def twoFormCurvatureShiftedResolvent :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  (alternatingTensorInclusion g 2).comp (twoFormCurvatureShiftedSolution g)

/-- The ambient resolvent is the canonical inclusion of its energy solution. -/
theorem twoFormCurvatureShiftedResolvent_eq :
    twoFormCurvatureShiftedResolvent g =
      (alternatingTensorInclusion g 2).comp (twoFormCurvatureShiftedSolution g) := rfl

/-- Symmetry of the actual potential yields a self-adjoint resolvent. -/
theorem twoFormCurvatureShiftedResolvent_isSelfAdjoint :
    IsSelfAdjoint (twoFormCurvatureShiftedResolvent g) :=
  shiftedPotentialResolvent_isSelfAdjoint (alternatingTensorInclusion g 2)
    (alternatingL2TwoFormCurvaturePotential g)
    (alternatingL2TwoFormCurvaturePotential_isSymmetric g) le_rfl

/-- The shifted curvature resolvent is positive. -/
theorem twoFormCurvatureShiftedResolvent_inner_nonneg
    (f : (tensorL2AlternatingProjection g 2).range) :
    0 ≤ ⟪f, twoFormCurvatureShiftedResolvent g f⟫ :=
  shiftedPotentialResolvent_inner_nonneg (alternatingTensorInclusion g 2)
    (alternatingL2TwoFormCurvaturePotential g) le_rfl f

/-- Density of the actual inclusion makes the shifted resolvent injective. -/
theorem twoFormCurvatureShiftedResolvent_injective :
    Function.Injective (twoFormCurvatureShiftedResolvent g) :=
  shiftedPotentialResolvent_injective (alternatingTensorInclusion g 2)
    (alternatingTensorInclusion_denseRange g 2)
    (alternatingL2TwoFormCurvaturePotential g) le_rfl

/-- The canonical shifted weak solution is contractive in the original energy norm. -/
theorem twoFormCurvatureShiftedSolution_norm_le
    (f : (tensorL2AlternatingProjection g 2).range) :
    ‖twoFormCurvatureShiftedSolution g f‖ ≤ ‖f‖ := by
  let u := twoFormCurvatureShiftedSolution g f
  have hb := norm_sq_le_shiftedPotentialForm (alternatingTensorInclusion g 2)
    (alternatingL2TwoFormCurvaturePotential g) le_rfl u
  change ‖u‖ ^ 2 ≤ shiftedPotentialForm (alternatingTensorInclusion g 2)
    (alternatingL2TwoFormCurvaturePotential g) _
    (shiftedPotentialSolution (alternatingTensorInclusion g 2)
      (alternatingL2TwoFormCurvaturePotential g) le_rfl f) u at hb
  rw [shiftedPotentialSolution_spec] at hb
  have hj : ‖alternatingTensorInclusion g 2 u‖ ≤ ‖u‖ :=
    TensorH1ComplToTensorL2_norm_le g 0 2 (u : TensorH1Compl g 0 2)
  have hi := real_inner_le_norm f (alternatingTensorInclusion g 2 u)
  have hm := mul_le_mul_of_nonneg_left hj (norm_nonneg f)
  change ‖u‖ ≤ ‖f‖
  nlinarith [norm_nonneg u, norm_nonneg f]

/-- The canonical shifted resolvent is a contraction of the original alternating L² space. -/
theorem twoFormCurvatureShiftedResolvent_norm_le
    (f : (tensorL2AlternatingProjection g 2).range) :
    ‖twoFormCurvatureShiftedResolvent g f‖ ≤ ‖f‖ := by
  exact (TensorH1ComplToTensorL2_norm_le g 0 2
    (twoFormCurvatureShiftedSolution g f : TensorH1Compl g 0 2)).trans
      (twoFormCurvatureShiftedSolution_norm_le g f)

end IndexTheory.Analysis
