import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-! Actual vector fields pulled back by the exponential map on a normal domain. -/

open Bundle Manifold Set
open scoped ContDiff Manifold Topology
noncomputable section
namespace TauCeti.Manifold.IsNormalDomain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]
  {p : M} {U : Set (TangentSpace I p)} {v : TangentSpace I p}

/-- The exponential differential is invertible throughout a normal domain. -/
theorem isInvertible_mfderiv_riemannianExp (h : IsNormalDomain I M p U) (hv : v ∈ U) :
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).IsInvertible := by
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv)
    (h.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv)

/-- The actual exponential pullback pushes forward to the given vector field. -/
theorem mfderiv_riemannianExp_mpullback (h : IsNormalDomain I M p U) (hv : v ∈ U)
    (Z : ∀ x : M, TangentSpace I x) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
      (VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z v) =
        Z (riemannianExp I M p v) := by
  rw [VectorField.mpullback_apply]
  exact ContinuousLinearMap.IsInvertible.self_apply_inverse
    (h.isInvertible_mfderiv_riemannianExp hv) _

/-- Pulling a vector field back by the exponential map preserves every finite or smooth
regularity order on a normal domain. -/
theorem contDiffAt_mpullback_riemannianExp (h : IsNormalDomain I M p U) (hv : v ∈ U)
    {n : ℕ∞} {Z : ∀ x : M, TangentSpace I x}
    (hZ : ContMDiffAt I I.tangent n (T% Z) (riemannianExp I M p v)) :
    ContDiffAt ℝ n (F := TangentSpace I p)
      (fun w => (VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I
        (riemannianExp I M p) Z w : TangentSpace I p)) v := by
  have hs := hZ.mpullback_vectorField_preimage
    (contMDiffAt_riemannianExp (h.subset_expDomain hv))
    (h.isInvertible_mfderiv_riemannianExp hv) (by simp)
  exact (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (E := TangentSpace I p)).mp hs

/-- The exponential pullback has the original vector-field value at the center. -/
theorem mpullback_riemannianExp_zero (h : IsNormalDomain I M p U)
    (Z : ∀ x : M, TangentSpace I x) :
    VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z 0 = Z p := by
  have hrel := h.mfderiv_riemannianExp_mpullback h.zero_mem Z
  have hd := mfderiv_riemannianExp_apply_zero (I := I) p
    (VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z 0)
  exact hd.symm.trans (hrel.trans (congrArg Z (riemannianExp_zero p)))

end TauCeti.Manifold.IsNormalDomain
