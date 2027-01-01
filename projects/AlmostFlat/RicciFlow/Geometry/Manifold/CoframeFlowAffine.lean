/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeFlowIntrinsic
import RicciFlow.Geometry.Manifold.CoframeAffine
import RicciFlow.Analysis.ODE.FlowHomeomorph

/-! # Actual complete flows are affine transformations of the coframe -/

noncomputable section
open Set Manifold DifferentialGeometry.Analysis.ODE
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {Q E F H M ι : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual complete flow of a constant coframe vector belongs to the
group of smooth coframe-affine transformations. The constant transport is
the actual invertible operator exponential exp(-t B(v)). -/
theorem completeFlowHomeomorph_mem_coframeAffineSubgroup
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (f i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (hinverse : ∀ i, ∀ y ∈ (f i).target, (theta y).IsInvertible)
    (hf : ∀ i, ∀ y ∈ (f i).source,
      (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) =
        (omega y).toContinuousLinearMap)
    (B : E →L[ℝ] E →L[ℝ] E)
    (hMC : ∀ i, ∀ y ∈ (f i).target, ∀ a b : Q,
      fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
    (v : E)
    (hcomplete : ∀ y : M, ∃ γ : ℝ → M, γ 0 = y ∧
      IsMIntegralCurve γ (fun z => (omega z).symm v))
    (t : Multiplicative ℝ) :
    completeFlowHomeomorph (fun z => (omega z).symm v)
      (contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf v)
      hcomplete t ∈ Homeomorph.coframeAffineSubgroup omega := by
  let V : ∀ y : M, TangentSpace I y := fun y => (omega y).symm v
  have hV := contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf v
  let g := completeFlowHomeomorph V hV hcomplete t
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E
    (NormedSpace.isUnit_exp (t.toAdd • -(B v))).unit
  have hA (u : E) : A u = NormedSpace.exp (t.toAdd • -(B v)) u := by
    change ((NormedSpace.isUnit_exp (t.toAdd • -(B v))).unit : E →L[ℝ] E) u = _
    rw [IsUnit.unit_spec]
  have hg : (g : M → M) = fun y => curveAt V hcomplete y t.toAdd :=
    funext (completeFlowHomeomorph_apply V hV hcomplete t)
  change g ∈ Homeomorph.coframeAffineSubgroup omega
  refine ⟨contMDiff_completeFlowHomeomorph V hV hcomplete t, ?_, A, ?_⟩
  · change ContMDiff I I ∞ ((completeFlowHomeomorph V hV hcomplete t)⁻¹ : M ≃ₜ M)
    rw [← map_inv]
    exact contMDiff_completeFlowHomeomorph V hV hcomplete t⁻¹
  · intro p
    ext u
    change omega (g p) (mfderiv I I g p u) = A (omega p u)
    rw [hA]
    have hd : mfderiv I I g p =
        mfderiv I I (fun y => curveAt V hcomplete y t.toAdd) p := by rw [hg]
    have hp : g p = curveAt V hcomplete p t.toAdd := congrFun hg p
    rw [hd]
    exact (congrArg (fun z : M => omega z
      (mfderiv I I (fun y => curveAt V hcomplete y t.toAdd) p u)) hp).trans
        (coframe_flow_mfderiv f hcover theta htheta omega hinverse hf B hMC
          v hcomplete t.toAdd p u)

end LocalCoframe
