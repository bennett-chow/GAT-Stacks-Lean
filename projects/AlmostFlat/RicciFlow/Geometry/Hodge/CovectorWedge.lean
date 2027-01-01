/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Tensor.Alternating.Wedge
/-!
# Smooth exterior multiplication by a cotangent section

The fiber operation is the existing unnormalized alternating slot sum. Smoothness
is proved in actual tangent trivializations using its bounded bilinear formula.
The model space may have any norm; no inner product or finite dimension is needed.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Exterior multiplication of a smooth form by a smooth covector field. -/
def covectorWedgeForm (θ : Cₛ^∞⟮I; E →L[ℝ] ℝ, (fun x : M => TangentSpace I x →L[ℝ] ℝ)⟯)
    {k : ℕ} (α : DifferentialForm I M k) : DifferentialForm I M (k + 1) where
  toFun x := ContinuousAlternatingMap.covectorWedge (θ x) (α x)
  contMDiff_toFun := by
    intro x₀
    let ea := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x₀
    let eb := trivializationAt (E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x₀
    let ec := trivializationAt (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀
    rw [Bundle.Trivialization.contMDiffAt_section_iff eb
      (mem_baseSet_trivializationAt _ _ x₀)]
    have ha : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun x : M => (ea ⟨x, α x⟩).2) x₀ :=
      (Bundle.Trivialization.contMDiffAt_section_iff ea
        (mem_baseSet_trivializationAt _ _ x₀)).mp (α.contMDiff_toFun x₀)
    have hc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
        (fun x : M => (ec ⟨x, θ x⟩).2) x₀ :=
      (Bundle.Trivialization.contMDiffAt_section_iff ec
        (mem_baseSet_trivializationAt _ _ x₀)).mp (θ.contMDiff_toFun x₀)
    let dNorm : NormedAddCommGroup (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
        (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E [⋀^Fin k]→L[ℝ] ℝ)
        (σ₁₂ := RingHom.id ℝ)
    let dSpace : NormedSpace ℝ (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedSpace
        (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E [⋀^Fin k]→L[ℝ] ℝ)
        (σ₁₂ := RingHom.id ℝ)
    let oNorm : NormedAddCommGroup
        ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
        (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E [⋀^Fin k]→L[ℝ] ℝ)
        (F := E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
    let oSpace : NormedSpace ℝ
        ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedSpace
        (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E [⋀^Fin k]→L[ℝ] ℝ)
        (F := E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
    let S := ContinuousLinearMap.smulRightL ℝ E (E [⋀^Fin k]→L[ℝ] ℝ)
    let U := ContinuousAlternatingMap.uncurryFinCLM (𝕜 := ℝ) (E := E) (F := ℝ) (n := k)
    have hs := (S.contMDiff.contMDiffAt.comp x₀ hc).clm_apply ha
    have hu := U.contMDiff.contMDiffAt.comp x₀ hs
    refine hu.congr_of_eventuallyEq ?_
    filter_upwards [ec.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ x₀)] with x hx
    change (eb ⟨x, ContinuousAlternatingMap.covectorWedge (θ x) (α x)⟩).2 = _
    simp only [eb, ea, continuousAlternatingMap_trivializationAt_apply]
    ext v
    simp only [Function.comp_apply]
    rw [show (ec ⟨x, θ x⟩).2 = (θ x).comp ((trivializationAt E
      (TangentSpace I) x₀).symmL ℝ x) by
        simp [ec, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]]
    simp only [U, S, ContinuousAlternatingMap.covectorWedge,
      ContinuousAlternatingMap.uncurryFinCLM_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.uncurryFin_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousAlternatingMap.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    congr 3
/-- The smooth construction is the actual fiberwise unnormalized covector wedge. -/
@[simp] theorem covectorWedgeForm_apply
    (θ : Cₛ^∞⟮I; E →L[ℝ] ℝ, (fun x : M => TangentSpace I x →L[ℝ] ℝ)⟯)
    {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    covectorWedgeForm θ α x = ContinuousAlternatingMap.covectorWedge (θ x) (α x) := rfl

end DifferentialGeometry.DifferentialForm
