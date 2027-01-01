/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.SeparatedCocycle
import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.Smooth

/-! # Smooth coframes corrected by unique nearby subgroup labels

Smooth coframe transitions and separated nearby labels prove that the labels
are locally constant on their domain. Consequently the corrected coframes
are smooth. Label regularity is a conclusion, not an input.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace LinearIsometryEquiv
variable {B F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H B]
  {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n F V]
  {U : Set B} (q r : ∀ x, V x ≃ₗᵢ[ℝ] F)
  (hq : ∀ w : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
    (fun x => (⟨x, (q x).symm w⟩ : TotalSpace F V)) U)
  (hr : ∀ w : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
    (fun x => (⟨x, (r x).symm w⟩ : TotalSpace F V)) U)
  (J : Subgroup (F ≃ₗᵢ[ℝ] F)) {δ ε : ℝ}
  (hsep : ∀ a b : J, a ≠ b → δ ≤ ‖(a : F →L[ℝ] F) - (b : F →L[ℝ] F)‖)
  (hsmall : 2 * ε ≤ δ) (L : B → J)
  (hL : ∀ x ∈ U, ‖((q x).symm.trans (r x) : F →L[ℝ] F) - (L x : F →L[ℝ] F)‖ < ε)

include hq hr hsep hsmall hL in
/-- The subgroup labels of a smooth coframe transition are locally constant
on the actual domain, including when the label function is arbitrary outside. -/
theorem isLocallyConstant_coframe_label : IsLocallyConstant (fun x : U => L x) := by
  have ht := contMDiffOn_coframe_transition hq hr
  rw [inter_self] at ht
  have hc := (contMDiffOn_iff.mp ht).continuousOn
  exact J.isLocallyConstant_of_near_isometry hsep hsmall
    (fun x : U => (q x).symm.trans (r x)) hc.domRestrict (fun x : U => L x)
    (fun x => hL x x.property)

include hq hr hsep hsmall hL in
/-- Correcting a smooth coframe by its unique nearby subgroup label preserves
smoothness. The proof freezes the label locally using separation. -/
theorem contMDiffOn_coframe_corrected (w : F) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun x => (⟨x, ((q x).trans (L x : F ≃ₗᵢ[ℝ] F)).symm w⟩ : TotalSpace F V)) U := by
  have hlocal := isLocallyConstant_coframe_label q r hq hr J hsep hsmall L hL
  intro x hx
  have hl : ∀ᶠ y in 𝓝[U] x, L y = L x := by
    rw [nhdsWithin_eq_map_subtype_coe hx]
    exact hlocal.eventually_eq ⟨x, hx⟩
  apply (hq ((L x : F ≃ₗᵢ[ℝ] F).symm w) x hx).congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [hl] with y hy
  simp only [hy, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]

end LinearIsometryEquiv
