/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Topology.Manifold.CompactCutoff
import DifferentialGeometry.Bundle.SmoothScalarGerm
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import Mathlib.Tactic

/-! Complete bounded cutoffs of actual locally smooth gradients. -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/- The local-gradient argument is adapted from Bennett Chow's HarmonicMaps,
Geometry/Operator/LocalWeightedGradient.lean, revision
8272b825699ed16d599bd543e707e4014e5978ad. -/
private theorem local_gradient_smooth
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) :
    ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, gradFun g f x⟩ : TangentBundle I M)) U := by
  intro x hx
  obtain ⟨F, hF, heq⟩ := exists_smooth_germ hU hx hf
  have hgeq : (fun y => (⟨y, gradFun g F y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      (fun y => (⟨y, gradFun g f y⟩ : TangentBundle I M)) := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    simp only [gradFun, hy.mfderiv_eq (I := I) (I' := 𝓘(ℝ))]
    rfl
  exact ((gradFun_contMDiff_total g hF).contMDiffAt.congr_of_eventuallyEq
    hgeq.symm).contMDiffWithinAt

/-- A locally smooth vector field with a uniform bound has a complete smooth
cutoff agreeing near any compact subset of its domain. The same bound
holds globally for the actual cutoff vector field. -/
theorem exists_complete_bounded_vectorField_cutoff
    (g : SmoothRiemannianMetric I M) (Y : ∀ x : M, TangentSpace I x) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hY : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) U)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ U, Real.sqrt (g.inner x (Y x) (Y x)) ≤ C) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      HasCompactSupport (X : ∀ x, TangentSpace I x) ∧
      tsupport (X : ∀ x, TangentSpace I x) ⊆ U ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, X y = Y y) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ C) ∧
      ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X := by
  obtain ⟨β, hβ, hβc, hβU, hβrange, hβone⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I) hK hU hKU
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => β x • Y x,
      hβ.contMDiffOn.smul_section_of_tsupport hU hβU hY⟩
  have hs : tsupport (X : ∀ x, TangentSpace I x) ⊆ tsupport β :=
    tsupport_smul_subset_left β Y
  have hcompact : HasCompactSupport (X : ∀ x, TangentSpace I x) :=
    hβc.of_isClosed_subset (isClosed_tsupport _) hs
  refine ⟨X, hcompact, hs.trans hβU, ?_, ?_, ?_⟩
  · intro x hx
    filter_upwards [eventually_nhdsSet_iff_forall.mp hβone x hx] with y hy
    change β y • Y y = Y y
    rw [show β y = 1 from hy, one_smul]
  · intro x
    by_cases hx : x ∈ U
    · have heq : g.inner x (X x) (X x) =
          (β x) ^ 2 * g.inner x (Y x) (Y x) := by
        change g.inner x (β x • Y x) (β x • Y x) = _
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (hβrange x).1]
      exact (mul_le_mul_of_nonneg_right (hβrange x).2 (Real.sqrt_nonneg _)).trans
        (by simpa only [one_mul] using hbound x hx)
    · have hzero : β x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hβU h))
      change Real.sqrt (g.inner x (β x • Y x) (β x • Y x)) ≤ C
      simpa only [hzero, zero_smul, map_zero, Real.sqrt_zero] using hC
  · let : CompleteSpace E := FiniteDimensional.complete ℝ E
    exact DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport
      X X.contMDiff hcompact

/-- A locally smooth gradient with a uniform bound has a complete smooth
cutoff agreeing near any compact subset of its domain. The same bound
holds globally for the actual cutoff vector field. -/
theorem exists_complete_bounded_gradient_cutoff
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ x ∈ U, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ C) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      HasCompactSupport (X : ∀ x, TangentSpace I x) ∧
      tsupport (X : ∀ x, TangentSpace I x) ⊆ U ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, X y = gradFun g f y) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ C) ∧
      ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X :=
  exists_complete_bounded_vectorField_cutoff g (gradFun g f) hK hU hKU
    (local_gradient_smooth g hU hf) hC hgrad

end DifferentialGeometry.Geometry.Operator
