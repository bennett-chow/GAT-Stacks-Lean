/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.NormalField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Extending the transported angular fields across the core

Following Law, §3.1, start with the pushforward of the linear rotation in the
given normal-flow chart and cut it off in the height variable. The extension
works for every linear generator in this same chart.
-/

noncomputable section
open Bundle Manifold Filter Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator

namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- A globally smooth lift of a linear angular generator; its cutoff depends only on
the soliton potential, and its coordinate expression is exactly the generator on the end. -/
theorem exists_smooth_rotation_lift (K : Euc 4 →L[ℝ] Euc 4) :
    ∃ U : Vec, (∀ y, f y ≤ C.start + 1 → U y = 0) ∧
      ∀ x : Euc 4, C.start + 2 ≤ ‖x‖ → C.chartField U x = K x := by
  let V : (p : Euc 4) → TangentSpace I₄ p := fun x => K x
  let W := VectorField.mpullback I₄ I₄ C.chart.symm V
  let χ := fun y : M => Real.smoothTransition (f y - (C.start + 1))
  have hχ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp (f.contMDiff.sub contMDiff_const)
  have hs : tsupport χ ⊆ C.chart.target := by
    rw [C.target_eq]
    have hh : Function.support χ ⊆ {y | C.start + 1 ≤ f y} := by
      intro y hy
      change C.start + 1 ≤ f y
      by_contra! hn
      apply hy
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    exact (closure_minimal hh (isClosed_le continuous_const f.contMDiff.continuous)).trans
      fun y hy => by change C.start < f y; change C.start + 1 ≤ f y at hy; linarith
  have hW : ContMDiffOn I₄ (ModelWithCorners.prod I₄ I₄) ∞ (T% W) C.chart.target := by
    intro y hy
    have hV : ContMDiffAt I₄ (ModelWithCorners.prod I₄ I₄) ∞ (T% V) (C.chart.symm y) :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mpr K.contDiff.contDiffAt
    exact (hV.mpullback_vectorField_preimage
      (C.chart.symm.contMDiffOn.contMDiffAt (C.chart.open_target.mem_nhds hy))
      ((C.chart.symm.isLocalDiffeomorphAt I₄ I₄ ∞ hy).isInvertible_mfderiv (by simp))
      (by simp)).contMDiffWithinAt
  let U : Vec := ⟨χ • W, hχ.contMDiffOn.smul_section_of_tsupport C.chart.open_target hs hW⟩
  refine ⟨U, ?_, ?_⟩
  · intro y hy
    change Real.smoothTransition (f y - (C.start + 1)) • W y = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  intro x hx
  have hx' : x ∈ C.chart.source := by rw [C.source_eq]; change C.start < ‖x‖; linarith
  have hinv := (C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx').isInvertible_mfderiv (by simp)
  apply hinv.inverse_apply_eq.mpr
  change χ (C.chart x) • W (C.chart x) = _
  have hone : χ (C.chart x) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [C.potential_eq _ hx']
    linarith
  rw [hone, one_smul]
  have hinv' := (C.chart.symm.isLocalDiffeomorphAt I₄ I₄ ∞
    (C.chart.map_source hx')).isInvertible_mfderiv (by simp)
  apply hinv'.inverse_apply_eq.mpr
  have he : (C.chart.symm ∘ C.chart : Euc 4 → Euc 4) =ᶠ[𝓝 x] id := by
    filter_upwards [C.chart.open_source.mem_nhds hx'] with z hz using C.chart.left_inv hz
  have he' := mfderiv_comp_apply x
    (C.chart.symm.mdifferentiableAt (by simp) (C.chart.map_source hx'))
    (C.chart.mdifferentiableAt (by simp) hx') (K x)
  rw [he.mfderiv_eq (I := I₄) (I' := I₄), mfderiv_id] at he'
  have hv : mfderiv I₄ I₄ C.chart.symm (C.chart x) (mfderiv I₄ I₄ C.chart x (K x)) = K x :=
    he'.symm
  change K (C.chart.symm (C.chart x)) = _
  exact (congrArg K (C.chart.left_inv hx')).trans hv.symm

end BryantBlueprint.NormalEndChart
