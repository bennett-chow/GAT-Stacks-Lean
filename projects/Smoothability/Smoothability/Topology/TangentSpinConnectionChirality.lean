/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinConnectionQuaternionic
public import Smoothability.LinearAlgebra.SpinDifferentialProjection

/-! # Parallel original chiral projections for the actual spinor connection -/

public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private theorem spinConnection_commutes_of_coordinates
    (P : ∀ y, s.spinorCore.Fiber y → s.spinorCore.Fiber y) (L : S →L[ℝ] S)
    (hcoord : ∀ a y, y ∈ s.smoothFrameLiftCover.cover a → ∀ w : s.spinorCore.Fiber y,
      (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (P y w) =
        L ((s.spinorConnectionChart a).continuousLinearMapAt ℝ y w))
    (hΓ : ∀ a y (hy : y ∈ s.smoothFrameLiftCover.cover a) (u : TangentSpace I y) (w : S),
      s.smoothFrameLiftCover.spinConnectionLocal a y hy u (L w) =
        L (s.smoothFrameLiftCover.spinConnectionLocal a y hy u w))
    (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x)
    (hPψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (P y (ψ y))) x) (v : TangentSpace I x) :
    s.spinConnection (fun y => P y (ψ y)) x v = P x (s.spinConnection ψ x v) := by
  let e := s.spinorConnectionChart x
  have hx := s.smoothFrameLiftCover.mem_cover x
  let q := fun y => e.continuousLinearMapAt ℝ y (ψ y)
  let qP := fun y => e.continuousLinearMapAt ℝ y (P y (ψ y))
  have hq : MDifferentiableAt I 𝓘(ℝ, S) q x := by
    apply ((e.mdifferentiableAt_section_iff I ψ hx).mp hψ).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy (ψ y)
  have heq : qP =ᶠ[𝓝 x] fun y => L (q y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact hcoord x y hy (ψ y)
  have hcomp : HasMFDerivAt I 𝓘(ℝ, S) (fun y => L (q y)) x
      (L.comp (mvfderiv I q x)) :=
    HasMFDerivAt.comp (x := x) (f := q) (g := L) (g' := L)
      (ContinuousLinearMap.hasMFDerivAt L) hq.hasMFDerivAt
  have hd : mvfderiv I qP x v = L (mvfderiv I q x v) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, (hcomp.congr_of_eventuallyEq heq).mfderiv]
    rfl
  have hR (w : S) : e.symmL ℝ x (L w) = P x (e.symmL ℝ x w) := by
    have h := hcoord x x hx (e.symmL ℝ x w)
    rw [Bundle.Trivialization.continuousLinearMapAt_symmL _ hx] at h
    exact (congrArg (e.symmL ℝ x) h.symm).trans (e.symmL_continuousLinearMapAt hx _)
  rw [s.spinConnection_eq_inChart x x hx _ hPψ, s.spinConnection_eq_inChart x x hx ψ hψ,
    s.spinConnectionInChart_apply x x hx _ hPψ v, s.spinConnectionInChart_apply x x hx ψ hψ v]
  change e.symmL ℝ x (mvfderiv I qP x v +
      s.smoothFrameLiftCover.spinConnectionLocal x x hx v (qP x)) =
    P x (e.symmL ℝ x (mvfderiv I q x v +
      s.smoothFrameLiftCover.spinConnectionLocal x x hx v (q x)))
  have hqx : qP x = L (q x) := hcoord x x hx (ψ x)
  rw [hd, hqx, hΓ, ← map_add L, hR]

private theorem spinorConnectionChart_positiveProjection (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (w : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
        (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, w⟩)).2 =
      (positiveChiralProjection ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) : S) := by
  have h := congrArg Prod.snd (cechRepresentationTrivializationOfSection_map
    s.cover s.spinTransitions s.spinCocycle s.isCover spinLinearRepresentation
    spinLinearRepresentation (s.smoothFrameLiftCover.cover a)
    (s.smoothFrameLiftCover.localSection a) (s.smoothFrameLiftCover.localSection_proj a)
    (fun p => s.chiralSpinorInclusion 1 (s.positiveSpinorProjection p))
    (fun z => (positiveChiralProjection z : S))
    (fun z w =>
      (congrArg (s.chiralSpinorInclusion 1)
        (s.positiveSpinorProjection_evaluation (s.smoothFrameLiftCover.localSection a z) w)).trans
        (s.chiralSpinorInclusion_evaluation 1 (s.smoothFrameLiftCover.localSection a z)
          (positiveChiralProjection w)))
    (⟨x, w⟩ : s.spinorCore.TotalSpace) hx)
  change (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
      (id (α := s.spinorCore.Fiber x)
        (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, w⟩)).2) =
    (positiveChiralProjection ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) : S)
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (s.spinorConnectionChart a) hx (id (α := s.spinorCore.Fiber x)
      (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, w⟩)).2),
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (s.spinorConnectionChart a) hx w]
  exact h

private theorem spinorConnectionChart_negativeProjection (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (w : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
        (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, w⟩)).2 =
      (negativeChiralProjection ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) : S) := by
  have h := congrArg Prod.snd (cechRepresentationTrivializationOfSection_map
    s.cover s.spinTransitions s.spinCocycle s.isCover spinLinearRepresentation
    spinLinearRepresentation (s.smoothFrameLiftCover.cover a)
    (s.smoothFrameLiftCover.localSection a) (s.smoothFrameLiftCover.localSection_proj a)
    (fun p => s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection p))
    (fun z => (negativeChiralProjection z : S))
    (fun z w =>
      (congrArg (s.chiralSpinorInclusion (-1))
        (s.negativeSpinorProjection_evaluation (s.smoothFrameLiftCover.localSection a z) w)).trans
        (s.chiralSpinorInclusion_evaluation (-1) (s.smoothFrameLiftCover.localSection a z)
          (negativeChiralProjection w)))
    (⟨x, w⟩ : s.spinorCore.TotalSpace) hx)
  change (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
      (id (α := s.spinorCore.Fiber x)
        (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, w⟩)).2) =
    (negativeChiralProjection ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) : S)
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (s.spinorConnectionChart a) hx (id (α := s.spinorCore.Fiber x)
      (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, w⟩)).2),
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (s.spinorConnectionChart a) hx w]
  exact h

/-- The original positive projection followed by its actual inclusion is parallel.
No differentiated projection or preservation assumption is supplied by the caller. -/
theorem spinConnection_positiveProjection (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) (v : TangentSpace I x) :
    s.spinConnection (fun y =>
      (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨y, ψ y⟩)).2) x v =
    (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, s.spinConnection ψ x v⟩)).2 := by
  let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
  let P : ∀ y, s.spinorCore.Fiber y → s.spinorCore.Fiber y := fun y w =>
    (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨y, w⟩)).2
  let L : S →L[ℝ] S :=
    (((E(1)).subtypeL).comp positiveChiralProjection.toContinuousLinearMap).restrictScalars ℝ
  have hPψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (P y (ψ y))) x :=
    ((s.contMDiff_positiveSpinorInclusion.comp
      s.contMDiff_positiveSpinorProjection).mdifferentiableAt (by simp)).comp x hψ
  apply s.spinConnection_commutes_of_coordinates P L
    (fun a y hy w => s.spinorConnectionChart_positiveProjection a y hy w) _ x ψ hψ hPψ v
  intro a y hy u w
  exact spinLinearRepresentationDifferential_positiveChiralProjection _ w

/-- The original negative projection and inclusion are parallel for the SAME connection. -/
theorem spinConnection_negativeProjection (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) (v : TangentSpace I x) :
    s.spinConnection (fun y =>
      (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨y, ψ y⟩)).2) x v =
    (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, s.spinConnection ψ x v⟩)).2 := by
  let _ : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber := s.chiralSpinorSmoothAtlas (-1)
  let P : ∀ y, s.spinorCore.Fiber y → s.spinorCore.Fiber y := fun y w =>
    (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨y, w⟩)).2
  let L : S →L[ℝ] S :=
    (((E(-1)).subtypeL).comp negativeChiralProjection.toContinuousLinearMap).restrictScalars ℝ
  have hPψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (P y (ψ y))) x :=
    ((s.contMDiff_negativeSpinorInclusion.comp
      s.contMDiff_negativeSpinorProjection).mdifferentiableAt (by simp)).comp x hψ
  apply s.spinConnection_commutes_of_coordinates P L
    (fun a y hy w => s.spinorConnectionChart_negativeProjection a y hy w) _ x ψ hψ hPψ v
  intro a y hy u w
  exact spinLinearRepresentationDifferential_negativeChiralProjection _ w

end Smoothability.TangentSpinLift
