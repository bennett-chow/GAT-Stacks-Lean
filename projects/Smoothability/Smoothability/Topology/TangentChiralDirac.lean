/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDiracRegularity
public import Smoothability.Topology.TangentSpinConnectionChirality

/-! # Genuine restrictions of the original Dirac operator to chiral spinors

The projections define total operators. On differentiable original sections,
the full Dirac output already lies in the opposite original eigenspace.
-/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance chiralDiracFiberBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance chiralDiracRealVectorBundle :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance chiralDiracSmoothVectorBundle : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance chiralDiracPositiveFiberBundle :
    FiberBundle E(1) (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
local instance chiralDiracNegativeFiberBundle : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber :=
  s.chiralSpinorSmoothAtlas (-1)

/-- The original positive chiral Dirac operator, using the actual inclusion and projection. -/
@[expose] def positiveSpinorDirac (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y) (x : M) :
    (s.chiralSpinorCore (-1)).Fiber x :=
  (s.negativeSpinorProjection ⟨x, s.spinorDirac
    (fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2) x⟩).2

private theorem spinConnection_positive_mem (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace)) x)
    (v : TangentSpace I x) :
    s.spinConnection (fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2) x v ∈ E(1) := by
  have hfull := (s.contMDiff_positiveSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have h := s.spinConnection_positiveProjection x
    (fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2) hfull v
  change s.spinConnection (fun y =>
    (positiveChiralProjection ((id (α := E(1)) (ψ y)) : S) : S)) x v =
    (positiveChiralProjection
      (s.spinConnection (fun y => ((id (α := E(1)) (ψ y)) : S)) x v) : S) at h
  simp only [positiveChiralProjection_self] at h
  change s.spinConnection (fun y => ((id (α := E(1)) (ψ y)) : S)) x v ∈ E(1)
  rw [h]
  exact (positiveChiralProjection _).property

/-- The full original Dirac output ALREADY lies in the opposite chiral fibre.
Thus the projected definition is a genuine restriction, with no discarded component. -/
theorem positiveSpinorDirac_inclusion (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace)) x) :
    s.chiralSpinorInclusion (-1) ⟨x, s.positiveSpinorDirac ψ x⟩ =
      (⟨x, s.spinorDirac (fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2) x⟩ :
        s.spinorCore.TotalSpace) := by
  let φ : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2
  have hmem : s.spinorDirac φ x ∈ E((-1)) := by
    rw [s.spinorDirac_inChart x x (s.smoothFrameLiftCover.mem_cover x) φ]
    apply Submodule.sum_mem
    intro i _
    let v := s.smoothFrameLiftCover.frameColumn x i x
    have hnabla := s.spinConnection_positive_mem x ψ hψ v
    change (-Complex.I) • s.tangentSymbolFiber x v (s.spinConnection φ x v) ∈ E((-1))
    apply Submodule.smul_mem
    exact (s.positiveTangentSymbol x v ⟨s.spinConnection φ x v, hnabla⟩).property
  have h := congrArg (fun z : E((-1)) =>
    (⟨x, (z : S)⟩ : s.spinorCore.TotalSpace))
    (negativeChiralProjection_self (⟨s.spinorDirac φ x, hmem⟩ : E((-1))))
  exact h

/-- Smooth original positive sections have smooth original opposite-chirality Dirac output. -/
theorem contMDiff_positiveSpinorDirac (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, E(1))) ∞
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace))) :
    ContMDiff I (I.prod 𝓘(ℝ, E((-1)))) ∞
      (fun y => (⟨y, s.positiveSpinorDirac ψ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace)) :=
  s.contMDiff_negativeSpinorProjection.comp
    (s.contMDiff_spinorDirac _ (s.contMDiff_positiveSpinorInclusion.comp hψ))

/-- The actual chiral quaternionic symmetries intertwine the SAME restricted operator. -/
theorem positiveSpinorDirac_quaternionic (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace)) x) :
    s.positiveSpinorDirac (fun y => s.positiveSpinorQuaternionicFiber y (ψ y)) x =
      s.negativeSpinorQuaternionicFiber x (s.positiveSpinorDirac ψ x) := by
  have hfull := (s.contMDiff_positiveSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have h := congrArg (fun z : s.spinorCore.Fiber x => negativeChiralProjection z)
    (s.spinorDirac_quaternionic x
      (fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2) hfull)
  exact h.trans (negativeChiralProjection_quaternionic _)


/-- The original negative chiral Dirac operator, using the actual inclusion and projection. -/
@[expose] def negativeSpinorDirac (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y) (x : M) :
    (s.chiralSpinorCore 1).Fiber x :=
  (s.positiveSpinorProjection ⟨x, s.spinorDirac
    (fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2) x⟩).2

private theorem spinConnection_negative_mem (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace)) x)
    (v : TangentSpace I x) :
    s.spinConnection (fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2) x v ∈ E((-1)) := by
  have hfull := (s.contMDiff_negativeSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have h := s.spinConnection_negativeProjection x
    (fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2) hfull v
  change s.spinConnection (fun y =>
    (negativeChiralProjection ((id (α := E((-1))) (ψ y)) : S) : S)) x v =
    (negativeChiralProjection
      (s.spinConnection (fun y => ((id (α := E((-1))) (ψ y)) : S)) x v) : S) at h
  simp only [negativeChiralProjection_self] at h
  change s.spinConnection (fun y => ((id (α := E((-1))) (ψ y)) : S)) x v ∈ E((-1))
  rw [h]
  exact (negativeChiralProjection _).property

/-- The full original Dirac output ALREADY lies in the opposite chiral fibre.
Thus the projected definition is a genuine restriction, with no discarded component. -/
theorem negativeSpinorDirac_inclusion (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace)) x) :
    s.chiralSpinorInclusion 1 ⟨x, s.negativeSpinorDirac ψ x⟩ =
      (⟨x, s.spinorDirac (fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2) x⟩ :
        s.spinorCore.TotalSpace) := by
  let φ : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2
  have hmem : s.spinorDirac φ x ∈ E(1) := by
    rw [s.spinorDirac_inChart x x (s.smoothFrameLiftCover.mem_cover x) φ]
    apply Submodule.sum_mem
    intro i _
    let v := s.smoothFrameLiftCover.frameColumn x i x
    have hnabla := s.spinConnection_negative_mem x ψ hψ v
    change (-Complex.I) • s.tangentSymbolFiber x v (s.spinConnection φ x v) ∈ E(1)
    apply Submodule.smul_mem
    exact (s.negativeTangentSymbol x v ⟨s.spinConnection φ x v, hnabla⟩).property
  have h := congrArg (fun z : E(1) =>
    (⟨x, (z : S)⟩ : s.spinorCore.TotalSpace))
    (positiveChiralProjection_self (⟨s.spinorDirac φ x, hmem⟩ : E(1)))
  exact h

/-- Smooth original negative sections have smooth original opposite-chirality Dirac output. -/
theorem contMDiff_negativeSpinorDirac (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, E((-1)))) ∞
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace))) :
    ContMDiff I (I.prod 𝓘(ℝ, E(1))) ∞
      (fun y => (⟨y, s.negativeSpinorDirac ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace)) :=
  s.contMDiff_positiveSpinorProjection.comp
    (s.contMDiff_spinorDirac _ (s.contMDiff_negativeSpinorInclusion.comp hψ))

/-- The actual chiral quaternionic symmetries intertwine the SAME restricted operator. -/
theorem negativeSpinorDirac_quaternionic (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace)) x) :
    s.negativeSpinorDirac (fun y => s.negativeSpinorQuaternionicFiber y (ψ y)) x =
      s.positiveSpinorQuaternionicFiber x (s.negativeSpinorDirac ψ x) := by
  have hfull := (s.contMDiff_negativeSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have h := congrArg (fun z : s.spinorCore.Fiber x => positiveChiralProjection z)
    (s.spinorDirac_quaternionic x
      (fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2) hfull)
  exact h.trans (positiveChiralProjection_quaternionic _)


/-- Constant complex scalars commute with the actual positive chiral operator
on original differentiable sections. -/
theorem positiveSpinorDirac_complex_smul (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace)) x) (z : ℂ) :
    s.positiveSpinorDirac (fun y => z • ψ y) x = z • s.positiveSpinorDirac ψ x := by
  have hfull := (s.contMDiff_positiveSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have h := congrArg (fun w : s.spinorCore.Fiber x => negativeChiralProjection w)
    (s.spinorDirac_complex_smul x
      (fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2) hfull z)
  exact h.trans (negativeChiralProjection.map_smul z _)

/-- Additivity of the actual positive chiral operator retains the differentiability
of BOTH original input sections. -/
theorem positiveSpinorDirac_add (x : M)
    (ψ φ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => (⟨y, φ y⟩ : (s.chiralSpinorCore 1).TotalSpace)) x) :
    s.positiveSpinorDirac (fun y => ψ y + φ y) x =
      s.positiveSpinorDirac ψ x + s.positiveSpinorDirac φ x := by
  have hfullψ := (s.contMDiff_positiveSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have hfullφ := (s.contMDiff_positiveSpinorInclusion.mdifferentiableAt (by simp)).comp x hφ
  have h := congrArg (fun w : s.spinorCore.Fiber x => negativeChiralProjection w)
    (s.spinorDirac_add x
      (fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2)
      (fun y => (s.chiralSpinorInclusion 1 ⟨y, φ y⟩).2) hfullψ hfullφ)
  exact h.trans (negativeChiralProjection.map_add _ _)

/-- Constant complex scalars commute with the actual negative chiral operator
on original differentiable sections. -/
theorem negativeSpinorDirac_complex_smul (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace)) x) (z : ℂ) :
    s.negativeSpinorDirac (fun y => z • ψ y) x = z • s.negativeSpinorDirac ψ x := by
  have hfull := (s.contMDiff_negativeSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have h := congrArg (fun w : s.spinorCore.Fiber x => positiveChiralProjection w)
    (s.spinorDirac_complex_smul x
      (fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2) hfull z)
  exact h.trans (positiveChiralProjection.map_smul z _)

/-- Additivity of the actual negative chiral operator retains the differentiability
of BOTH original input sections. -/
theorem negativeSpinorDirac_add (x : M)
    (ψ φ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => (⟨y, φ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace)) x) :
    s.negativeSpinorDirac (fun y => ψ y + φ y) x =
      s.negativeSpinorDirac ψ x + s.negativeSpinorDirac φ x := by
  have hfullψ := (s.contMDiff_negativeSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have hfullφ := (s.contMDiff_negativeSpinorInclusion.mdifferentiableAt (by simp)).comp x hφ
  have h := congrArg (fun w : s.spinorCore.Fiber x => positiveChiralProjection w)
    (s.spinorDirac_add x
      (fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2)
      (fun y => (s.chiralSpinorInclusion (-1) ⟨y, φ y⟩).2) hfullψ hfullφ)
  exact h.trans (positiveChiralProjection.map_add _ _)

end Smoothability.TangentSpinLift
