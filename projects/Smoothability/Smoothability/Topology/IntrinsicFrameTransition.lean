/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ActualTangentSpinLift
public import Smoothability.Topology.CocycleBundleDivision
public import Smoothability.Topology.SmoothSpecialOrthogonalRange
public import Smoothability.Topology.SpinProjectionLocalDiffeomorph
public import Smoothability.LinearAlgebra.PositiveCliffordFrameCoordinate

/-! # Smooth transitions between intrinsic frames in the same Spin cover

Actual continuous sections are compared by division in the original principal
total space. Polarization identifies the projected matrix entries with the given
metric on their original frame columns. Only these columns are required smooth;
the stored charts of the Spin structure are not assumed smooth.
-/

public section
noncomputable section
open Bundle TopologicalSpace TauCeti
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Smoothability

namespace TangentSpinLift

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V₄" => Fin 4 → ℝ
local notation "Q₄" => realCliffordForm 4 0
local notation "SpinFour" => spinGroup Q₄
local notation "SORange" => MonoidHom.range
  (QuadraticMap.specialOrthogonalToGeneralLinear (Q₄ : QuadraticForm ℝ V₄))
local notation "SOModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) SORange)

private def frameAt (s : TangentSpinLift I M) (p : s.TotalSpace) (x : M)
    (hp : p.proj = x) : (Q₄).IsometryEquiv ((s.metric.inner x).toBilinForm.toQuadraticMap) :=
  hp ▸ (s.frameProjection p).frame

private theorem frameAt_evaluation (s : TangentSpinLift I M) (p : s.TotalSpace)
    (x : M) (hp : p.proj = x) (v : V₄) :
    TotalSpace.mk' F x (frameAt s p x hp v) =
      (s.frameProjection p).evaluation.2 v := by
  subst x
  rfl

private theorem frameAt_rightTranslation (s : TangentSpinLift I M) (p : s.TotalSpace)
    (a : SpinFour) (x : M) (hp : p.proj = x) (v : V₄) :
    frameAt s (s.rightTranslation a p) x hp v = frameAt s p x hp (a • v) := by
  subst x
  exact s.frameProjection_rightTranslation p a v

variable {A : Type} [TopologicalSpace A]

/-- The transition from the first section's coordinates to the second section's
coordinates is the original right division of the second section into the first. -/
@[expose] def sectionTransition (s : TangentSpinLift I M)
    (p q : C(A, s.TotalSpace)) (h : ∀ z, (p z).proj = (q z).proj) : C(A, SpinFour) :=
  cechCocycleBundleDivisionOfMaps s.cover s.isCover s.spinTransitions s.spinCocycle
    q p (fun z => (h z).symm)

/-- Actual division retains the original right principal action and its order. -/
theorem sectionTransition_action (s : TangentSpinLift I M)
    (p q : C(A, s.TotalSpace)) (h : ∀ z, (p z).proj = (q z).proj) (z : A) :
    s.rightTranslation (s.sectionTransition p q h z) (q z) = p z :=
  cechCocycleBundleRightTranslation_divisionOfMaps
    s.cover s.isCover s.spinTransitions s.spinCocycle q p (fun z => (h z).symm) z

private theorem sectionTransition_matrix_entry (s : TangentSpinLift I M)
    (p q : C(A, s.TotalSpace)) (β : A → M)
    (hp : ∀ z, (p z).proj = β z) (hq : ∀ z, (q z).proj = β z)
    (z : A) (i j : Fin 4) :
    (QuadraticMap.specialOrthogonalToGeneralLinear Q₄
      ((CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom
        (s.sectionTransition p q (fun a => (hp a).trans (hq a).symm) z)) :
          Matrix (Fin 4) (Fin 4) ℝ) i j =
      s.metric.inner (β z)
        (frameAt s (q z) (β z) (hq z) (Pi.single i 1))
        (frameAt s (p z) (β z) (hp z) (Pi.single j 1)) := by
  let l := s.sectionTransition p q (fun a => (hp a).trans (hq a).symm)
  have hact := s.sectionTransition_action p q (fun a => (hp a).trans (hq a).symm) z
  have hframe : frameAt s (p z) (β z) (hp z) (Pi.single j 1) =
      frameAt s (q z) (β z) (hq z) (l z • Pi.single j 1) := by
    simpa only [l, hact] using
      frameAt_rightTranslation s (q z) (l z) (β z) (hq z) (Pi.single j 1)
  have hc := bilin_positiveCliffordFrame_coordinate
    (s.metric.inner (β z)).toBilinForm (s.metric.symm (β z))
    (frameAt s (q z) (β z) (hq z)) i (l z • Pi.single j 1)
  rw [← hframe] at hc
  simp only [QuadraticMap.specialOrthogonalToGeneralLinear_apply]
  rw [CliffordAlgebra.realCliffordSpinDoubleCoverZero_rightHom,
    CliffordAlgebra.coe_spinToSpecialOrthogonal_apply]
  simpa only [l, ContinuousLinearMap.toBilinForm_apply,
    CliffordAlgebra.spinGroup_smul_apply] using hc.symm

variable {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [ChartedSpace HA A]

/-- Original smooth intrinsic frame columns imply smooth ambient matrices for the
actual divided Spin sections, without any smoothness assumption on stored charts. -/
theorem contMDiff_sectionTransition_projected_matrix (s : TangentSpinLift I M)
    (p q : C(A, s.TotalSpace)) (β : A → M)
    (hp : ∀ z, (p z).proj = β z) (hq : ∀ z, (q z).proj = β z)
    (hps : ∀ i : Fin 4, ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (s.frameProjection (p z)).evaluation.2 (Pi.single i 1)))
    (hqs : ∀ i : Fin 4, ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (s.frameProjection (q z)).evaluation.2 (Pi.single i 1))) :
    ContMDiff IA 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) ∞ (fun z =>
      (QuadraticMap.specialOrthogonalToGeneralLinear Q₄
        ((CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom
          (s.sectionTransition p q (fun a => (hp a).trans (hq a).symm) z)) :
            Matrix (Fin 4) (Fin 4) ℝ)) := by
  have hp' (i : Fin 4) : ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F (β z) (frameAt s (p z) (β z) (hp z) (Pi.single i 1))) :=
    (hps i).congr (fun z => frameAt_evaluation s (p z) (β z) (hp z) (Pi.single i 1))
  have hq' (i : Fin 4) : ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F (β z) (frameAt s (q z) (β z) (hq z) (Pi.single i 1))) :=
    (hqs i).congr (fun z => frameAt_evaluation s (q z) (β z) (hq z) (Pi.single i 1))
  have hβ : ContMDiff IA I ∞ β :=
    (contMDiff_proj (TangentSpace I : M → Type)).comp (hp' 0)
  have hinner (i j : Fin 4) : ContMDiff IA 𝓘(ℝ) ∞ (fun z =>
      s.metric.inner (β z)
        (frameAt s (q z) (β z) (hq z) (Pi.single i 1))
        (frameAt s (p z) (β z) (hp z) (Pi.single j 1))) := by
    intro z
    have ht : ContMDiffAt IA (I.prod 𝓘(ℝ)) ∞
        (fun a => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (β a)
          (s.metric.inner (β a)
            (frameAt s (q a) (β a) (hq a) (Pi.single i 1))
            (frameAt s (p a) (β a) (hp a) (Pi.single j 1)))) z :=
      ((s.metric.contMDiff.comp hβ) z).clm_bundle_apply₂ (hq' i z) (hp' j z)
    simp only [contMDiffAt_totalSpace] at ht
    exact ht.2
  let L : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
    (LinearMap.id : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ).toContinuousLinearMap
  have hm : ContMDiff IA 𝓘(ℝ, Fin 4 → Fin 4 → ℝ) ∞ (fun z =>
      (fun i j => (QuadraticMap.specialOrthogonalToGeneralLinear Q₄
        ((CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom
          (s.sectionTransition p q (fun a => (hp a).trans (hq a).symm) z)) :
            Matrix (Fin 4) (Fin 4) ℝ) i j)) := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    apply contMDiff_pi_module_iff.mpr
    intro j
    apply (hinner i j).congr
    intro z
    exact sectionTransition_matrix_entry s p q β hp hq z i j
  exact L.contMDiff.comp hm

/-- The projected transition is smooth in the unchanged canonical SO range atlas. -/
theorem contMDiff_sectionTransition_projected_range (s : TangentSpinLift I M)
    (p q : C(A, s.TotalSpace)) (β : A → M)
    (hp : ∀ z, (p z).proj = β z) (hq : ∀ z, (q z).proj = β z)
    (hps : ∀ i : Fin 4, ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (s.frameProjection (p z)).evaluation.2 (Pi.single i 1)))
    (hqs : ∀ i : Fin 4, ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (s.frameProjection (q z)).evaluation.2 (Pi.single i 1))) :
    ContMDiff IA 𝓘(ℝ, SOModel) ∞ (fun z =>
      (QuadraticMap.specialOrthogonalToGeneralLinear (Q₄ : QuadraticForm ℝ V₄)).rangeRestrict
        ((CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom
          (s.sectionTransition p q (fun a => (hp a).trans (hq a).symm) z))) := by
  apply contMDiff_specialOrthogonalRange_of_matrix 4
  exact s.contMDiff_sectionTransition_projected_matrix p q β hp hq hps hqs

/-- The same divided transition is smooth after the fixed identification with the
canonical Spin range; its original group element and principal action are retained. -/
theorem contMDiff_sectionTransition_range (s : TangentSpinLift I M)
    (p q : C(A, s.TotalSpace)) (β : A → M)
    (hp : ∀ z, (p z).proj = β z) (hq : ∀ z, (q z).proj = β z)
    (hps : ∀ i : Fin 4, ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (s.frameProjection (p z)).evaluation.2 (Pi.single i 1)))
    (hqs : ∀ i : Fin 4, ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (s.frameProjection (q z)).evaluation.2 (Pi.single i 1))) :
    ContMDiff IA 𝓘(ℝ, LieSubalgebra.toSubmodule
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CliffordAlgebra Q₄))
        (MonoidHom.range (spinGroup.toUnits (Q := Q₄))))) ∞
      (fun z => TauCeti.CliffordAlgebra.realCliffordSpinContinuousMulEquivUnitsRange 4
        (s.sectionTransition p q (fun a => (hp a).trans (hq a).symm) z)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_originalSpinLift 4
    (s.sectionTransition p q (fun a => (hp a).trans (hq a).symm)).continuous.continuousOn
    (s.contMDiff_sectionTransition_projected_range p q β hp hq hps hqs).contMDiffOn

end TangentSpinLift
end Smoothability
