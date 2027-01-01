/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntrinsicFrameTransition

/-! # Smooth inverse-frame coordinates for the original tangent metric -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff
namespace Smoothability

/-- Polarization recovers inverse-frame coordinates in the actual positive metric. -/
theorem bilin_positiveCliffordFrame_inverse_coordinate
    {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hB : ∀ v w, B v w = B w v)
    (e : (realCliffordForm n 0).IsometryEquiv B.toQuadraticMap)
    (v : W) (i : Fin n) :
    e.symm v i = B (e (Pi.single i 1)) v := by
  have h := bilin_positiveCliffordFrame_coordinate B hB e i (e.symm v)
  simpa only [e.apply_symm_apply] using h.symm

namespace TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]

/-- A family of actual metric frames reads smooth original tangent vectors in
smooth coordinates whenever its original frame columns are smooth. -/
theorem contMDiff_inverseFrameCoordinates (s : TangentSpinLift I M) (β : A → M)
    (e : ∀ z, (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner (β z)).toBilinForm.toQuadraticMap))
    (v : ∀ z, TangentSpace I (β z))
    (he : ∀ i : Fin 4, ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F (β z) (e z (Pi.single i 1))))
    (hv : ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F (β z) (v z))) :
    ContMDiff IA 𝓘(ℝ, Fin 4 → ℝ) ∞ (fun z => (e z).symm (v z)) := by
  have hβ : ContMDiff IA I ∞ β :=
    (contMDiff_proj (TangentSpace I : M → Type)).comp hv
  apply contMDiff_pi_module_iff.mpr
  intro i
  have hi : ContMDiff IA 𝓘(ℝ) ∞
      (fun z => s.metric.inner (β z) (e z (Pi.single i 1)) (v z)) := by
    intro z
    have hpair : ContMDiffAt IA (I.prod 𝓘(ℝ)) ∞
        (fun a => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (β a)
          (s.metric.inner (β a) (e a (Pi.single i 1)) (v a))) z :=
      ((s.metric.contMDiff.comp hβ) z).clm_bundle_apply₂ (he i z) (hv z)
    simp only [contMDiffAt_totalSpace] at hpair
    exact hpair.2
  apply hi.congr
  intro z
  exact bilin_positiveCliffordFrame_inverse_coordinate
    (s.metric.inner (β z)).toBilinForm (s.metric.symm _) (e z) (v z) i

/-- The actual projected frame, transported only across its proved original base equality. -/
@[expose] def projectedFrameAt (s : TangentSpinLift I M) (p : s.TotalSpace)
    (x : M) (hp : p.proj = x) : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap) :=
  hp ▸ (s.frameProjection p).frame

/-- Transport across the base equality retains the literal original tangent evaluation. -/
theorem projectedFrameAt_evaluation (s : TangentSpinLift I M) (p : s.TotalSpace)
    (x : M) (hp : p.proj = x) (v : Fin 4 → ℝ) :
    TotalSpace.mk' F x (s.projectedFrameAt p x hp v) =
      (s.frameProjection p).evaluation.2 v := by
  subst x
  rfl

/-- Coordinates in an actual principal-frame family are smooth for smooth original
columns and tangent vectors. Only the original base equality is used for transport. -/
theorem contMDiff_projectedFrameCoordinates (s : TangentSpinLift I M)
    (p : A → s.TotalSpace) (β : A → M) (hp : ∀ z, (p z).proj = β z)
    (v : ∀ z, TangentSpace I (β z))
    (he : ∀ i : Fin 4, ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (s.frameProjection (p z)).evaluation.2 (Pi.single i 1)))
    (hv : ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F (β z) (v z))) :
    ContMDiff IA 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun z => (s.projectedFrameAt (p z) (β z) (hp z)).symm (v z)) := by
  apply s.contMDiff_inverseFrameCoordinates β
    (fun z => s.projectedFrameAt (p z) (β z) (hp z)) v _ hv
  intro i
  exact (he i).congr fun z =>
    s.projectedFrameAt_evaluation (p z) (β z) (hp z) (Pi.single i 1)

end TangentSpinLift
end Smoothability
