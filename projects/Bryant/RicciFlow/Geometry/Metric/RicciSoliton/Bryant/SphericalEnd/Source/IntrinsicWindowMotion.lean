/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedBandStage

/-! # Recentring a whole intrinsic cylinder window by a rigid motion -/
noncomputable section
open Set Function Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
variable (e : Euc 4 ≃ₗᵢ[ℝ] Euc 4) (a : ℝ) {W A : ℝ} (hfit : |a| + W ≤ A)

/-- The cylinder motion restricted between actual open windows. -/
def cylinderWindowMotion (z : cylinderWindow W) : cylinderWindow A :=
  ⟨roundCylinderDiffeomorph (n := 3) e a z.val,⟨mem_univ _,by
    have h : -W < z.val.2 ∧ z.val.2 < W := z.property.2
    rw [roundCylinderDiffeomorph_apply]
    exact ⟨by linarith [neg_abs_le a],by linarith [le_abs_self a]⟩⟩⟩

theorem cylinderWindowMotion_local :
    IsLocalDiffeomorph Ic Ic ∞ (cylinderWindowMotion e a hfit) := by
  intro z
  apply isLocalDiffeomorphAt_subtypeCodRestrict
  exact ((isLocalDiffeomorph_subtype_val (I := Ic) (cylinderWindow W)) z).comp
    (K := Ic) (P := RoundCylinder) ((roundCylinderDiffeomorph (n := 3) e a).isLocalDiffeomorph _)

theorem cylinderWindowMotion_pull (t : Iio (0 : ℝ)) :
    localPullMetric ((cylinderSliceMetric t).restrictOpen (cylinderWindow A))
        (cylinderWindowMotion e a hfit) (cylinderWindowMotion_local e a hfit) =
      (cylinderSliceMetric t).restrictOpen (cylinderWindow W) := by
  let H := cylinderSliceMetric t
  let T := roundCylinderDiffeomorph (n := 3) e a
  let F := cylinderWindowMotion e a hfit
  let hF := cylinderWindowMotion_local e a hfit
  let i := (Subtype.val : cylinderWindow W → RoundCylinder)
  let k := (Subtype.val : cylinderWindow A → RoundCylinder)
  let hi := isLocalDiffeomorph_subtype_val (I := Ic) (cylinderWindow W)
  let hk := isLocalDiffeomorph_subtype_val (I := Ic) (cylinderWindow A)
  calc
    _ = localPullMetric (localPullMetric H k hk) F hF := by rw [localPullMetric_subtype_val]
    _ = localPullMetric H (k ∘ F) (isLocalDiffeomorph_comp hk hF) :=
      localPullMetric_comp _ _ _ _ _ _
    _ = localPullMetric H (T ∘ i) (isLocalDiffeomorph_comp T.isLocalDiffeomorph hi) := rfl
    _ = localPullMetric (localPullMetric H T T.isLocalDiffeomorph) i hi :=
      (localPullMetric_comp _ _ _ _ _ _).symm
    _ = _ := by rw [localPull_cylinderSliceMetric_motion,localPullMetric_subtype_val]

/-- Compose the original partial chart with a cylinder isometry. -/
def movedCylinderChart (Φ : PartialDiffeomorph Ic I₄ RoundCylinder M ∞) :
    PartialDiffeomorph Ic I₄ RoundCylinder M ∞ :=
  (roundCylinderDiffeomorph (n := 3) e a).toPartialDiffeomorph.trans Φ

include hfit in
omit [IsManifold I₄ ∞ M] in
theorem cylinderWindow_subset_movedChart (Φ : PartialDiffeomorph Ic I₄ RoundCylinder M ∞)
    (hs : (cylinderWindow A : Set RoundCylinder) ⊆ Φ.source) :
    (cylinderWindow W : Set RoundCylinder) ⊆ (movedCylinderChart e a Φ).source := by
  intro z hz
  exact ⟨mem_univ _,hs (cylinderWindowMotion e a hfit ⟨z,hz⟩).property⟩

/-- Covariant errors in the recentered chart agree pointwise, in every order,
with the original errors at the moved points. -/
theorem metricDerivNorm_movedCylinderChart (g : SmoothRiemannianMetric I₄ M)
    (c : ℝ) (hc : 0 < c) (Φ : PartialDiffeomorph Ic I₄ RoundCylinder M ∞)
    (hs : (cylinderWindow A : Set RoundCylinder) ⊆ Φ.source) (t : Iio (0 : ℝ))
    (j : ℕ) (z : cylinderWindow W) :
    let L := (cylinderSliceMetric t).restrictOpen (cylinderWindow W)
    let L' := (cylinderSliceMetric t).restrictOpen (cylinderWindow A)
    metricDerivNorm j (markedWindowMetric g c hc (movedCylinderChart e a Φ) W
      (cylinderWindow_subset_movedChart e a hfit Φ hs)) L L z =
      metricDerivNorm j (markedWindowMetric g c hc Φ A hs) L' L'
        (cylinderWindowMotion e a hfit z) := by
  intro L L'
  let F := cylinderWindowMotion e a hfit
  let hF := cylinderWindowMotion_local e a hfit
  have heq : markedWindowMetric g c hc (movedCylinderChart e a Φ) W
      (cylinderWindow_subset_movedChart e a hfit Φ hs) =
      localPullMetric (markedWindowMetric g c hc Φ A hs) F hF := by
    let ψ := fun z : cylinderWindow A => Φ z.val
    have hψ : IsLocalDiffeomorph Ic I₄ ∞ ψ := fun z =>
      IsLocalDiffeomorphAt.comp (K := I₄) (M := cylinderWindow A) (N := RoundCylinder) (P := M)
        ((isLocalDiffeomorph_subtype_val (I := Ic) (cylinderWindow A)) z)
        (Φ.isLocalDiffeomorphAt Ic I₄ ∞ (hs z.property))
    exact (localPullMetric_comp (scaleMetric (c^2) (sq_pos_of_pos hc) g) ψ F hψ hF
      (isLocalDiffeomorph_comp hψ hF)).symm
  rw [heq,show L = _ from (cylinderWindowMotion_pull e a hfit t).symm]
  exact metricDerivNorm_localPullMetric _ _ _ _ _ _ _

end BryantBlueprint.SphericalEnd
