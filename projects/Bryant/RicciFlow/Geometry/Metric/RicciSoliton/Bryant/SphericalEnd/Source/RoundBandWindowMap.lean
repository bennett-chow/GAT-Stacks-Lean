/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBandRecenter
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedIntrinsicWindows
import RicciFlow.Geometry.Metric.Convergence.DerivativeNorm.LocalDiffeomorphPortHGI
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! # Intrinsic derivative norms under moving marked whole-band coordinates -/
set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)

variable (e : Euc 4 ≃ₗᵢ[ℝ] Euc 4) (a : ℝ) {W A : ℝ} (hfit : |a| + W ≤ A)

/-- Restrict the translated and rotated logarithmic polar coordinate to a fixed
source window. The margin guarantees it lies in the target open band. -/
def markedBandCoordinate (z : cylinderWindow W) : roundBandOpen (-A) A :=
  ⟨roundPolarMap (roundCylinderDiffeomorph (n := 3) e a z.val),⟨_,⟨mem_univ _,by
    have h : -W < z.val.2 ∧ z.val.2 < W := z.property.2
    rw [roundCylinderDiffeomorph_apply]
    exact ⟨by linarith [neg_abs_le a],by linarith [le_abs_self a]⟩⟩,rfl⟩⟩

theorem markedBandCoordinate_local :
    IsLocalDiffeomorph Ic I₄ ∞ (markedBandCoordinate e a hfit) := by
  intro z
  apply isLocalDiffeomorphAt_subtypeCodRestrict
  exact ((isLocalDiffeomorph_subtype_val (I := Ic) (cylinderWindow W)) z).comp (K := I₄)
    (P := Euc 4) (((roundCylinderDiffeomorph (n := 3) e a).isLocalDiffeomorph z.val).comp
      (K := I₄) (P := Euc 4) (roundPolarMap_localDiffeomorph _))

/-- The translated, rotated, and polar-marked limiting metric pulls back to the
same fixed product on the smaller window. Its normalization is the physical time. -/
theorem markedBandCoordinate_roundMetric (t : Iio (0 : ℝ)) :
    localPullMetric (roundBandMetric t (-A) A) (markedBandCoordinate e a hfit)
      (markedBandCoordinate_local e a hfit) = (cylinderSliceMetric t).restrictOpen
        (cylinderWindow W) := by
  let F := markedBandCoordinate e a hfit
  let ψ (p : roundBandOpen (-A) A) := roundPolarDiffeomorph.symm p.val
  have hψ := isLocalDiffeomorph_restrict_open (roundBandOpen (-A) A)
    (roundBandInverse_isLocalDiffeomorphOn (-A) A)
  let T := roundCylinderDiffeomorph (n := 3) e a
  let i := (Subtype.val : cylinderWindow W → RoundCylinder)
  have hi := isLocalDiffeomorph_subtype_val (I := Ic) (cylinderWindow W)
  have heq : ψ ∘ F = T ∘ i := funext fun z =>
    roundPolarDiffeomorph.left_inv (mem_univ (T z.val))
  change localPullMetric (localPullMetric _ ψ hψ) F _ = _
  let hf := markedBandCoordinate_local e a hfit
  rw [localPullMetric_comp _ ψ F hψ hf (isLocalDiffeomorph_comp hψ hf)]
  have hloc := isLocalDiffeomorph_comp T.isLocalDiffeomorph hi
  calc
    _ = localPullMetric (cylinderSliceMetric t) (T ∘ i) hloc := by
      congr 1
    _ = localPullMetric (localPullMetric (cylinderSliceMetric t) T T.isLocalDiffeomorph) i hi := by
      exact (localPullMetric_comp _ T i T.isLocalDiffeomorph hi hloc).symm
    _ = _ := by rw [localPull_cylinderSliceMetric_motion,localPullMetric_subtype_val]

/-- Intrinsic derivative errors on each moving reparametrization are exactly the
original tensor errors evaluated at the rotated and translated point. -/
theorem metricDerivNorm_markedBandCoordinate (t : Iio (0 : ℝ))
    (G : SmoothRiemannianMetric I₄ (roundBandOpen (-A) A)) (j : ℕ) (z : cylinderWindow W) :
    let H := (cylinderSliceMetric t).restrictOpen (cylinderWindow W)
    metricDerivNorm j (localPullMetric G (markedBandCoordinate e a hfit)
      (markedBandCoordinate_local e a hfit)) H H z =
      metricDerivNorm j G (roundBandMetric t (-A) A) (roundBandMetric t (-A) A)
        (markedBandCoordinate e a hfit z) := by
  intro H
  rw [show H = _ from (markedBandCoordinate_roundMetric e a hfit t).symm]
  exact metricDerivNorm_localPullMetric _ _ _ _ _ _ _

end BryantBlueprint.SphericalEnd
