/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedMarkedSlice
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Round cylinder motions on connected components of the metric-only tangent's regular charts -/
noncomputable section
open Set Filter Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

/-- The ambient rotation and affine axial isometry of a metric slice. -/
structure RoundMotion where
  rotation : Euc 4 ≃ₗᵢ[ℝ] Euc 4
  sign : ℝ
  sign_eq : sign = 1 ∨ sign = -1
  shift : ℝ

namespace RoundMotion
def angular (A : RoundMotion) (x : RoundLink) : RoundLink :=
  ⟨A.rotation x,mem_sphere_zero_iff_norm.mpr ((A.rotation.norm_map _).trans
    (norm_eq_of_mem_sphere x))⟩

def map (A : RoundMotion) (p : RoundCylinder) : RoundCylinder :=
  (A.angular p.1,A.sign*p.2 + A.shift)

def relative (A B : RoundMotion) : RoundMotion :=
  ⟨B.rotation.trans A.rotation.symm,A.sign*B.sign,by
    rcases A.sign_eq with h | h <;> rcases B.sign_eq with e | e <;> simp [h,e],
    A.sign*(B.shift-A.shift)⟩

theorem map_relative (A B : RoundMotion) (p : RoundCylinder) :
    A.map ((A.relative B).map p) = B.map p := by
  apply Prod.ext
  · apply Subtype.ext
    exact A.rotation.apply_symm_apply _
  · change A.sign * ((A.sign * B.sign) * p.2 + A.sign * (B.shift-A.shift)) + A.shift = _
    rcases A.sign_eq with h | h <;> simp [map,h] <;> ring

theorem length_map (A : RoundMotion) (t : Iio (0 : ℝ)) (p q : RoundCylinder) :
    roundCylinderLength t (A.map p) (A.map q) = roundCylinderLength t p q := by
  apply (sq_eq_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp
  change roundCylinderLength t (A.map p) (A.map q) ^ 2 = roundCylinderLength t p q ^ 2
  rw [roundCylinderLength_sq,roundCylinderLength_sq]
  have hang : sphereAngle (A.map p).1 (A.map q).1 = sphereAngle p.1 q.1 := by
    simp only [map,angular,sphereAngle,LinearIsometryEquiv.inner_map_map]
  rw [hang]
  change _ + ((A.sign*p.2+A.shift)-(A.sign*q.2+A.shift))^2 = _
  rcases A.sign_eq with h | h <;> rw [h] <;> ring

theorem length_relative (A B : RoundMotion) (t : Iio (0 : ℝ)) (p q : RoundCylinder) :
    roundCylinderLength t (A.map p) (B.map q) =
      roundCylinderLength t p ((A.relative B).map q) := by
  rw [← A.length_map t p ((A.relative B).map q), A.map_relative]

end RoundMotion
end BryantBlueprint.SphericalEnd

namespace BryantBlueprint
open SphericalEnd
universe u
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- A single model motion works simultaneously for all points of a
chosen component, with no prescribed gauge between the time markings. -/
theorem regularChart_exists_roundMotion (hq : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry V)
    (φ : V.flow.RegularChart) (p : φ.Carrier) {a b t s : ℝ} (hb : b ≤ 0)
    (hslab : Icc a b ⊆ φ.times) (ht : t ∈ Ioo a b) (hs : s ∈ Ioo a b)
    (θ : RoundSliceMarking V t) (η : RoundSliceMarking V s) :
    ∃ A : RoundMotion, ∀ x ∈ connectedComponent p,
      A.map (θ.equiv (φ.slice ⟨t,hslab (Ioo_subset_Icc_self ht)⟩ x)) =
        η.equiv (φ.slice ⟨s,hslab (Ioo_subset_Icc_self hs)⟩ x) := by
  obtain ⟨R,ε,c,hR,hε,hc,hsg,hpose⟩ := regularChart_round_marking_transition
    hq e φ p hb hslab ht hs θ.equiv θ.metric η.equiv η.metric
  refine ⟨⟨(R p).toLinearIsometryEquiv rfl,ε p,hsg p,c p⟩,fun x hx => ?_⟩
  have he {Y : Type} {f : φ.Carrier → Y} (hf : IsLocallyConstant f) : f x = f p :=
    hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent hx mem_connectedComponent
  obtain ⟨hh,hz⟩ := hpose x
  rw [he hR] at hh
  rw [he hε,he hc] at hz
  exact Prod.ext (Subtype.ext hh) hz.symm

end BryantBlueprint
