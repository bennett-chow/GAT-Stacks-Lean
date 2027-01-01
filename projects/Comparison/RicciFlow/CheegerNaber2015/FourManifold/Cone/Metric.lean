/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Cone.Flatness
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.ConeMetric
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-! # The actual positive metric cone on an arbitrary smooth link -/

noncomputable section
open Set Manifold Metric.SplitCone
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Connection Geometry.Riemannian
variable {m : ℕ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z]
  [IsManifold (𝓡 m) ∞ Z] [T2Space Z]
local notation "P" => positiveRadius × Z
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 m)

/-- The smooth Riemannian metric dr²+r²h on the positive half-line times its link. -/
def smoothConeMetric (h : SmoothRiemannianMetric (𝓡 m) Z) : SmoothRiemannianMetric J P :=
  radiusMetric.warpedProduct h Subtype.val contMDiff_subtype_val fun r => r.property

theorem smoothConeMetric_inner (h : SmoothRiemannianMetric (𝓡 m) Z) (z : P)
    (v w : TangentSpace J z) : (smoothConeMetric h).inner z v w =
      v.1*w.1+z.1.val^2*h.inner z.2 v.2 w.2 := by
  erw [smoothConeMetric,SmoothRiemannianMetric.warpedProduct_inner,radiusMetric_inner]


variable [SigmaCompactSpace Z]

private def radialInclusion : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) positiveRadius ℝ ∞ :=
  Topology.PartialDiffeomorph.subtypeVal positiveRadius ⟨⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩⟩

/-- The native cone chart covers the whole positive cone, including every angular direction. -/
def positiveConeChart (h : SmoothRiemannianMetric (𝓡 m) Z) :
    ConeChart m (smoothConeMetric h) univ := by
  let d := radialInclusion.symm
  let e := (Diffeomorph.refl (𝓡 m) Z ∞).toPartialDiffeomorph
  let Φ := Topology.PartialDiffeomorph.prod d e
  refine { surface := Z
           metric := h
           map := Φ
           positive_radius := ?_
           target_eq := ?_
           radial_metric := ?_ }
  · intro z hz
    have hpos : 0 < (d z.1).val := (d z.1).property
    exact (radialInclusion.right_inv hz.1) ▸ hpos
  · ext z
    exact ⟨fun _ => trivial,fun _ => ⟨trivial,trivial⟩⟩
  · intro z hz v w
    have hz' : z.1 ∈ d.source := hz.1
    have hval : (d z.1).val = z.1 := radialInclusion.right_inv hz'
    have hder (a : ℝ) : mfderiv 𝓘(ℝ) 𝓘(ℝ) d z.1 a = a := by
      have hlocal : (Subtype.val ∘ d : ℝ → ℝ) =ᶠ[nhds z.1] id :=
        Filter.eventuallyEq_of_mem (d.open_source.mem_nhds hz')
          (fun _ hy => radialInclusion.right_inv hy)
      have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val ∘ d) z.1 = mfderiv 𝓘(ℝ) 𝓘(ℝ) id z.1 := by
        rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]; exact hlocal.fderiv_eq
      have hsm := (d.contMDiffOn_toFun.contMDiffAt (d.open_source.mem_nhds hz')).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      rw [mfderiv_comp z.1 (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:ℕ∞ω) ≠ 0))
        hsm,
        mfderiv_id] at hd
      have hh := DFunLike.congr_fun hd a
      exact (mfderiv_subtype_val_apply positiveRadius _ _).symm.trans hh
    have hΦ (u : TangentSpace J z) : mfderiv J J Φ z u = (u.1,u.2) := by
      change mfderiv J J (Prod.map d id) z u = _
      have hsm := (d.contMDiffOn_toFun.contMDiffAt (d.open_source.mem_nhds hz')).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      rw [mfderiv_prodMap hsm mdifferentiableAt_id, mfderiv_id]
      exact Prod.ext (hder u.1) rfl
    rw [smoothConeMetric_inner,hΦ,hΦ]
    change _ + (d z.1).val^2 * h.inner z.2 v.2 w.2 = _
    rw [hval]

/-- Every smooth four-dimensional Ricci-flat cone on a three-link is flat away from its vertex. -/
theorem riemannOp_smoothConeMetric_eq_zero {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    [T2Space Z] [SigmaCompactSpace Z] (h : SmoothRiemannianMetric (𝓡 3) Z)
    (hRic : ∀ x, ∀ v w, ricciTensor (smoothConeMetric h) x v w = 0)
    (x : positiveRadius × Z) : riemannOp (LeviCivita (smoothConeMetric h)) x = 0 :=
  riemannOp_eq_zero_of_ricciFlat_coneChart _ (positiveConeChart h) (by simp)
    (fun y _ => hRic y) (mem_univ x)

end DifferentialGeometry.FourManifold
