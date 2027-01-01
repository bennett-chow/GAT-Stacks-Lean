/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.RoundPolar
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.RadialExtension
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! A local chordal isometry on the three-sphere is the restriction of an orthogonal map. -/
noncomputable section
open Set Metric Filter Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
namespace DifferentialGeometry.FourManifold
open Metric.SplitCone
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : E) 1
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

private theorem chordal_scaled_dist {u v w z : S} (h : dist u.val v.val = dist w.val z.val)
    (r s : ℝ) : dist (r • u.val) (s • v.val) = dist (r • w.val) (s • z.val) := by
  have H := congrArg (fun a : ℝ => a^2) h
  simp only [dist_eq_norm,norm_sub_sq_real,mem_sphere_zero_iff_norm.mp u.property,
    mem_sphere_zero_iff_norm.mp v.property,mem_sphere_zero_iff_norm.mp w.property,
    mem_sphere_zero_iff_norm.mp z.property] at H
  have hi : ⟪u.val,v.val⟫_ℝ = ⟪w.val,z.val⟫_ℝ := by linarith
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,norm_sub_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,
    mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp v.property,
    mem_sphere_zero_iff_norm.mp w.property,mem_sphere_zero_iff_norm.mp z.property,hi]

/-- The homogeneous extension is locally isometric off the origin, and preserves distance to
the origin. Extension across the origin and the real Mazur–Ulam theorem give the linear map. -/
theorem exists_orthogonal_of_local_sphere_chords (L : S ≃ₜ S)
    (hL : ∀ x : S, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, dist (L a).val (L b).val = dist a.val b.val) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ x : S, A x.val = (L x).val := by
  let i : (positiveRadius × S) ≃ₜ {x : E // x ≠ 0} :=
    (roundPolarFour (Diffeomorph.refl (𝓡 3) S ∞)).toHomeomorph
  let j := ((Homeomorph.refl positiveRadius).prodCongr L).trans i
  have hi (a : positiveRadius × S) : (i a).val = a.1.val • a.2.val := rfl
  have hj (a : positiveRadius × S) : (j a).val = a.1.val • (L a.2).val := rfl
  have hr (a : positiveRadius × S) : dist (j a).val 0 = dist (i a).val 0 := by
    rw [hi,hj,dist_zero_right,dist_zero_right,norm_smul,norm_smul,
      mem_sphere_zero_iff_norm.mp (L a.2).property,mem_sphere_zero_iff_norm.mp a.2.property]
  have hd (a : positiveRadius × S) : ∃ V ∈ 𝓝 a, ∀ b ∈ V, ∀ c ∈ V,
      dist (j b).val (j c).val = dist (i b).val (i c).val := by
    obtain ⟨U,hU,hh⟩ := hL a.2
    refine ⟨Prod.snd ⁻¹' U,continuous_snd.continuousAt.preimage_mem_nhds hU,?_⟩
    intro b hb c hc
    exact chordal_scaled_dist (hh b.2 hb c.2 hc) _ _
  have segment (a b : E) : ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b :=
    ⟨Path.segment a b,fun s t => dist_lineMap_lineMap a b (s:ℝ) (t:ℝ)⟩
  obtain ⟨f,hf,hp⟩ := exists_isometryEquiv_of_common_punctured_coordinates
    (0 : E) (0 : E) i j hr hd segment segment
  refine ⟨f.toRealLinearIsometryEquivOfMapZero hf,fun x => ?_⟩
  let one : positiveRadius := ⟨1,show (0 : ℝ) < 1 from zero_lt_one⟩
  rw [IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero]
  simpa only [hi,hj,show one.val = 1 from rfl,one_smul] using hp (one,x)

end DifferentialGeometry.FourManifold
