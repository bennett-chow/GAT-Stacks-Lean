/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.CoverLift

/-! The orthogonal limit of genuine lifts intertwines the angular deck groups. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- If a sequence of maps covered actual quotient transitions on a sphere of positive
radius, a linear isometric limit intertwines each source deck transformation with one
target deck transformation on all of Euclidean space. -/
theorem intertwines_deck_groups_of_cartesian_limit (Q D : RoundSphereQuotient V 3)
    (r : positiveRadius) (F : ℕ → V → V)
    (f : ℕ → positiveRadius × Q.Q → positiveRadius × D.Q)
    (A : V ≃ₗᵢ[ℝ] V) (hproj : ∀ i (w : S³),
      roundShellCover D (F i (r.val • w.val)) = f i (roundShellCover Q (r.val • w.val)))
    (hlim : ∀ w : S³, Tendsto (fun i => F i (r.val • w.val)) atTop (𝓝 (A (r.val • w.val)))) :
    ∀ γ : Q.Γ, ∃ δ : D.Γ, ∀ x : V, A (Q.ρ γ x) = D.ρ δ (A x) := by
  let P := sphereDiffeo (n := 3) A
  have hP (w : S³) : A (r.val • w.val) = r.val • (P w).val := A.map_smul _ _
  have hc (w : S³) : Tendsto (fun i => roundShellCover D (F i (r.val • w.val))) atTop
      (𝓝 (r,D.proj (P w))) := by
    have hn : A (r.val • w.val) ≠ 0 := by
      rw [hP]
      apply norm_ne_zero_iff.mp
      simp only [norm_smul,Real.norm_eq_abs,norm_eq_of_mem_sphere,mul_one]
      exact (abs_pos.mpr (show 0 < r.val from r.property).ne').ne'
    have ht := ((roundShellCover_smooth D).contMDiffAt (puncturedFourSpace.isOpen.mem_nhds
      (show A (r.val • w.val) ∈ puncturedFourSpace from hn))).continuousAt.tendsto.comp (hlim w)
    rw [hP,roundShellCover_smul_of_direction] at ht
    exact ht
  have eq (u w : S³) (h : Q.proj u = Q.proj w) : D.proj (P u) = D.proj (P w) := by
    have he (i : ℕ) : roundShellCover D (F i (r.val • u.val)) =
        roundShellCover D (F i (r.val • w.val)) := by
      rw [hproj,hproj,roundShellCover_smul_of_direction,roundShellCover_smul_of_direction,h]
    exact congrArg Prod.snd (tendsto_nhds_unique ((hc u).congr he) (hc w))
  let G (y : Q.Q) := D.proj (P (Classical.choose (Q.proj_surjective y)))
  have hG (w : S³) : D.proj (P w) = G (Q.proj w) :=
    eq w _ (Classical.choose_spec (Q.proj_surjective (Q.proj w))).symm
  intro γ
  obtain ⟨δ,hδ⟩ := round_lift_deck_action Q D P.continuous hG γ
  refine ⟨δ,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  let u : S³ := ⟨‖x‖⁻¹ • x,by simp [norm_smul,norm_ne_zero_iff.mpr hx]⟩
  have hu : ‖x‖ • u.val = x := by
    change ‖x‖ • ‖x‖⁻¹ • x = x
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  have he : A (Q.ρ γ u.val) = D.ρ δ (A u.val) := congrArg Subtype.val (hδ u)
  calc
    A (Q.ρ γ x) = A (Q.ρ γ (‖x‖ • u.val)) := congrArg (fun z => A (Q.ρ γ z)) hu.symm
    _ = D.ρ δ (A (‖x‖ • u.val)) := by simp only [map_smul,he]
    _ = _ := congrArg (fun z => D.ρ δ (A z)) hu

end DifferentialGeometry.FourManifold
