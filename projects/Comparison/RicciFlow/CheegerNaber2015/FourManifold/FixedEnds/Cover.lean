/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedEnds.Expansion

/-! The Cartesian lift of a buffered radial coordinate change. -/
noncomputable section
open Set Manifold Metric Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- The quotient coordinate change and its smooth Cartesian lift agree throughout the
open model annulus, also for intervals with arbitrarily close endpoints. -/
theorem exists_affine_shell_lift (Q : RoundSphereQuotient V 3) {a b w l c : ℝ}
    (ha : 0 < a) (hu : 0 < a - w) (hl : 0 < l) (hlo : l * a + c = a - w) (hhi : l * b + c = b + w)
    (F : V → V) (hF : ∀ x, a ≤ ‖x‖ → F x = (l + c / ‖x‖) • x) :
    ∃ T : PartialDiffeomorph J J (positiveRadius × Q.Q) (positiveRadius × Q.Q) ∞,
      T.source = (fun z => z.1.val) ⁻¹' Ioo a b ∧
      T.target = (fun z => z.1.val) ⁻¹' Ioo (a - w) (b + w) ∧
      ∀ x : V, ‖x‖ ∈ Ioo a b → T (roundShellCover Q x) = roundShellCover Q (F x) ∧
        ‖F x‖ = l * ‖x‖ + c := by
  obtain ⟨E,hS,hT,hE⟩ := exists_affine_round_shell_map Q ha hu hl hlo hhi
  refine ⟨E,hS,hT,?_⟩
  intro x hx
  have hpos : 0 < ‖x‖ := ha.trans hx.1
  have h₀ := norm_ne_zero_iff.mp hpos.ne'
  have hs : roundShellCover Q x ∈ E.source := by
    rw [hS]
    change (roundShellCover Q x).1.val ∈ Ioo a b
    rwa [roundShellCover_radius Q x h₀]
  obtain ⟨hr,hang⟩ := hE _ hs
  rw [roundShellCover_radius Q x h₀] at hr
  have hR : 0 < l + c / ‖x‖ := by
    have hp : 0 < l * ‖x‖ + c := hr ▸ (E (roundShellCover Q x)).1.property
    have hdiv := div_pos hp hpos
    rwa [add_div,mul_div_cancel_right₀ _ hpos.ne'] at hdiv
  refine ⟨?_,?_⟩
  · rw [hF x hx.1.le,← roundShellDilation_cover Q hR h₀]
    refine Prod.ext (Subtype.ext ?_) hang
    change (E (roundShellCover Q x)).1.val = (l + c / ‖x‖)*(roundShellCover Q x).1.val
    rw [hr,roundShellCover_radius Q x h₀]
    field_simp
  · rw [hF x hx.1.le,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    field_simp

end DifferentialGeometry.FourManifold
