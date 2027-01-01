/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.GroupOrder
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Projection
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Uniform

/-! The finite multiplicity of actual Cartesian shell coordinates on any positive radial band. -/
noncomputable section
open Set Metric Manifold Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "S" => sphere (0:V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- The model band measured by the area formula has open radial endpoints. -/
def openRoundShell (Q : RoundSphereQuotient V 3) (a b : ℝ) : Set (positiveRadius × Q.Q) :=
  (fun z => z.1.val) ⁻¹' Ioo a b

theorem isOpen_openRoundShell (Q : RoundSphereQuotient V 3) (a b : ℝ) :
    IsOpen (openRoundShell Q a b) :=
  isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)

private theorem exists_direction (x : V) (hx : x ≠ 0) :
    ∃ (r : positiveRadius) (u : S), r.val • u.val = x := by
  let P := roundPolarFour (Diffeomorph.refl (𝓡 3) S ∞)
  obtain ⟨⟨r,u⟩,h⟩ := P.surjective (⟨x,hx⟩ : puncturedFourSpace)
  exact ⟨r,u,congrArg Subtype.val h⟩

theorem image_roundShellCover_openCartesianAnnulus (Q : RoundSphereQuotient V 3)
    {a b : ℝ} (ha : 0 ≤ a) :
    roundShellCover Q '' (openCartesianAnnulus a b : Set V) = openRoundShell Q a b := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' : x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_lt hx.1).ne'
    change (roundShellCover Q x).1.val ∈ Ioo a b
    rwa [roundShellCover_radius Q x hx']
  · obtain ⟨r,y⟩ := z
    intro hz
    change r.val ∈ Ioo a b at hz
    obtain ⟨u,hu⟩ := Q.proj_surjective y
    refine ⟨r.val • u.val,?_,?_⟩
    · change ‖r.val • u.val‖ ∈ Ioo a b
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < r.val from r.property),
        norm_eq_of_mem_sphere,mul_one]
        using hz
    · rw [roundShellCover_smul_of_direction,hu]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]

/-- On the whole image of a marked radial band every actual Cartesian fiber has exactly
the order of the same spherical group. -/
theorem encard_marked_shell_fiber (Q : RoundSphereQuotient V 3)
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) {a b : ℝ} (ha : 0 ≤ a)
    (hS : openRoundShell Q a b ⊆ e.source) (z : positiveRadius × Q.Q)
    (hz : z ∈ openRoundShell Q a b) :
    {x : V | x ∈ openCartesianAnnulus a b ∧ (e ∘ roundShellCover Q) x = e z}.encard =
      Nat.card Q.Γ := by
  let f (u : S) := z.1.val • u.val
  have hf : Injective f := fun u v h => Subtype.ext ((smul_right_injective V z.1.property.ne') h)
  have he : {x : V | x ∈ openCartesianAnnulus a b ∧ (e ∘ roundShellCover Q) x = e z} =
      f '' {u : S | Q.proj u = z.2} := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      have h₁ : roundShellCover Q x ∈ openRoundShell Q a b :=
        image_roundShellCover_openCartesianAnnulus Q ha ▸ mem_image_of_mem _ hx
      have hz' := e.injOn (hS h₁) (hS hz) hx'
      obtain ⟨r,u,hr⟩ := exists_direction x (norm_ne_zero_iff.mp (ha.trans_lt hx.1).ne')
      rw [← hr,roundShellCover_smul_of_direction] at hz'
      exact ⟨u,congrArg Prod.snd hz',by dsimp [f]; rw [← congrArg Prod.fst hz']; exact hr⟩
    · rintro ⟨u,hu,rfl⟩
      have hπ : roundShellCover Q (f u) = z := by
        dsimp only [f]; rw [roundShellCover_smul_of_direction]; exact Prod.ext rfl hu
      refine ⟨?_,congrArg e hπ⟩
      change z.1.val ∈ Ioo a b at hz
      change ‖z.1.val • u.val‖ ∈ Ioo a b
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < z.1.val from z.1.property),
        norm_eq_of_mem_sphere,mul_one]
        using hz
  rw [he,hf.encard_image,round_quotient_fiber_encard]

end DifferentialGeometry.FourManifold
