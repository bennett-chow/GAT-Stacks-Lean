/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FlatAnnulus.EuclideanBalls
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.Cover

/-! Radial parametrization of the punctured Euclidean orbit space with its Hausdorff metric. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable (Q : RoundSphereQuotient V₄ 3)

abbrev deckFintype : Fintype Q.ρ.range := by
  let : Finite Q.ρ.range := Finite.of_surjective
    (fun γ : Q.Γ => (⟨Q.ρ γ, ⟨γ, rfl⟩⟩ : Q.ρ.range)) (by rintro ⟨A, γ, rfl⟩; exact ⟨γ,rfl⟩)
  exact Fintype.ofFinite _

theorem deckRange_free (A : Q.ρ.range) (hA : A ≠ 1) (x : V₄) (hx : A.val x = x) : x = 0 := by
  by_contra h
  let u : S³ := ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩
  obtain ⟨γ, he⟩ := A.property
  have hγ := Q.action_free γ u (Subtype.ext (by
    change Q.ρ γ (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x
    rw [he, map_smul, hx]))
  exact hA (Subtype.ext (by simpa [hγ] using he.symm))

variable [Fintype Q.ρ.range]
local notation "O" => euclideanOrbitSpace Q.ρ.range
local notation "o" => orbitProjection Q.ρ.range (0 : V₄)

/-- The choice of spherical lift disappears after finite orbit projection. -/
def quotientRay (r : positiveRadius) (z : Q.Q) : O :=
  orbitProjection Q.ρ.range (r.val • ((Q.proj_surjective z).choose : S³).val)

theorem quotientRay_proj (r : positiveRadius) (u : S³) :
    quotientRay Q r (Q.proj u) = orbitProjection Q.ρ.range (r.val • u.val) := by
  let w := (Q.proj_surjective (Q.proj u)).choose
  obtain ⟨γ,hγ⟩ := Q.proj_eq_imp u w (Q.proj_surjective (Q.proj u)).choose_spec.symm
  let A : Q.ρ.range := ⟨Q.ρ γ, γ, rfl⟩
  change orbitProjection _ (r.val • w.val) = _
  have hw : w.val = A.val u.val := (congrArg Subtype.val hγ).symm
  rw [hw, ← map_smul, orbitProjection_map]

theorem dist_quotientRay_origin (r : positiveRadius) (z : Q.Q) :
    dist (quotientRay Q r z) o = r.val := by
  obtain ⟨u,rfl⟩ := Q.proj_surjective z
  rw [quotientRay_proj, dist_to_orbit_origin]
  simp [norm_smul, abs_of_pos (show 0 < r.val from r.property)]

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q)

/-- The same sphere cover that identifies tangent metrics gives the quotient topology
of the positive radial projection. -/
theorem continuous_quotientRay :
    Continuous (fun p : positiveRadius × Z => quotientRay Q p.1 (e p.2)) := by
  have hf := isLocalDiffeomorph_rayCover Q e
  have hq := hf.isOpenMap.isQuotientMap hf.contMDiff.continuous (rayCover_surjective Q e)
  apply hq.continuous_iff.mpr
  have hlip : LipschitzWith 1 (orbitProjection Q.ρ.range) := LipschitzWith.of_dist_le_mul
    (fun x y => by simpa using dist_orbitProjection_le Q.ρ.range x y)
  have h := hlip.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd) :
      Continuous (fun a : positiveRadius × S³ => a.1.val • a.2.val))
  apply h.congr
  intro a
  change orbitProjection _ (a.1.val • a.2.val) = quotientRay Q a.1 (e (e.symm (Q.proj a.2)))
  rw [e.apply_symm_apply,quotientRay_proj]

/-- Every positive orbit is represented uniquely by its radius and its original angular orbit. -/
theorem quotientRay_eq_iff {r s : positiveRadius} {z w : Q.Q} :
    quotientRay Q r z = quotientRay Q s w ↔ r=s ∧ z=w := by
  constructor
  · intro h
    have hh := congrArg (fun v => dist v o) h
    have hr : r = s := Subtype.ext (by simpa only [dist_quotientRay_origin] using hh)
    subst s
    obtain ⟨u,rfl⟩ := Q.proj_surjective z
    obtain ⟨v,rfl⟩ := Q.proj_surjective w
    rw [quotientRay_proj, quotientRay_proj] at h
    obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Q.ρ.range (r.val • u.val) (r.val • v.val)
    rw [h, dist_self, map_smul] at hA
    have huv : u.val = A.val v.val :=
      (smul_right_injective _ (show 0 < r.val from r.property).ne') (dist_eq_zero.mp hA.symm)
    obtain ⟨γ,hγ⟩ := A.property
    have he : u = sphereDiffeo (n := 3) (Q.ρ γ) v := by
      apply Subtype.ext
      change u.val = Q.ρ γ v.val
      rwa [hγ]
    exact ⟨rfl, he ▸ Q.proj_smul γ v⟩
  · rintro ⟨rfl,rfl⟩; rfl

/-- Angular variables of an arbitrary compact model parameterize exactly all nonzero orbits. -/
def puncturedOrbitHomeomorph [CompactSpace Z] :
    (positiveRadius × Z) ≃ₜ {x : O // x ≠ o} := by
  let P := {x : O // x ≠ o}
  let f (p : positiveRadius × Z) : P := ⟨quotientRay Q p.1 (e p.2), by
    intro h
    have hd := dist_quotientRay_origin Q p.1 (e p.2)
    rw [h, dist_self] at hd
    exact p.1.property.ne' hd.symm⟩
  have hf : Continuous f := (continuous_quotientRay Q e).subtype_mk _
  let r (x : P) : positiveRadius := ⟨dist x.val o, dist_pos.mpr x.property⟩
  have hr : Continuous r :=
    (continuous_subtype_val.dist (continuous_const (y := o))).subtype_mk _
  have prop : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun K hK => ?_⟩
    apply ((hK.image hr).prod (isCompact_univ (X := Z))).of_isClosed_subset
      (hK.isClosed.preimage hf)
    intro p hp
    exact ⟨⟨f p, hp, Subtype.ext (dist_quotientRay_origin Q p.1 (e p.2))⟩, trivial⟩
  have bij : Function.Bijective f := by
    constructor
    · intro p q hpq
      obtain ⟨hr,hz⟩ := (quotientRay_eq_iff Q).mp (congrArg Subtype.val hpq)
      exact Prod.ext hr (e.injective hz)
    · rintro ⟨v,hv⟩
      obtain ⟨x,rfl⟩ := orbitProjection_surjective Q.ρ.range v
      have hx : x ≠ 0 := fun h => hv (h ▸ rfl)
      let F := roundPolarFour (Diffeomorph.refl (𝓡 3) S³ ∞)
      let p := F.symm ⟨x,hx⟩
      have he : p.1.val • p.2.val = x := congrArg Subtype.val (F.apply_symm_apply ⟨x,hx⟩)
      refine ⟨(p.1,e.symm (Q.proj p.2)), Subtype.ext ?_⟩
      change quotientRay Q _ (e (e.symm _)) = _
      rw [e.apply_symm_apply, quotientRay_proj, he]
  exact (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hf, prop.isClosedMap, bij⟩).homeomorph _

@[simp] theorem puncturedOrbitHomeomorph_val [CompactSpace Z] (p : positiveRadius × Z) :
    (puncturedOrbitHomeomorph Q e p).val = quotientRay Q p.1 (e p.2) := rfl

end DifferentialGeometry.FourManifold
