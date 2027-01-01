/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.OrbitRays
import RicciFlow.CheegerNaber2015.FourManifold.Attaching.Lifts

/-! The unit-distance locus in the orbit metric is the original spherical quotient. -/
noncomputable section
open Set Metric Filter Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : E) 1
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
local instance : SimplyConnectedSpace S :=
  RoundSphereQuotient.simplyConnectedSpace_sphere_of_one_lt (n := 3) (by decide)

variable (Q : RoundSphereQuotient E 3) [Fintype Q.ρ.range]
private abbrev unitRadius : positiveRadius := ⟨1,show (0 : ℝ) < 1 from zero_lt_one⟩

/-- At unit radius the actual spherical quotient is homeomorphic to the unit orbit sphere. -/
def unitOrbitHomeomorph : Q.Q ≃ₜ sphere (orbitProjection Q.ρ.range 0) 1 := by
  let f (z : Q.Q) : sphere (orbitProjection Q.ρ.range 0) 1 :=
    ⟨quotientRay Q unitRadius z,dist_quotientRay_origin Q unitRadius z⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    exact (continuous_quotientRay Q (Diffeomorph.refl (𝓡 3) Q.Q ∞)).comp
      (continuous_const.prodMk continuous_id)
  letI : CompactSpace Q.Q := Q.proj_surjective.compactSpace Q.proj_smooth.continuous
  refine (isHomeomorph_iff_continuous_bijective.mpr ⟨hc,?_⟩).homeomorph f
  constructor
  · intro a b h
    exact ((quotientRay_eq_iff Q).mp (congrArg Subtype.val h)).2
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩ := orbitProjection_surjective Q.ρ.range v
    have hw : ‖w‖ = 1 := (dist_to_orbit_origin Q.ρ.range w).symm.trans hv
    refine ⟨Q.proj ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩,Subtype.ext ?_⟩
    change quotientRay Q unitRadius _ = _
    rw [quotientRay_proj,show unitRadius.val = 1 from rfl,one_smul]

@[simp] theorem unitOrbitHomeomorph_proj (u : S) :
    (unitOrbitHomeomorph Q (Q.proj u)).val = orbitProjection Q.ρ.range u.val := by
  change quotientRay Q unitRadius (Q.proj u) = _
  rw [quotientRay_proj,show unitRadius.val = 1 from rfl,one_smul]

omit [Fintype Q.ρ.range] in
section
variable (D : RoundSphereQuotient E 3)

/-- Lift a homeomorphism of the two angular quotients, fixing compatible marked lifts. -/
theorem exists_round_homeomorph_lift (f : Q.Q ≃ₜ D.Q) (a b : S) (hab : D.proj b = f (Q.proj a)) :
    ∃ L : S ≃ₜ S, L a = b ∧ ∀ z, D.proj (L z) = f (Q.proj z) := by
  let : LocallyPathConnectedSpace S :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  let j : C(S,D.Q) := ⟨f ∘ Q.proj,f.continuous.comp Q.proj_smooth.continuous⟩
  let k : C(S,Q.Q) := ⟨f.symm ∘ D.proj,f.symm.continuous.comp D.proj_smooth.continuous⟩
  obtain ⟨F,⟨hFa,hF⟩,_⟩ := D.isCoveringMap_proj.existsUnique_continuousMap_lifts j a b hab
  obtain ⟨G,⟨hGb,hG⟩,_⟩ := Q.isCoveringMap_proj.existsUnique_continuousMap_lifts k b a
    (by change Q.proj a = f.symm (D.proj b); rw [hab,f.symm_apply_apply])
  have hf (z : S) : D.proj (F z) = f (Q.proj z) := congrFun hF z
  have hg (z : S) : Q.proj (G z) = f.symm (D.proj z) := congrFun hG z
  have hGF : (G ∘ F : S → S) = id := by
    refine Q.isCoveringMap_proj.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_ a ?_
    · funext z
      exact (hg _).trans ((congrArg f.symm (hf z)).trans (f.symm_apply_apply _))
    · change G (F a) = a
      rw [hFa,hGb]
  have hFG : (F ∘ G : S → S) = id := by
    refine D.isCoveringMap_proj.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_ b ?_
    · funext z
      exact (hf _).trans ((congrArg f (hg z)).trans (f.apply_symm_apply _))
    · change F (G b) = b
      rw [hGb,hFa]
  exact ⟨⟨⟨F,G,congrFun hGF,congrFun hFG⟩,F.continuous,G.continuous⟩,hFa,hf⟩

end
end DifferentialGeometry.FourManifold
