/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.LocalPullback
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.LocalTransverse
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.RoundPolar
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.GroupOrder
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean

/-! The radial lift from the Euclidean covering sphere measures the actual cone distance locally. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => sphere (0 : V₄) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
variable (Q : RoundSphereQuotient V₄ 3) (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q)

/-- The quotient covering on the angular factor, leaving the radial coordinate fixed. -/
def rayCover : positiveRadius × S³ → positiveRadius × Z := Prod.map id (e.symm ∘ Q.proj)

theorem rayCover_surjective : Function.Surjective (rayCover Q e) := by
  rintro ⟨r, z⟩
  obtain ⟨u, hu⟩ := Q.proj_surjective (e z)
  exact ⟨(r,u), Prod.ext rfl (by change e.symm (Q.proj u) = z; rw [hu, e.symm_apply_apply])⟩

theorem isLocalDiffeomorph_rayCover : IsLocalDiffeomorph J J ∞ (rayCover Q e) := by
  rintro ⟨r,z⟩
  obtain ⟨φ, hz, he⟩ := (round_quotient_local_diffeomorph Q z).comp (𝓡 3) Z
    (e.symm.isLocalDiffeomorph _)
  let D := (Diffeomorph.refl 𝓘(ℝ) positiveRadius ∞).toPartialDiffeomorph
  exact ⟨Topology.PartialDiffeomorph.prod D φ, ⟨trivial,hz⟩, fun y hy => Prod.ext rfl (he hy.2)⟩

variable [IsManifold (𝓡 3) ∞ Z] [T2Space Z]

theorem inner_rayCover (h : SmoothRiemannianMetric (𝓡 3) Z)
    (he : Diffeomorph.pullbackMetricCross Q.gQuot e = h) (p : positiveRadius × S³)
    (v w : TangentSpace J p) :
    (smoothConeMetric h).inner (rayCover Q e p) (mfderiv J J (rayCover Q e) p v)
      (mfderiv J J (rayCover Q e) p w) =
      (smoothConeMetric (roundMetric (E := V₄) (n := 3))).inner p v w := by
  let f := e.symm ∘ Q.proj
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f p.2 :=
    (e.symm.contMDiff.comp Q.proj_smooth).mdifferentiableAt (by simp)
  have hdiff (v : TangentSpace J p) :
      mfderiv J J (rayCover Q e) p v = (v.1, mfderiv (𝓡 3) (𝓡 3) f p.2 v.2) := by
    change mfderiv J J (Prod.map id f) p v = _
    rw [mfderiv_prodMap mdifferentiableAt_id hf, mfderiv_id]
    rfl
  have eF : e ∘ f = Q.proj := funext fun z => e.apply_symm_apply _
  have hcomp (v : TangentSpace (𝓡 3) p.2) : mfderiv (𝓡 3) (𝓡 3) e (f p.2)
      (mfderiv (𝓡 3) (𝓡 3) f p.2 v) = mfderiv (𝓡 3) (𝓡 3) Q.proj p.2 v := by
    rw [← mfderiv_comp_apply _ (e.contMDiff.mdifferentiableAt (by simp)) hf, eF]
  rw [hdiff, hdiff]
  erw [smoothConeMetric_inner h (rayCover Q e p),
    smoothConeMetric_inner (roundMetric (E := V₄) (n := 3)) p]
  change _ + p.1.val^2 * h.inner (f p.2) _ _ = _
  rw [← he, Diffeomorph.pullbackMetricCross_inner]
  erw [hcomp v.2, hcomp w.2]
  change _ + _ * Q.gQuot.inner (e (e.symm (Q.proj p.2))) _ _ = _
  rw [e.apply_symm_apply]
  exact congrArg (fun a => v.1*w.1 + p.1.val^2*a) (Q.gQuot_inner_proj p.2 v.2 w.2)

/-- Euclidean distance in the full punctured ambient space agrees locally with the
intrinsic smooth distance in positive-radius spherical coordinates. -/
theorem exists_local_roundPolarFour_distance (p : positiveRadius × S³) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (smoothConeMetric (roundMetric (E := V₄) (n := 3))) a b =
        edist (a.1.val • a.2.val) (b.1.val • b.2.val) := by
  let e := Diffeomorph.refl (𝓡 3) S³ ∞
  let F := roundPolarFour e
  have he (z : S³) (v w : TangentSpace (𝓡 3) z) :
      (roundMetric (E := V₄) (n := 3)).inner (e z) (mfderiv (𝓡 3) (𝓡 3) e z v)
        (mfderiv (𝓡 3) (𝓡 3) e z w) = (roundMetric (E := V₄) (n := 3)).inner z v w := by
    change (roundMetric (E := V₄) (n := 3)).inner z (mfderiv (𝓡 3) (𝓡 3) id z v)
      (mfderiv (𝓡 3) (𝓡 3) id z w) = _
    rw [mfderiv_id]; rfl
  obtain ⟨U,hU,h⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
    (euclideanMetric (E := V₄)) puncturedFourSpace (F p)
  have hF : Continuous (fun q => (F q).val) := continuous_subtype_val.comp F.continuous
  refine ⟨(fun q => (F q).val) ⁻¹' U, hF.continuousAt.preimage_mem_nhds hU, ?_⟩
  intro a ha b hb
  rw [← pullback_roundPolarFour _ e he, riemannianEDistOf_pullbackMetricCross, h (F a) (F b) ha hb]
  exact riemannianEDistOf_standardEuclideanMetric _ _

end DifferentialGeometry.FourManifold
