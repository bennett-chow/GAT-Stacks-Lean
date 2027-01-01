/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.OriginalLimit

/-! Canonical product coordinates on the regular part of the four-dimensional flat orbit cone. -/
noncomputable section
open Manifold Metric Set Filter WithLp
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "B" => ModelWithCorners.prod (𝓡 0) 𝓘(ℝ)
local notation "P" => ModelWithCorners.prod B (𝓡 3)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3+1) := ⟨by simp⟩
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z]

private def roundParameterChange [ChartedSpace (Euc 3) Z] (Q : RoundSphereQuotient (Euc 4) 3)
    (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) :
    Diffeomorph J P (positiveRadius × Q.Q) ((Euc 0 × positiveRadius) × Z) ∞ where
  toFun p := ((0,p.1),e.symm p.2)
  invFun p := (p.1.2,e p.2)
  left_inv p := by simp
  right_inv p := by
    obtain ⟨⟨v,r⟩,z⟩ := p
    obtain rfl : v = 0 := Subsingleton.elim _ _
    simp
  contMDiff_toFun :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk (e.symm.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := (contMDiff_snd.comp contMDiff_fst).prodMk (e.contMDiff.comp contMDiff_snd)

/-- The actual regular cone with its original smooth atlas is diffeomorphic to the
canonical positive cone over the classified round quotient. -/
def roundRegularParameters (S : SmoothAngularLink 4 0 3 Z) (Q : RoundSphereQuotient (Euc 4) 3) :
    letI := S.regionAtlas
    letI := S.linkAtlas
    ∀ _e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q, Diffeomorph J (𝓡 4) (positiveRadius × Q.Q) (positiveRegion 0 Z) ∞ :=
  letI := S.regionAtlas
  letI := S.linkAtlas
  fun e => (roundParameterChange Q e).trans (S.polarDiffeomorph (by decide))

theorem roundRegularParameters_radius (S : SmoothAngularLink 4 0 3 Z)
    (Q : RoundSphereQuotient (Euc 4) 3) :
    letI := S.regionAtlas
    letI := S.linkAtlas
    ∀ (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) (z : positiveRadius × Q.Q),
      dist (roundRegularParameters S Q e z).val (SplitCone.vertex : SplitCone 0 Z) = z.1.val := by
  let := S.regionAtlas
  let := S.linkAtlas
  intro e z
  rw [← (SplitCone.zeroIsometry Z).dist_eq,show SplitCone.zeroIsometry Z SplitCone.vertex =
    EuclideanCone.vertex from rfl,EuclideanCone.dist_vertex_right]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The regular parametrization pulls the genuine limit metric back to dr²+r²g_round. -/
theorem pullback_roundRegularParameters (S : SmoothAngularLink 4 0 3 Z)
    (Q : RoundSphereQuotient (Euc 4) 3) :
    letI := S.regionAtlas
    letI := S.regionManifold
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q), Diffeomorph.pullbackMetricCross Q.gQuot e = S.linkMetric →
      Diffeomorph.pullbackMetricCross S.regionMetric (roundRegularParameters S Q e) =
        smoothConeMetric Q.gQuot := by
  let := S.regionAtlas
  let := S.regionManifold
  let := S.linkAtlas
  let := S.linkManifold
  intro e he
  rw [roundRegularParameters,← Diffeomorph.pullbackMetricCross_trans,S.polarDiffeomorph_metric]
  have hback : Diffeomorph.pullbackMetricCross S.linkMetric e.symm = Q.gQuot := by
    rw [← he,Diffeomorph.pullbackMetricCross_trans,e.symm_trans_self]
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [Diffeomorph.pullbackMetricCross_inner]
    change Q.gQuot.inner z (mfderiv (𝓡 3) (𝓡 3) id z v) (mfderiv (𝓡 3) (𝓡 3) id z w) = _
    rw [mfderiv_id]; rfl
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  let F := roundParameterChange Q e
  have ha : MDifferentiableAt J (𝓡 3) (e.symm ∘ Prod.snd) z :=
    (e.symm.contMDiff.comp contMDiff_snd).mdifferentiable (by simp) z
  have hD (v : TangentSpace J z) : mfderiv J P F z v =
      ((0,v.1),mfderiv (𝓡 3) (𝓡 3) e.symm z.2 v.2) := by
    have hc : MDifferentiableAt J (𝓡 0) (fun _ : positiveRadius × Q.Q => (0:Euc 0)) z :=
      mdifferentiableAt_const
    have hf : MDifferentiableAt J 𝓘(ℝ) Prod.fst z := mdifferentiableAt_fst
    have h := mfderiv_prodMk (hc.prodMk hf) ha
    rw [mfderiv_prodMk hc hf,mfderiv_const,mfderiv_fst,
      mfderiv_comp z (e.symm.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_snd,
      mfderiv_snd] at h
    exact DFunLike.congr_fun h v
  rw [Diffeomorph.pullbackMetricCross_inner,angularPolarMetric_inner,hD,hD,smoothConeMetric_inner]
  have hback' := congrArg (fun q : SmoothRiemannianMetric (𝓡 3) Q.Q => q.inner z.2 v.2 w.2) hback
  change S.linkMetric.inner (e.symm z.2) _ _ = _ at hback'
  have h := congrArg (fun t : ℝ => v.1*w.1 + z.1.val^2*t) hback'
  simp only [real_inner_self_eq_norm_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact h

end DifferentialGeometry.FourManifold
