/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOverlapDerivatives
import RicciFlow.VolumeDichotomy.ClosedTimeDependentCharacteristicUniqueness
import RicciFlow.Bamler.Spacetime.Basic

/-! # Agreement of physical negative-gradient characteristics on regular chart overlaps -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Two curves defined in different charts that meet at the same physical point agree
in spacetime on a time neighborhood. Both velocities use the chart metrics and the
same potential on the overlap. The coordinate transition is independent of time. -/
theorem closedRegularChart_characteristic_germs_agree {I : Set ℝ} {X : Type*}
    [TopologicalSpace X] {time : X → ℝ} (A B : SpacetimeChart I X time)
    (compatible : A.Compatible B) {t : ℝ} (ht : I ∈ 𝓝 t)
    (a : t ∈ A.times) (b : t ∈ B.times) (γ : ℝ → A.Carrier) (η : ℝ → B.Carrier)
    (base : A (γ t, ⟨t, a⟩) = B (η t, ⟨t, b⟩))
    (f : ℝ → A.Carrier → ℝ) (g : ℝ → B.Carrier → ℝ)
    (same : ∀ r (ha : r ∈ A.times) (hb : r ∈ B.times) y z,
      A (y, ⟨r, ha⟩) = B (z, ⟨r, hb⟩) → f r y = g r z)
    (dg : ∀ᶠ r in 𝓝 t, ∀ z, MDifferentiableAt (𝓡 B.dim) 𝓘(ℝ) (g r) z)
    (smooth : ContMDiffAt (𝓘(ℝ).prod (𝓡 B.dim)) (𝓡 B.dim).tangent 1
      (fun p : ℝ × B.Carrier => (⟨p.2,-gradientFun (B.metric p.1) (g p.1) p.2⟩ :
        TangentBundle (𝓡 B.dim) B.Carrier)) (t,η t))
    (first : ∀ᶠ r in 𝓝 t, HasMFDerivAt 𝓘(ℝ) (𝓡 A.dim) γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (A.metric r) (f r) (γ r))))
    (second : ∀ᶠ r in 𝓝 t, HasMFDerivAt 𝓘(ℝ) (𝓡 B.dim) η r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (B.metric r) (g r) (η r)))) :
    ∀ᶠ r in 𝓝 t, ∃ (ha : r ∈ A.times) (hb : r ∈ B.times),
      A (γ r, ⟨r, ha⟩) = B (η r, ⟨r, hb⟩) := by
  obtain ⟨e,U,J,uo,hit,base',nb,jA,jB,de,metric,coord⟩ :=
    compatible (γ t, ⟨t, a⟩) (η t, ⟨t, b⟩) base
  have nj : J ∈ 𝓝 t := by simpa only [nhdsWithin_eq_nhds.mpr ht] using nb
  have nU : ∀ᶠ r in 𝓝 t, γ r ∈ U := (first.self_of_nhds.continuousAt) (uo.mem_nhds hit)
  have deriv : ∀ᶠ r in 𝓝 t, HasMFDerivAt 𝓘(ℝ) (𝓡 B.dim) (e ∘ γ) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (B.metric r) (g r) ((e ∘ γ) r))) := by
    filter_upwards [first,dg,nj,nU] with r velocity diff hr hy
    have potential : f r =ᶠ[𝓝 (γ r)] g r ∘ e := by
      filter_upwards [uo.mem_nhds hy] with y h
      exact same r (jA hr) (jB hr) y (e y) (coord y h r (jA hr) (jB hr) hr)
    have push := closedChart_negative_gradient_of_isometric_germ (A.metric r) (B.metric r) e
      (f r) (g r) (γ r) (de ⟨γ r,hy⟩) (metric r hr (γ r) hy) potential (diff (e (γ r)))
    apply (((de ⟨γ r,hy⟩).mdifferentiableAt (by simp)).hasMFDerivAt.comp r velocity).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro c
    change mfderiv (𝓡 A.dim) (𝓡 B.dim) e (γ r)
      ((show ℝ from c) • -gradientFun (A.metric r) (f r) (γ r)) =
        (show ℝ from c) • -gradientFun (B.metric r) (g r) (e (γ r))
    rw [map_smul,push]
  have eq := closedTimeDependent_characteristic_unique
    (fun r z => -gradientFun (B.metric r) (g r) z) t (e ∘ γ) η base'
    (by simpa only [comp_apply, base'] using smooth) deriv second
  filter_upwards [eq,nj,nU] with r er hr hy
  refine ⟨jA hr,jB hr,?_⟩
  exact (coord (γ r) hy r (jA hr) (jB hr) hr).trans
    (congrArg (fun z => B (z,⟨r,jB hr⟩)) er)

end RicciFlow.VolumeDichotomy
