/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SampledRectangleEvent

/-! # Rectangle testing with an exact one-sheeted physical coordinate core -/
noncomputable section
open Set MeasureTheory Manifold Filter DifferentialGeometry
open scoped ContDiff Manifold Topology ENNReal
namespace BryantBlueprint.SphericalEnd

/-- On an actual physical chart lift, the probability of a failed limiting
rectangle event is controlled by its missing left endpoints and the two
images of the omitted height sublevel. The right and top require no lower
coverage assumption. -/
theorem measure_event_le_of_marked_physical_core
    {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (Z : M → EuclideanSpace ℝ (Fin 3)) (w h : M → ℝ)
    (hZ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z)
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hh : Continuous h)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (ν τ σ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    [IsProbabilityMeasure σ] (hμ : μ ≪ volume) (hν : ν ≪ volume)
    {Q : Set (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ × ℝ)} (hQ : MeasurableSet Q)
    {K B C D : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (lift : EuclideanSpace ℝ (Fin 3) × ℝ → M)
    (hcoord : ∀ u ∈ K, (Z (lift u), w (lift u)) = u)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    {b : ℝ} (hbad : ∀ p ∉ lift '' K, h p ≤ b → (Z p, w p) ∈ C ∧ (Z p, h p) ∈ D)
    (hmarks : ∀ z l r a, (z, l, r, a) ∈ Q → l < r ∧ a ≤ b ∧
      ((z, l) ∉ K → (z, l) ∈ B) ∧ ((z, l) ∈ K → h (lift (z, l)) ≤ a) ∧
      ((z, r) ∈ K → a < h (lift (z, r))) ∧
      (∀ v ∈ Icc l r, (z, v) ∈ K → h (lift (z, v)) ≠ a)) :
    (μ.prod (ν.prod (τ.prod σ))) Q ≤ (μ.prod ν) (B ∪ C) + (μ.prod τ) C + (μ.prod σ) D := by
  classical
  apply sampled_event_measure_le_of_rectangle_crossing I Z w h hZ hw hh μ ν τ σ hμ hν
    hQ (hB.union hC) hC hD
  intro z l r a hq
  obtain ⟨hlr,hab,hcov,hle,hgt,havoid⟩ := hmarks z l r a hq
  have hsingle {x : M} (hx : x ∈ lift '' K) {v : ℝ} (hz : Z x = z) (hw' : w x = v) :
      (z,v) ∈ K ∧ x = lift (z,v) := by
    obtain ⟨u,hu,rfl⟩ := hx
    have he : u = (z,v) := (hcoord u hu).symm.trans (Prod.ext hz hw')
    exact he ▸ ⟨hu,rfl⟩
  refine ⟨hlr,?_,?_,?_⟩
  · intro hleft
    have hk : (z,l) ∈ K := by by_contra h; exact hleft (Or.inl (hcov h))
    have hpair := hcoord (z,l) hk
    refine ⟨lift (z,l),⟨congrArg Prod.fst hpair,congrArg Prod.snd hpair,hle hk⟩,?_⟩
    rintro x ⟨hz,hw',hx⟩
    by_cases hxk : x ∈ lift '' K
    · exact (hsingle hxk hz hw').2
    · exact False.elim (hleft (Or.inr (by simpa only [hz,hw'] using (hbad x hxk (hx.trans hab)).1)))
  · intro hright x hz hw'
    by_contra! hx
    by_cases hxk : x ∈ lift '' K
    · obtain ⟨hk,hx'⟩ := hsingle hxk hz hw'
      exact (hgt hk).not_ge (hx' ▸ hx)
    · exact hright (by simpa only [hz,hw'] using (hbad x hxk (hx.trans hab)).1)
  · intro x hz hw' hx
    by_cases hxk : x ∈ lift '' K
    · obtain ⟨hk,he⟩ := hsingle hxk hz rfl
      exact False.elim (havoid _ hw' hk ((congrArg h he).symm.trans hx))
    · simpa only [hz,hx] using (hbad x hxk (hx ▸ hab)).2
end BryantBlueprint.SphericalEnd
