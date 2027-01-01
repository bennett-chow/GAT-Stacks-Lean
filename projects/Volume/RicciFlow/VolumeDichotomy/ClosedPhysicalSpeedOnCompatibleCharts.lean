/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompatibleCharacteristicGerms

/-! # Spatial speed of one physical path in two compatible spacetime charts -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The spatial derivatives of two coordinate descriptions of the same physical curve
have equal metric norm at the given time. The common transition is independent of time,
so smoothness of the original curve also passes to the new coordinates. -/
theorem physical_curve_metric_speed_on_chart_overlap {I : Set ℝ} {X : Type*} [TopologicalSpace X]
    {clock : X → ℝ} (A B : SpacetimeChart I X clock) (compatible : A.Compatible B)
    {t : ℝ} (ht : I ∈ 𝓝 t) (γ : ℝ → A.Carrier) (η : ℝ → B.Carrier)
    (sm : ContMDiffAt 𝓘(ℝ) (𝓡 A.dim) 1 γ t)
    (rep : ∀ᶠ r in 𝓝 t, ∃ (ha : r ∈ A.times) (hb : r ∈ B.times),
      A (γ r, ⟨r, ha⟩) = B (η r, ⟨r, hb⟩)) :
    let v := mfderiv 𝓘(ℝ) (𝓡 A.dim) γ t (1 : ℝ)
    let w := mfderiv 𝓘(ℝ) (𝓡 B.dim) η t (1 : ℝ)
    ContMDiffAt 𝓘(ℝ) (𝓡 B.dim) 1 η t ∧
      (B.metric t).inner (η t) w w = (A.metric t).inner (γ t) v v := by
  intro v w
  obtain ⟨ha,hb,eq⟩ := rep.self_of_nhds
  obtain ⟨e,U,J,uo,hit,base,nb,jA,jB,de,metric,coord⟩ :=
    compatible (γ t,⟨t,ha⟩) (η t,⟨t,hb⟩) eq
  have near : J ∈ 𝓝 t := by simpa only [nhdsWithin_eq_nhds.mpr ht] using nb
  have domain := sm.continuousAt (uo.mem_nhds hit)
  have same : η =ᶠ[𝓝 t] e ∘ γ := by
    filter_upwards [near,domain,rep] with r hr hy desc
    obtain ⟨sa,sb,atR⟩ := desc
    exact congrArg Prod.fst (B.injective (atR.symm.trans (coord (γ r) hy r sa sb hr)))
  have ds := (de ⟨γ t,hit⟩).contMDiffAt
  refine ⟨((ds.of_le (by simp)).comp t sm).congr_of_eventuallyEq same,?_⟩
  have derivative := same.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓡 B.dim)
  dsimp only [w,v]
  rw [derivative,mfderiv_comp t (ds.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))]
  change e (γ t) = η t at base
  rw [← base]
  exact metric t (mem_of_mem_nhds near) (γ t) hit _ _

end RicciFlow.VolumeDichotomy
