/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted extension of test forms in regular projective charts.
-/
import GermSeries
import HolomorphicLeftInverse

/-! # A holomorphic retraction into the regular chart

Use a neighborhood in the full ambient vector space. The left inverse
takes values in the original chart target, so its composite with the
inverse chart can pull a smooth form back to that neighborhood.
-/

noncomputable section
open Filter Set Manifold
open scoped Manifold ContDiff Topology
open private insertDen insert_at insert_smooth from AmbientAtlasGerms

namespace MMPCheck.Projective

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Pass from a scalar power series to a vector-valued analytic germ by
taking finitely many coordinates in the target. -/
theorem analytic_vector_germ {H : G → F} {y : G} (hH : ContDiffAt ℂ ∞ H y) :
    ContDiffAt ℂ ω H y := by
  let e : F ≃L[ℂ] (Fin (Module.finrank ℂ F) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : ContDiffAt ℂ ∞ (e ∘ H) y := e.contDiff.contDiffAt.comp y hH
  have ha : ContDiffAt ℂ ω (e ∘ H) y :=
    contDiffAt_pi.mpr fun j => analytic_germ_of_complex_smooth (contDiffAt_pi.mp he j)
  have h : ContDiffAt ℂ ω (e.symm ∘ (e ∘ H)) y := e.symm.contDiff.contDiffAt.comp y ha
  rw [show e.symm ∘ (e ∘ H) = H from funext fun t => e.symm_apply_apply (H t)] at h
  exact h

omit [FiniteDimensional ℂ F] in
private theorem retraction_neighborhood {H : G → F} {y : G} {U : Set F}
    (hH : ContDiffAt ℂ ω H y) (hU : U ∈ 𝓝 (H y)) :
    ∃ B : Set G, IsOpen B ∧ y ∈ B ∧ MapsTo H B U ∧
      ContDiffOn ℂ ω H B ∧ DifferentiableOn ℂ H B := by
  have he : ∀ᶠ t in 𝓝 y, H t ∈ U ∧ ContDiffAt ℂ ω H t :=
    (hH.continuousAt.eventually hU).and (hH.eventually (by simp))
  obtain ⟨B, hB, ho, hy⟩ := mem_nhds_iff.mp he
  have ha : ContDiffOn ℂ ω H B := fun _ ht => (hB ht).2.contDiffWithinAt
  exact ⟨B, ho, hy, fun _ ht => (hB ht).1, ha, ha.differentiableOn (by simp)⟩

/-- This applies directly to the full tuple returned by `immersion_patch`,
including the slot whose value is one. Take U to be the chart target. -/
theorem regular_retraction [FiniteDimensional ℂ G] (R : F → G) (x : F)
    (hs : ContDiffAt ℂ ∞ R x) (hr : Function.Injective (fderiv ℂ R x))
    {U : Set F} (hU : U ∈ 𝓝 x) :
    ∃ H : G → F, H ∘ R =ᶠ[𝓝 x] id ∧
      ∃ B : Set G, IsOpen B ∧ R x ∈ B ∧ MapsTo H B U ∧
        ContDiffOn ℂ ω H B ∧ DifferentiableOn ℂ H B := by
  obtain ⟨H, hH, hi⟩ := holomorphic_left_inverse R x hs hr
  refine ⟨H, hi, retraction_neighborhood (analytic_vector_germ hH) ?_⟩
  rwa [show H (R x) = x from hi.self_of_nhds]

variable {Y Z β : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z] [Fintype β] [DecidableEq β]
    {w : Y → β → ℂ} {p : Z → Y}

/-- In any incident projective patch the normalized tuple has a
holomorphic left inverse on an open ambient neighborhood. -/
theorem full_ratio_retraction (hw : RatioPatches w) (hp : Continuous p)
    (hg : AnalyticGerms F w p) (z : Z) (b : β) (hb : w (p z) b ≠ 0) :
    let c := chartAt F z
    let R := fun t j => (w (p (c.symm t)) b)⁻¹ * w (p (c.symm t)) j
    ContDiffAt ℂ ω R (c z) ∧
      ∃ H : (β → ℂ) → F, H ∘ R =ᶠ[𝓝 (c z)] id ∧
        ∃ B, IsOpen B ∧ R (c z) ∈ B ∧ MapsTo H B c.target ∧
          ContDiffOn ℂ ω H B ∧ DifferentiableOn ℂ H B := by
  intro c R
  obtain ⟨hs, hr⟩ := ratio_rank hw hp hg z b hb R (Eventually.of_forall fun _ _ => rfl)
  exact ⟨analytic_vector_germ hs, regular_retraction R (c z) hs hr
    (c.open_target.mem_nhds (c.map_source (mem_chart_source F z)))⟩

/-- Delete the denominator coordinate from the tuple. Inserting the
constant one before applying the left inverse gives the affine version. -/
theorem affine_ratio_retraction (hw : RatioPatches w) (hp : Continuous p)
    (hg : AnalyticGerms F w p) (z : Z) (b : β) (hb : w (p z) b ≠ 0) :
    let c := chartAt F z
    let R := fun t => affineRatios b (w (p (c.symm t)))
    ContDiffAt ℂ ω R (c z) ∧
      ∃ H : ({j // j ≠ b} → ℂ) → F, H ∘ R =ᶠ[𝓝 (c z)] id ∧
        ∃ B, IsOpen B ∧ R (c z) ∈ B ∧ MapsTo H B c.target ∧
          ContDiffOn ℂ ω H B ∧ DifferentiableOn ℂ H B := by
  intro c R
  let S := fun t j => (w (p (c.symm t)) b)⁻¹ * w (p (c.symm t)) j
  obtain ⟨hs, H, hi, B, ho, hm, _, ha, _⟩ := full_ratio_retraction hw hp hg z b hb
  have hz : z ∈ c.source := mem_chart_source F z
  have hb' : w (p (c.symm (c z))) b ≠ 0 := by rwa [c.left_inv hz]
  have hc := c.symm.continuousAt (c.map_source hz)
  have he : insertDen b ∘ R =ᶠ[𝓝 (c z)] S := by
    filter_upwards [(hp.continuousAt.comp hc).eventually ((hw b).1.eventually_mem hb')]
      with t ht
    exact funext (insert_at (show w (p (c.symm t)) b ≠ 0 from ht))
  have hl : (H ∘ insertDen b) ∘ R =ᶠ[𝓝 (c z)] id :=
    (he.fun_comp H).trans hi
  have hd : ContDiffAt ℂ ω (H ∘ insertDen b) (R (c z)) := by
    have hI : ContDiff ℂ ω (insertDen b) := contDiff_pi.mpr (insert_smooth b)
    apply ContDiffAt.comp _ _ hI.contDiffAt
    rw [show insertDen b (R (c z)) = S (c z) from he.self_of_nhds]
    exact ha.contDiffAt (ho.mem_nhds hm)
  refine ⟨contDiffAt_pi.mpr (fun j => contDiffAt_pi.mp hs j.val), H ∘ insertDen b, hl,
    retraction_neighborhood hd ?_⟩
  rw [show (H ∘ insertDen b) (R (c z)) = c z from hl.self_of_nhds]
  exact c.open_target.mem_nhds (c.map_source hz)

end MMPCheck.Projective
end
