/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Topology.Manifold.SmoothInterval

/-! # Global finite-order variations realizing one local germ

This extends only the two real parameters of a local variation. It does
not extend a characteristic flow or a diffeomorphism beyond its domain.
Finite order is explicit: smoothness at one point need not provide one
neighborhood on which all orders are simultaneously smooth.
-/
noncomputable section
open Set Filter DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A finite-order two-parameter germ is represented by a global variation
of that order, agreeing on a genuine open rectangle around the point. -/
theorem characteristic_exists_global_finite_variation_germ
    {n : ℕ} {F : ℝ × ℝ → M} {t : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n F (t, 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℝ × ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I n G ∧
        EqOn G F (Ioo (t-δ) (t+δ) ×ˢ Ioo (-δ) δ) := by
  obtain ⟨U,hU,hFU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hF
  obtain ⟨V,hVU,hV,hpoint⟩ := mem_nhds_iff.mp hU
  have hsub : ({t} ×ˢ Icc (0 : ℝ) 0) ⊆ V := by
    rintro ⟨s,r⟩ ⟨hs,hr⟩
    have hs' : s = t := mem_singleton_iff.mp hs
    have hr' : r = 0 := le_antisymm hr.2 hr.1
    subst s
    subst r
    exact hpoint
  obtain ⟨δ,hδ,hδV⟩ := exists_rectangle_margin (show (0 : ℝ) ≤ 0 from le_rfl) hV hsub
  obtain ⟨σ,hσ,hσid,_,hσrange⟩ := DifferentialGeometry.exists_smooth_time_clamp
    (t-δ/3) (t+δ/3) (δ/3) (by linarith) (by positivity)
  obtain ⟨ρ,hρ,hρid,_,hρrange⟩ := DifferentialGeometry.exists_smooth_time_clamp
    (-(δ/3)) (δ/3) (δ/3) (by linarith) (by positivity)
  have hrange (p : ℝ × ℝ) : (σ p.1,ρ p.2) ∈ V := by
    apply hδV
    have hs := hσrange p.1
    have hr := hρrange p.2
    constructor <;> constructor <;> linarith [hs.1,hs.2,hr.1,hr.2]
  have hclamp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n
      (fun p : ℝ × ℝ => (σ p.1,ρ p.2)) :=
    ((hσ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd)).contMDiff.of_le (by simp)
  refine ⟨δ/3,by positivity,fun p => F (σ p.1,ρ p.2),
    (hFU.mono hVU).comp_contMDiff hclamp hrange,?_⟩
  intro p hp
  change F (σ p.1,ρ p.2) = F p
  rw [hσid p.1 ⟨hp.1.1.le,hp.1.2.le⟩,hρid p.2 ⟨hp.2.1.le,hp.2.2.le⟩]

end RicciFlow.VolumeDichotomy
