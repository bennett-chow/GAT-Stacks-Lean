/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CompactJetBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction

/-! # Uniform first metric jet and coercivity at the central slice of the moving charts -/

noncomputable section
open Manifold Filter Metric Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- One common bound for the inverse ellipticity and the first metric derivative on the
entire central sphere, valid at all sufficiently large rescalings. -/
theorem polarGramModel_unit_bounds (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) :
    ∃ J ≥ 0, ∃ D ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ y : Cart, ‖y‖ = 1 →
      (∀ v : Cart, ‖v‖^2 ≤ J * polarGramModel C R 0 y v v) ∧
      ‖fderiv ℝ (polarGramModel C R 0) y‖ ≤ D := by
  let S := sphere (0:Cart) 1
  have hS : IsCompact S := isCompact_sphere ..
  let K := ({0} : Set ℝ) ×ˢ S
  have hk : IsCompact K := isCompact_singleton.prod hS
  obtain ⟨c,hc,_,_,hh⟩ := eventually_logPolarGram_elliptic C he.uniform_round he.scalar_leading K hk
    (fun q hq => by
      obtain ⟨ht,hy⟩ := hq
      have ht₀ : q.1 = 0 := ht
      have hy₁ : ‖q.2‖ = 1 := by simpa [S] using hy
      exact ⟨by rw [ht₀]; norm_num,norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero)⟩)
  obtain ⟨B,hB⟩ : ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, ∀ y ∈ S,
      ‖fderiv ℝ (polarGramModel C R 0) y‖ ≤ B := by
    apply compact_bound_of_product_bounds hS
    intro y hy
    let L := (atTop : Filter ℝ) ×ˢ 𝓝 y
    have hy₁ : ‖y‖ = 1 := by simpa [S] using hy
    have hg := polarGramModel_spatial_jets C hs he.curvature he.uniform_round he.angular_jets
      he.scalar_leading (tendsto_fst : Tendsto Prod.fst L atTop)
      (tendsto_const_nhds (x := (0:ℝ))) (tendsto_snd : Tendsto Prod.snd L (𝓝 y))
      (by norm_num) (norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero)) 1
    exact MovingJetBound.zero_iff.mp hg.fderiv
  refine ⟨c⁻¹,(inv_pos.mpr hc).le,max B 0,le_max_right ..,?_⟩
  filter_upwards [hB,hh] with R hj hell y hy
  have hyS : y ∈ S := by simpa [S] using hy
  refine ⟨fun v => ?_,(hj y hyS).trans (le_max_left ..)⟩
  have hl := (hell (0,y) ⟨rfl,hyS⟩ v).1
  rw [polarGramModel_apply]
  calc ‖v‖^2 = c⁻¹ * (c*‖v‖^2) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hc.le)

end BryantLaw
