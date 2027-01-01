/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedPinchedNeck

/-!
# Smooth marked limits along escaping times of one family of centers

For any original sequence of times tending to infinity, some subsequence has a
genuinely marked cylindrical limit with the specified physical centers, length scales,
and limiting link metric. This hypothesis concerns centers only. It implies quantitative
pinched level collars at all large times and cylindrical charts at all points within
any fixed multiple of the centers' growing spatial radii.
-/

open Set Filter Manifold Function Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator BryantLaw
noncomputable section
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M}

/-- Subsequence convergence at the centers of a physical one-parameter family.
The length scale is that of the pointed smooth convergence before pullback.
No assumption on points sampled away from these centers occurs here. -/
structure MarkedCenterLimits (g : SmoothRiemannianMetric I₄ M)
    (z : ℝ → M) (c : ℝ → ℝ) (k : ℝ) : Prop where
  link_pos : 0 < k
  subseq : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ D : MarkedRoundCylinderConvergence g,
      D.linkScale = k ∧ (∀ n, D.chart n (D.angle,0) = z (t (σ n))) ∧
      (∀ n, D.scale n = c (t (σ n))) ∧ ∀ W : ℝ, 0 < W → D.GramOn W

namespace MarkedCenterLimits
variable [T3Space M] {z : ℝ → M} {c : ℝ → ℝ} {k : ℝ} (H : MarkedCenterLimits g z c k)

omit [T3Space M] in
private theorem metric_eq {D : MarkedRoundCylinderConvergence g} (h : D.linkScale = k) :
    scaleMetric D.linkScale D.linkScale_pos roundLinkMetric =
      scaleMetric k H.link_pos roundLinkMetric := by subst k; rfl

include H in
omit [T3Space M] in
/-- Positive physical chart scales at the sampled centers force eventual positivity
throughout the parameter family. -/
theorem eventually_scale_pos : ∀ᶠ t in atTop, 0 < c t := by
  by_contra hn
  obtain ⟨t,ht,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨σ,_,D,_,_,hscale,_⟩ := H.subseq t ht
  exact hbad (σ 0) ((hscale 0) ▸ D.scale_pos 0)

include H in
omit [T3Space M] in
/-- The scales tend to zero throughout the entire time family. -/
theorem scale_tendsto_zero : Tendsto c atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  obtain ⟨t,ht,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨σ,_,D,_,_,hscale,_⟩ := H.subseq t ht
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.mp D.scale_zero) ε hε).exists
  exact hbad (σ n) ((hscale n) ▸ hn)

include H in
/-- Physical centers in every fixed multiple of the spatial radius have scalar-radius
charts centered at those exact points. The multiple can be arbitrarily large. -/
theorem charts_on_center_balls {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {p : ℕ → M}
    (L : ℝ) (hp : ∀ᶠ n in atTop, p n ∈ riemannianBallOf g (z (t n)) (L / c (t n))) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (PointedScalarCylinderCharts g (p ∘ ρ)) := by
  obtain ⟨σ,hσ,D,hk,hz,hc,hgram⟩ := H.subseq t ht
  obtain ⟨d,hd,hD⟩ := exists_finite_round_link_distance_bound
    (scaleMetric k H.link_pos roundLinkMetric)
  let r := 2 * (d + 2) + |L| + 1
  let b := 12 * r + 1
  let A := d + b + 1
  let W := A + 1
  have hr : 2 * (d + 2) < r := by dsimp [r]; linarith [abs_nonneg L]
  have hrL : L ≤ 6*r := by dsimp [r]; linarith [le_abs_self L,abs_nonneg L]
  have hb : 12*r < b := lt_add_one _
  have hA : d+b < A := lt_add_one _
  have hW : A < W := lt_add_one _
  have hW' : b < W := by linarith
  have hW₀ : 0 < W := by linarith
  have hlink := H.metric_eq hk
  have hballs := D.eventually_cylinder_bands hd (hlink ▸ hD)
    (by norm_num : (0 : ℝ) < 2) hr hb hA hW (hgram W hW₀)
  have hsample : ∀ᶠ n in atTop, p (σ n) ∈ D.chart n '' (univ ×ˢ Icc (-b) b) := by
    filter_upwards [hballs,hσ.tendsto_atTop.eventually hp] with n hn hp'
    rw [← hz n,← hc n] at hp'
    have hin : p (σ n) ∈ riemannianBallOf g (D.chart n (D.angle,0)) (6*r / D.scale n) :=
      lt_of_lt_of_le hp' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hrL
        (D.scale_pos n).le))
    obtain ⟨x,hx,hx'⟩ := hn.2.1 hin
    exact ⟨x,⟨hx.1,Ioo_subset_Icc_self hx.2⟩,hx'⟩
  obtain ⟨τ,hτ,htau⟩ := D.exists_pointedScalarCharts_on_slab (by linarith) hW'
    (hgram W hW₀) (p := p ∘ σ) hsample
  exact ⟨σ ∘ τ,hσ.comp hτ,htau⟩

/-- Every sufficiently late center has a pinched potential level with fixed collar
widths. Each radius and scalar bound is calibrated by the prescribed physical scale. -/
theorem eventually_pinchedLevelNecks [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯}
    (hs : gradientRicciSoliton g (-f) 0) {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    {d r b A : ℝ} (hd : 0 ≤ d) (hdiam : ∀ p q, riemannianEDistOf
      (scaleMetric k H.link_pos roundLinkMetric) p q ≤ ENNReal.ofReal d)
    (hr : 2 * (d + 2) < r) (hb : 12 * r < b) (hA : d + (b + 1) < A) :
    ∀ᶠ t in atTop, Nonempty (PinchedLevelNeck g f (z t) (r / c t) (2*A / c t)
      (b + 1/4) ((6/k + 1) * c t ^ 2)) := by
  by_contra hbad
  obtain ⟨t,ht,hfail⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  obtain ⟨σ,hσ,D,hk,hz,hc,hgram⟩ := H.subseq t ht
  have hlink := H.metric_eq hk
  have h := D.eventually_pinchedLevelNecks hd (hlink ▸ hdiam)
    hr hb hA (lt_add_one A) (hgram (A+1) (by linarith)) hs hE
  obtain ⟨n,hn⟩ := h.exists
  rw [hz n, hc n, hk] at hn
  exact hfail (σ n) hn

end MarkedCenterLimits
end BryantBlueprint
