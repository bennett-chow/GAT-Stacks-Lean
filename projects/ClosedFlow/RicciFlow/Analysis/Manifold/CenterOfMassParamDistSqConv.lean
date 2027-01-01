/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamBranch
import RicciFlow.Analysis.Manifold.CoordNormalGauss

/-! # Child A1 of local G2 over uniform normal coordinates

`g2DistSqConv_of_normal` proves `G2DistSqConvStatement` (A1) from one child,
`G2NormalCoordStatement`: on a fixed box `B(s₀, r) × B(x₀, r) × B(x₀, r)` there are maps
`V k (s, y, p)` (`= exp_{k,s,p}⁻¹ y`), eventually `C^∞` and converging in `C^∞` to `Vinf`, with
`d_{k,s}(y, p)² = G k (s, p) (V k, V k)` for large `k`, and likewise for `Ginf`. The rest is
composition (`MapCInfConvergenceOnCompacts.comp_of_finiteDimensional`), and the Hessian clause
comes from the proved `CoordDistSqSmoothStatement`.

A shortcut through one smooth family `H ((s, t), x)` with `H (·, t k, ·) = G k` and the proved
`CoordDistSqSmoothStatement` over the parameter `(s, t)` does not work for the full sequence: if
`H` is `C¹`, `‖G k - G j‖_{C⁰} ≤ L ‖t k - t j‖`, but a `C^∞`-null sequence can contain, for each
`j`, `2 ^ (j ^ 2)` terms pairwise `2 ^ (-j)` apart in `C⁰` (`2 ^ (-j)` times sign patterns of
`j ^ 2` bumps of width `1 / j ^ 2`), and no bounded subset of a finite-dimensional parameter
space holds that many `2 ^ (-j) / L`-separated points. It works only along fast subsequences,
whose radii are not controlled.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

/-- **Child of A1: uniform normal coordinates along the sequence.** Under the hypotheses of G2,
each `q₀ ∈ Ω` has `r > 0` and maps `V k`, `Vinf` on the box `B(s₀, r) × B(x₀, r) × B(x₀, r)` of
`(s, y, p)` such that `V k` is eventually `C^∞`, `Vinf` is `C^∞`, `V k → Vinf` in `C^∞` on
compacta, and `d_{k,s}(y, p)² = G k (s, p) (V k, V k)` for large `k`,
`d_{∞,s}(y, p)² = Ginf (s, p) (Vinf, Vinf)`.

True (checked by hand): `V k (s, y, p) = exp_{k,s,p}⁻¹ y`. For large `k` the `G k` are uniformly
`C²`-close to `Ginf` on a compact neighbourhood of `q₀`, so the geodesic flows exist on a fixed
box and converge in `C^∞` (smooth dependence on parameters, M1-M2), the inverse function theorem
holds on a fixed box with `C^∞`-convergent inverses (M3), and geodesics shorter than a uniform
radius minimise (M4, the Gauss lemma with uniform constants; the localization radius is uniform
by `coordEDistLocal`). -/
def G2NormalCoordStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    ∀ q₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ ∃ (V : ℕ → ℝ × E × E → E) (Vinf : ℝ × E × E → E),
      (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (V k) (distBox q₀ r)) ∧
      ContDiffOn ℝ ∞ Vinf (distBox q₀ r) ∧
      MapCInfConvergenceOnCompacts (distBox q₀ r) V Vinf ∧
      (∀ᶠ k in atTop, ∀ z ∈ distBox q₀ r,
        coordDistSq Ω (G k) z.1 z.2.1 z.2.2 = G k (z.1, z.2.2) (V k z) (V k z)) ∧
      ∀ z ∈ distBox q₀ r,
        coordDistSq Ω Ginf z.1 z.2.1 z.2.2 = Ginf (z.1, z.2.2) (Vinf z) (Vinf z)

theorem distBox_mono {E : Type*} [NormedAddCommGroup E] (q₀ : ℝ × E) {r r' : ℝ}
    (h : r ≤ r') : distBox q₀ r ⊆ distBox q₀ r' :=
  Set.prod_mono (Metric.ball_subset_ball h)
    (Set.prod_mono (Metric.ball_subset_ball h) (Metric.ball_subset_ball h))

theorem isOpen_distBox {E : Type*} [NormedAddCommGroup E] (q₀ : ℝ × E) (r : ℝ) :
    IsOpen (distBox q₀ r) :=
  Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)

/-- **A1 over uniform normal coordinates.** -/
theorem g2DistSqConv_of_normal (hN : G2NormalCoordStatement) : G2DistSqConvStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv q₀ hq₀
  obtain ⟨r₁, hr₁, V, Vinf, hVs, hVinf, hVconv, hVk, hVi⟩ :=
    hN E Ω hΩ G Ginf hGinf hGs hconv q₀ hq₀
  obtain ⟨r₂, hr₂, hsub₂, -, hhess⟩ :=
    coordDistSqSmooth_of_children (coordGeodesicMinimizing_of_children coordNormalGauss)
      E ℝ Ω hΩ Ginf hGinf q₀ hq₀
  set r := min r₁ (r₂ / 2) with hrdef
  have hr : 0 < r := lt_min hr₁ (by positivity)
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have hrr₂ : r ≤ r₂ / 2 := min_le_right _ _
  set Kc : Set (ℝ × E) := Metric.closedBall q₀.1 (r₂ / 2) ×ˢ Metric.closedBall q₀.2 (r₂ / 2)
    with hKcdef
  set U : Set (ℝ × E) := Metric.ball q₀.1 (r₂ / 2) ×ˢ Metric.ball q₀.2 (r₂ / 2) with hUdef
  have hKcΩ : Kc ⊆ Ω := (Set.prod_mono (Metric.closedBall_subset_ball (by linarith))
    (Metric.closedBall_subset_ball (by linarith))).trans hsub₂
  have hKc : IsCompact Kc := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hUK : U ⊆ Kc := Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hUo : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hUΩ : U ⊆ Ω := hUK.trans hKcΩ
  have hbox := isOpen_distBox q₀ r
  have hboxsub : distBox q₀ r ⊆ distBox q₀ r₁ := distBox_mono q₀ hrr₁
  have hπ : ContDiff ℝ ∞ fun z : ℝ × E × E => (z.1, z.2.2) := by fun_prop
  have hπmaps : MapsTo (fun z : ℝ × E × E => (z.1, z.2.2)) (distBox q₀ r) U :=
    fun z hz => ⟨Metric.ball_subset_ball hrr₂ hz.1, Metric.ball_subset_ball hrr₂ hz.2.2⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (((hGs Kc hKcΩ hKc).and hVs).and hVk)
  set G' : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun k => if k₀ ≤ k then G k else Ginf
    with hG'def
  set V' : ℕ → ℝ × E × E → E := fun k => if k₀ ≤ k then V k else Vinf with hV'def
  have hGinfU : ContDiffOn ℝ ∞ Ginf U := hGinf.1.mono hUΩ
  have hVinfb : ContDiffOn ℝ ∞ Vinf (distBox q₀ r) := hVinf.mono hboxsub
  have hG'c : ∀ k, ContDiffOn ℝ ∞ (G' k) U := by
    intro k
    by_cases hk : k₀ ≤ k
    · simp only [hG'def, hk, ↓reduceIte]
      exact fun q hq => ((hk₀ k hk).1.1 q (hUK hq)).contDiffWithinAt
    · simp only [hG'def, hk, ↓reduceIte]
      exact hGinfU
  have hV'c : ∀ k, ContDiffOn ℝ ∞ (V' k) (distBox q₀ r) := by
    intro k
    by_cases hk : k₀ ≤ k
    · simp only [hV'def, hk, ↓reduceIte]
      exact (hk₀ k hk).1.2.mono hboxsub
    · simp only [hV'def, hk, ↓reduceIte]
      exact hVinfb
  have hG'conv : MapCInfConvergenceOnCompacts U G' Ginf :=
    MapCInfConvergenceOnCompacts.congr_eventually
      (fun K hK hKU => hconv K hK (hKU.trans hUΩ)) hUo
      (eventually_atTop.2 ⟨k₀, fun k hk q _ => by simp only [hG'def, hk, ↓reduceIte]⟩)
      (fun _ _ => rfl)
  have hV'conv : MapCInfConvergenceOnCompacts (distBox q₀ r) V' Vinf :=
    MapCInfConvergenceOnCompacts.congr_eventually
      (fun K hK hKU => hVconv K hK (hKU.trans hboxsub)) hbox
      (eventually_atTop.2 ⟨k₀, fun k hk q _ => by simp only [hV'def, hk, ↓reduceIte]⟩)
      (fun _ _ => rfl)
  have hGπ := hG'conv.precomp hbox hUo hπ.contDiffOn hπmaps hG'c hGinfU
  have hGπc : ∀ k, ContDiffOn ℝ ∞ (fun z : ℝ × E × E => G' k (z.1, z.2.2)) (distBox q₀ r) :=
    fun k => (hG'c k).comp hπ.contDiffOn hπmaps
  have hGπi : ContDiffOn ℝ ∞ (fun z : ℝ × E × E => Ginf (z.1, z.2.2)) (distBox q₀ r) :=
    hGinfU.comp hπ.contDiffOn hπmaps
  have hpair := mapCInfConvergence_prodMk hbox hGπ hV'conv hGπc hGπi hV'c hVinfb
  have hev : ContDiff ℝ ∞ fun w : (E →L[ℝ] E →L[ℝ] ℝ) × E => w.1 w.2 w.2 :=
    (contDiff_fst.clm_apply contDiff_snd).clm_apply contDiff_snd
  have hcomp := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional hbox isOpen_univ hpair
    (mapCInfConvergence_const fun w : (E →L[ℝ] E →L[ℝ] ℝ) × E => w.1 w.2 w.2)
    (fun k => (hGπc k).prodMk (hV'c k)) (hGπi.prodMk hVinfb) (fun _ => hev.contDiffOn)
    hev.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  have hEk : ∀ k, k₀ ≤ k → EqOn (fun z : ℝ × E × E => coordDistSq Ω (G k) z.1 z.2.1 z.2.2)
      (fun z => G' k (z.1, z.2.2) (V' k z) (V' k z)) (distBox q₀ r) := by
    intro k hk z hz
    simp only [hG'def, hV'def, hk, ↓reduceIte]
    exact (hk₀ k hk).2 z (hboxsub hz)
  have hEi : EqOn (fun z : ℝ × E × E => coordDistSq Ω Ginf z.1 z.2.1 z.2.2)
      (fun z => Ginf (z.1, z.2.2) (Vinf z) (Vinf z)) (distBox q₀ r) :=
    fun z hz => hVi z (hboxsub hz)
  refine ⟨r, hr, (Set.prod_mono (Metric.ball_subset_ball (by linarith))
    (Metric.ball_subset_ball (by linarith))).trans hsub₂, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop k₀] with k hk
    exact (hev.comp_contDiffOn ((hGπc k).prodMk (hV'c k))).congr (hEk k hk)
  · exact (hev.comp_contDiffOn (hGπi.prodMk hVinfb)).congr hEi
  · exact hcomp.congr_eventually hbox (eventually_atTop.2 ⟨k₀, hEk⟩) hEi
  · intro s hs p hp
    exact hhess s (Metric.ball_subset_ball (by linarith) hs) p
      (Metric.ball_subset_ball (by linarith) hp)

end RicciFlow.Analysis.Manifold
