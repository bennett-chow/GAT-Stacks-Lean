/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqConv
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqLocal
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqSeqMin

/-! # Uniform normal coordinates over M1-M4

`g2NormalCoord_of_children` proves `G2NormalCoordStatement` from four children, for the
symmetrised sequence `symPart (G k)` (same quadratic forms, hence same distances):
* M1 `G2SeqFamilyExpStatement`: the exponential maps `Exp k` exist and are `C^∞` on a fixed box
  `B(s₀, ρ) × B(x₀, ρ) × B(0, ρ)` for large `k`, with geodesics realising them;
* M2 `G2SeqExpConvStatement`: any such `Exp k` converge in `C^∞` to the limit exponential map
  on a smaller fixed box;
* M3 `SeqExpInverseStatement` (Euclidean): a uniform inverse function theorem with
  `C^∞`-convergent inverses `V k` on a fixed box, `Exp k (s, p, V k (s, y, p)) = y`;
* M4 `G2SeqGeodesicMinimizingStatement`: short geodesics minimise, with a radius uniform in `k`.
The limit clauses use the proved `coordFamilyExp` and `coordGeodesicMinimizing_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

section Sym

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The symmetric part `B ↦ ½ (B + Bᵀ)` of a bilinear form, as a continuous linear map. -/
def symPart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

theorem symPart_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    symPart E B v w = (1 / 2 : ℝ) * (B v w + B w v) := by
  simp [symPart]
  ring

theorem symPart_symm (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    symPart E B v w = symPart E B w v := by
  rw [symPart_apply, symPart_apply, add_comm]

theorem symPart_self (B : E →L[ℝ] E →L[ℝ] ℝ) (v : E) : symPart E B v v = B v v := by
  rw [symPart_apply]; ring

theorem symPart_of_symm {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v) :
    symPart E B = B := by
  ext v w
  rw [symPart_apply, hB w v]; ring

end Sym

/-- `C^∞` convergence on compacta is preserved by a continuous linear map on the left, when the
`G k` are only eventually `C^∞` on each compact set. -/
theorem mapCInf_clm_comp_of_eventually {X F' G' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {Ω : Set X} (hΩ : IsOpen Ω) (L : F' →L[ℝ] G') {G : ℕ → X → F'}
    {Ginf : X → F'}
    (hGs : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q)
    (hGinf : ContDiffOn ℝ ∞ Ginf Ω) (hconv : MapCInfConvergenceOnCompacts Ω G Ginf) :
    MapCInfConvergenceOnCompacts Ω (fun k q => L (G k q)) (fun q => L (Ginf q)) := by
  intro K hK hKU p ε hε
  have hL1 : (0 : ℝ) < ‖L‖ + 1 := by positivity
  obtain ⟨k0, hk0⟩ := hconv K hK hKU p (ε / (‖L‖ + 1)) (div_pos hε hL1)
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 (hGs K hKU hK)
  refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
  have hle : ((r : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  have hcd : ContDiffAt ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun y => G k y - Ginf y) x :=
    ((hk1 k (le_of_max_le_right hk) x hx).sub
      (hGinf.contDiffAt (hΩ.mem_nhds (hKU hx)))).of_le hle
  have heq : (fun y => L (G k y) - L (Ginf y)) = ⇑L ∘ fun y => G k y - Ginf y := by
    funext y; simp [Function.comp_apply, map_sub]
  have hbase : ‖iteratedFDeriv ℝ r (fun y => G k y - Ginf y) x‖ ≤ ε / (‖L‖ + 1) :=
    hk0 k (le_of_max_le_left hk) r hr x hx
  simp only [mapDerivNorm]
  rw [heq, ContinuousLinearMap.iteratedFDeriv_comp_left L hcd le_rfl]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fun y => G k y - Ginf y) x)‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ r (fun y => G k y - Ginf y) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ (‖L‖ + 1) * (ε / (‖L‖ + 1)) := by
        refine mul_le_mul (by linarith [norm_nonneg L]) hbase (norm_nonneg _) hL1.le
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hL1)

/-- The box `B(s₀, ρ) × B(x₀, ρ) × B(0, ρ)` of `(s, p, w)`. -/
def expBox {E : Type*} [NormedAddCommGroup E] (q₀ : ℝ × E) (ρ : ℝ) : Set (ℝ × E × E) :=
  Metric.ball q₀.1 ρ ×ˢ Metric.ball q₀.2 ρ ×ˢ Metric.ball 0 ρ

theorem expBox_mono {E : Type*} [NormedAddCommGroup E] (q₀ : ℝ × E) {r r' : ℝ}
    (h : r ≤ r') : expBox q₀ r ⊆ expBox q₀ r' :=
  Set.prod_mono (Metric.ball_subset_ball h)
    (Set.prod_mono (Metric.ball_subset_ball h) (Metric.ball_subset_ball h))

/-- **M1: uniform existence of the exponential maps.** Under the hypotheses of G2, with each
`G k` symmetric, each `q₀ ∈ Ω` has `ρ > 0` and maps `Exp k` such that, for large `k`, `Exp k` is
`C^∞` on `B(s₀, ρ) × B(x₀, ρ) × B(0, ρ)` and for each `(s, p, w)` there `Exp k (s, p, w) = γ 1`
for a `G k (s, ·)`-geodesic `γ` in the slice with `γ 0 = p`, `γ' 0 = w`.

True (checked by hand): on a compact neighbourhood `K` of `q₀` in `Ω`, for large `k` the `G k`
are `C^∞` with `c ≤ G k ≤ C` and `‖∂G k‖ ≤ C` uniformly (`C²` convergence), so the geodesic
field `(s, x, v) ↦ (0, v, accel)` has uniform bounds on a fixed box and its flow exists to time
`1` from initial velocities `‖w‖ < ρ`, `ρ` depending only on these bounds; it is `C^∞` in the
initial data (as in `coordFamilyExp`). -/
def G2SeqFamilyExpStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    (∀ k q (v w : E), G k q v w = G k q w v) →
    ∀ q₀ ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧ ∃ Exp : ℕ → ℝ × E × E → E, ∀ᶠ k in atTop,
      ContDiffOn ℝ ∞ (Exp k) (expBox q₀ ρ) ∧
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
        ∃ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G k (s, x)) γ γ' ∧
          γ 0 = p ∧ γ' 0 = w ∧ γ 1 = Exp k (s, p, w)

/-- **M2: convergence of the exponential maps.** Under the hypotheses of G2, with each `G k`
symmetric, if for large `k` the maps `Exp k` are `C^∞` on `B(s₀, ρ) × B(x₀, ρ) × B(0, ρ)` and
realised by `G k`-geodesics, and `Expinf` is `C^∞` there and realised by `Ginf`-geodesics, then
`Exp k → Expinf` in `C^∞` on compacta of a smaller box `B(s₀, ρ') × B(x₀, ρ') × B(0, ρ')`.

True (checked by hand): for `ρ'` small and `k` large, a geodesic with `‖γ' 0‖ < ρ'` has
conserved speed `≤ √C ρ'` while it stays in the compact neighbourhood `K` where `G k` is `C^∞`
and coercive, so (first exit time) it stays in `K` up to time `1`; there it is the unique
integral curve of the geodesic field, so `Exp k` is the time-`1` flow, and the flows converge in
`C^∞` with the fields (`MapCInfConvergenceOnCompacts.ode_solutionAt`). -/
def G2SeqExpConvStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    (∀ k q (v w : E), G k q v w = G k q w v) →
    ∀ q₀ ∈ Ω, ∀ ρ : ℝ, 0 < ρ → ∀ (Exp : ℕ → ℝ × E × E → E) (Expinf : ℝ × E × E → E),
    (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (Exp k) (expBox q₀ ρ) ∧
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
        ∃ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G k (s, x)) γ γ' ∧
          γ 0 = p ∧ γ' 0 = w ∧ γ 1 = Exp k (s, p, w)) →
    ContDiffOn ℝ ∞ Expinf (expBox q₀ ρ) →
    (∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
        ∃ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => Ginf (s, x)) γ γ' ∧
          γ 0 = p ∧ γ' 0 = w ∧ γ 1 = Expinf (s, p, w)) →
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ MapCInfConvergenceOnCompacts (expBox q₀ ρ') Exp Expinf

/-- **M3: a uniform inverse function theorem.** Let `Exp k → Expinf` in `C^∞` on compacta of
`B(s₀, ρ) × B(x₀, ρ) × B(0, ρ)`, with `Exp k` eventually and `Expinf` `C^∞` there, and
`Expinf (s, p, 0) = p`, `∂_w Expinf (s, p, 0) = id`. Then there are `0 < r ≤ ρ` and maps `V k`,
`Vinf` on `B(s₀, r) × B(x₀, r) × B(x₀, r)` of `(s, y, p)`, `V k` eventually `C^∞`, `Vinf` `C^∞`,
`V k → Vinf` in `C^∞` on compacta, with `‖V‖ < ρ` and `Exp (s, p, V (s, y, p)) = y`, for large
`k` and for the limit.

True (checked by hand): `F (s, p, w) = Expinf (s, p, w)` has `∂_w F = id` at `(s₀, x₀, 0)`,
hence `‖∂_w F - id‖ ≤ 1 / 4` on a fixed closed box, and for large `k` also `‖∂_w Exp k - id‖ ≤
1 / 2` there (`C¹` convergence); so `w ↦ w - (Exp k (s, p, w) - y)` is a contraction of a fixed
ball for `y` near `p`, uniformly in `k`, giving `V k`; it is `C^∞` (inverse function theorem)
and converges in `C^∞` (`CompactRootTube.exists_root_cInf`). -/
def SeqExpInverseStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (q₀ : ℝ × E)
    (ρ : ℝ), 0 < ρ → ∀ (Exp : ℕ → ℝ × E × E → E) (Expinf : ℝ × E × E → E),
    (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (Exp k) (expBox q₀ ρ)) →
    ContDiffOn ℝ ∞ Expinf (expBox q₀ ρ) →
    MapCInfConvergenceOnCompacts (expBox q₀ ρ) Exp Expinf →
    (∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, Expinf (s, p, 0) = p ∧
      fderiv ℝ (fun w => Expinf (s, p, w)) 0 = ContinuousLinearMap.id ℝ E) →
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∃ (V : ℕ → ℝ × E × E → E) (Vinf : ℝ × E × E → E),
      (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (V k) (distBox q₀ r)) ∧
      ContDiffOn ℝ ∞ Vinf (distBox q₀ r) ∧
      MapCInfConvergenceOnCompacts (distBox q₀ r) V Vinf ∧
      (∀ᶠ k in atTop, ∀ z ∈ distBox q₀ r,
        ‖V k z‖ < ρ ∧ Exp k (z.1, z.2.2, V k z) = z.2.1) ∧
      ∀ z ∈ distBox q₀ r, ‖Vinf z‖ < ρ ∧ Expinf (z.1, z.2.2, Vinf z) = z.2.1

/-- **`G2NormalCoordStatement` for a symmetric sequence, over M1-M4.** -/
theorem g2NormalCoord_symm_of_children (h1 : G2SeqFamilyExpStatement)
    (h2 : G2SeqExpConvStatement) (h3 : SeqExpInverseStatement)
    (h4 : G2SeqGeodesicMinimizingStatement) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set (ℝ × E)) (hΩ : IsOpen Ω)
    (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (hGinf : IsCoordMetricOn Ω Ginf)
    (hGs : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q)
    (hconv : MapCInfConvergenceOnCompacts Ω G Ginf) (hsym : ∀ k q (v w : E), G k q v w = G k q w v)
    (q₀ : ℝ × E) (hq₀ : q₀ ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∃ (V : ℕ → ℝ × E × E → E) (Vinf : ℝ × E × E → E),
      (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (V k) (distBox q₀ r)) ∧
      ContDiffOn ℝ ∞ Vinf (distBox q₀ r) ∧
      MapCInfConvergenceOnCompacts (distBox q₀ r) V Vinf ∧
      (∀ᶠ k in atTop, ∀ z ∈ distBox q₀ r,
        coordDistSq Ω (G k) z.1 z.2.1 z.2.2 = G k (z.1, z.2.2) (V k z) (V k z)) ∧
      ∀ z ∈ distBox q₀ r,
        coordDistSq Ω Ginf z.1 z.2.1 z.2.2 = Ginf (z.1, z.2.2) (Vinf z) (Vinf z) := by
  obtain ⟨ρi, hρi, Expinf, hEic, hEi⟩ := coordFamilyExp E ℝ Ω hΩ Ginf hGinf q₀ hq₀
  obtain ⟨ρ5, hρ5, hmin5⟩ := coordGeodesicMinimizing_of_children coordNormalGauss
    E ℝ Ω hΩ Ginf hGinf q₀ hq₀
  obtain ⟨ρ1, hρ1, Exp, hE1⟩ := h1 E Ω hΩ G Ginf hGinf hGs hconv hsym q₀ hq₀
  obtain ⟨ρ4, hρ4, hmin4⟩ := h4 E Ω hΩ G Ginf hGinf hGs hconv hsym q₀ hq₀
  set ρ := min (min ρi ρ1) (min ρ4 ρ5) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρi hρ1) (lt_min hρ4 hρ5)
  have hρi' : ρ ≤ ρi := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1' : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ4' : ρ ≤ ρ4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ5' : ρ ≤ ρ5 := (min_le_right _ _).trans (min_le_right _ _)
  have hE1' : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (Exp k) (expBox q₀ ρ) ∧
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
        ∃ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G k (s, x)) γ γ' ∧
          γ 0 = p ∧ γ' 0 = w ∧ γ 1 = Exp k (s, p, w) := by
    filter_upwards [hE1] with k hk
    exact ⟨hk.1.mono (expBox_mono q₀ hρ1'), fun s hs p hp w hw =>
      hk.2 s (Metric.ball_subset_ball hρ1' hs) p (Metric.ball_subset_ball hρ1' hp) w
        (Metric.ball_subset_ball hρ1' hw)⟩
  have hEic' : ContDiffOn ℝ ∞ Expinf (expBox q₀ ρ) := hEic.mono (expBox_mono q₀ hρi')
  have hEi' : ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
      ∃ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => Ginf (s, x)) γ γ' ∧
        γ 0 = p ∧ γ' 0 = w ∧ γ 1 = Expinf (s, p, w) := fun s hs p hp w hw =>
    (hEi s (Metric.ball_subset_ball hρi' hs) p (Metric.ball_subset_ball hρi' hp)).2.2 w
      (Metric.ball_subset_ball hρi' hw)
  obtain ⟨ρ', hρ', hρ'ρ, hconvE⟩ :=
    h2 E Ω hΩ G Ginf hGinf hGs hconv hsym q₀ hq₀ ρ hρ Exp Expinf hE1' hEic' hEi'
  obtain ⟨r, hr, hrρ', V, Vinf, hVs, hVi, hVconv, hVk, hVinf⟩ := h3 E q₀ ρ' hρ' Exp Expinf
    (hE1'.mono fun k hk => hk.1.mono (expBox_mono q₀ hρ'ρ))
    (hEic'.mono (expBox_mono q₀ hρ'ρ)) hconvE
    (fun s hs p hp => ⟨(hEi s (Metric.ball_subset_ball (hρ'ρ.trans hρi') hs) p
      (Metric.ball_subset_ball (hρ'ρ.trans hρi') hp)).1,
      (hEi s (Metric.ball_subset_ball (hρ'ρ.trans hρi') hs) p
      (Metric.ball_subset_ball (hρ'ρ.trans hρi') hp)).2.1⟩)
  have hrρ : r ≤ ρ := hrρ'.trans hρ'ρ
  refine ⟨r, hr, V, Vinf, hVs, hVi, hVconv, ?_, ?_⟩
  · filter_upwards [hVk, hE1', hmin4] with k hk hkE hkm
    rintro ⟨s, y, p⟩ ⟨hs, hy, hp⟩
    obtain ⟨hVρ, hVeq⟩ := hk (s, y, p) ⟨hs, hy, hp⟩
    have hs' : s ∈ Metric.ball q₀.1 ρ := Metric.ball_subset_ball hrρ hs
    have hp' : p ∈ Metric.ball q₀.2 ρ := Metric.ball_subset_ball hrρ hp
    obtain ⟨γ, γ', hγ, h0, h0', h1'⟩ := hkE.2 s hs' p hp' (V k (s, y, p))
      (Metric.ball_subset_ball hρ'ρ (mem_ball_zero_iff.2 hVρ))
    have hm := hkm s (Metric.ball_subset_ball hρ4' hs') p (Metric.ball_subset_ball hρ4' hp')
      (V k (s, y, p)) (lt_of_lt_of_le hVρ (hρ'ρ.trans hρ4')) γ γ' hγ h0 h0'
    rw [h1', hVeq] at hm
    exact hm
  · rintro ⟨s, y, p⟩ ⟨hs, hy, hp⟩
    obtain ⟨hVρ, hVeq⟩ := hVinf (s, y, p) ⟨hs, hy, hp⟩
    have hs' : s ∈ Metric.ball q₀.1 ρ := Metric.ball_subset_ball hrρ hs
    have hp' : p ∈ Metric.ball q₀.2 ρ := Metric.ball_subset_ball hrρ hp
    obtain ⟨γ, γ', hγ, h0, h0', h1'⟩ := hEi' s hs' p hp' (Vinf (s, y, p))
      (Metric.ball_subset_ball hρ'ρ (mem_ball_zero_iff.2 hVρ))
    have hm := hmin5 s (Metric.ball_subset_ball hρ5' hs') p (Metric.ball_subset_ball hρ5' hp')
      (Vinf (s, y, p)) (lt_of_lt_of_le hVρ (hρ'ρ.trans hρ5')) γ γ' hγ h0 h0'
    rw [h1', hVeq] at hm
    exact hm

/-- **`G2NormalCoordStatement` over M1-M4**, applied to the symmetrised sequence. -/
theorem g2NormalCoord_of_children (h1 : G2SeqFamilyExpStatement) (h2 : G2SeqExpConvStatement)
    (h3 : SeqExpInverseStatement) (h4 : G2SeqGeodesicMinimizingStatement) :
    G2NormalCoordStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv q₀ hq₀
  have hGs' : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K,
      ContDiffAt ℝ ∞ (fun q => symPart E (G k q)) q := fun K hK hKc =>
    (hGs K hK hKc).mono fun k hk q hq => (symPart E).contDiff.contDiffAt.comp q (hk q hq)
  have hconv' : MapCInfConvergenceOnCompacts Ω (fun k q => symPart E (G k q)) Ginf :=
    (mapCInf_clm_comp_of_eventually hΩ (symPart E) hGs hGinf.1 hconv).congr hΩ
      (fun _ _ _ => rfl) (fun q hq => (symPart_of_symm (hGinf.2.1 q hq)).symm)
  obtain ⟨r, hr, V, Vinf, hV1, hV2, hV3, hV4, hV5⟩ := g2NormalCoord_symm_of_children h1 h2 h3 h4
    E Ω hΩ (fun k q => symPart E (G k q)) Ginf hGinf hGs' hconv'
    (fun k q v w => symPart_symm _ v w) q₀ hq₀
  refine ⟨r, hr, V, Vinf, hV1, hV2, hV3, ?_, hV5⟩
  filter_upwards [hV4] with k hk z hz
  have h := hk z hz
  have hd : coordDistSq Ω (G k) z.1 z.2.1 z.2.2 =
      coordDistSq Ω (fun q => symPart E (G k q)) z.1 z.2.1 z.2.2 := by
    unfold coordDistSq
    rw [coordEDist_congr_quad (g' := fun x => symPart E (G k (z.1, x)))
      (fun x _ v => (symPart_self (G k (z.1, x)) v).symm)]
  rw [hd, h]
  exact symPart_self _ _

end RicciFlow.Analysis.Manifold
