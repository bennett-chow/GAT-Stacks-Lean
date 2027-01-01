/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqFlowField

/-! # Uniform normal coordinates over M1′ and M4

M1′ `G2SeqGeodFlowStatement` replaces M1 and M2 of `CenterOfMassParamDistSqExp`: integral curves
of the geodesic fields `field (G k)` on `[0, 1]`, from a fixed box of initial data, staying over
a fixed relatively compact `Ω₀` with `closure Ω₀ ⊆ Ω`, for large `k` and for the limit.
`exp_of_flow` derives from these curves the exponential maps `Exp k`, `C^∞` and realised by
geodesics for large `k`, converging in `C^∞` (padding the early `k` with the limit, so that
`MapCInfConvergenceOnCompacts.ode_solutionAt` applies). `g2NormalCoord_of_flow` proves
`G2NormalCoordStatement` from M1′ and M4, with M3 (`seqExpInverse`) proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

open CoordFamilyExp

/-- **M1′: uniform geodesic flow.** Under the hypotheses of G2, with each `G k` symmetric, each
`q₀ ∈ Ω` has an open `Ω₀` with compact closure inside `Ω` and `ρ > 0` such that from every
`(s, p, w) ∈ B(s₀, ρ) × B(x₀, ρ) × B(0, ρ)` there are integral curves on `[0, 1]` of the geodesic
fields `field Ginf` and, for large `k`, `field (G k)`, staying over `Ω₀`.

True (checked by hand): take `Ω₀` a ball around `q₀` whose closure lies in `Ω`. For large `k`, on
`closure Ω₀` the `G k` are `C^∞` with `c ‖v‖² ≤ G k ≤ C ‖v‖²` and `‖∂G k‖ ≤ C` (`C¹`
convergence). Along an integral curve `s` is constant and `G k (s, x) (v, v)` is conserved, so
`‖v‖ ≤ √(C / c) ‖w‖` and `‖x - p‖ ≤ √(C / c) ρ t` while the curve stays over `Ω₀`; for
`ρ (1 + √(C / c))` below the distance from `q₀` to the complement of `Ω₀`, the curve stays in a
compact part of the domain of the `C^∞` field, so it extends to time `1`. `ρ` depends only on
`c, C, Ω₀`, hence is fixed before `k`. -/
def G2SeqGeodFlowStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    (∀ k q (v w : E), G k q v w = G k q w v) →
    ∀ q₀ ∈ Ω, ∃ Ω₀ : Set (ℝ × E), IsOpen Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ (γ : ℕ → ℝ × E × E → ℝ → ℝ × E × E)
        (γinf : ℝ × E × E → ℝ → ℝ × E × E),
      (∀ z ∈ expBox q₀ ρ, γinf z 0 = z ∧
        IsIntegralCurveOn (γinf z) (fun _ => field Ginf) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((γinf z t).1, (γinf z t).2.1) ∈ Ω₀) ∧
      ∀ᶠ k in atTop, ∀ z ∈ expBox q₀ ρ, γ k z 0 = z ∧
        IsIntegralCurveOn (γ k z) (fun _ => field (G k)) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((γ k z t).1, (γ k z t).2.1) ∈ Ω₀

/-- The projection `(s, x, v) ↦ x`. -/
def projX (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (ℝ × E × E) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))

theorem projX_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : ℝ × E × E) :
    projX E z = z.2.1 := rfl

/-- **Exponential maps from M1′.** The time-`1` positions of the curves are, for large `k`,
`C^∞` maps realised by geodesics of the slices, converging in `C^∞` to the limit ones. -/
theorem exp_of_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set (ℝ × E)} {G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hGinf : IsCoordMetricOn Ω Ginf)
    (hGs : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q)
    (hconv : MapCInfConvergenceOnCompacts Ω G Ginf) (hsym : ∀ k q (v w : E), G k q v w = G k q w v)
    {Ω₀ : Set (ℝ × E)} (hΩ₀ : IsOpen Ω₀) (hcpt : IsCompact (closure Ω₀)) (hsub : closure Ω₀ ⊆ Ω)
    {q₀ : ℝ × E} {ρ : ℝ} {γ : ℕ → ℝ × E × E → ℝ → ℝ × E × E}
    {γinf : ℝ × E × E → ℝ → ℝ × E × E}
    (hγinf : ∀ z ∈ expBox q₀ ρ, γinf z 0 = z ∧
      IsIntegralCurveOn (γinf z) (fun _ => field Ginf) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((γinf z t).1, (γinf z t).2.1) ∈ Ω₀)
    (hγ : ∀ᶠ k in atTop, ∀ z ∈ expBox q₀ ρ, γ k z 0 = z ∧
      IsIntegralCurveOn (γ k z) (fun _ => field (G k)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((γ k z t).1, (γ k z t).2.1) ∈ Ω₀) :
    ∃ Exp : ℕ → ℝ × E × E → E,
      (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (Exp k) (expBox q₀ ρ) ∧ ∀ z ∈ expBox q₀ ρ,
        IsCoordGeodesic {x | (z.1, x) ∈ Ω} (fun x => G k (z.1, x)) (fun t => (γ k z t).2.1)
          (fun t => (γ k z t).2.2) ∧ γ k z 0 = z ∧ Exp k z = (γ k z 1).2.1) ∧
      MapCInfConvergenceOnCompacts (expBox q₀ ρ) Exp (fun z => (γinf z 1).2.1) := by
  have hsub0 : Ω₀ ⊆ Ω := subset_closure.trans hsub
  have hGinf0 : IsCoordMetricOn Ω₀ Ginf :=
    ⟨hGinf.1.mono hsub0, fun q hq => hGinf.2.1 q (hsub0 hq), fun q hq => hGinf.2.2 q (hsub0 hq)⟩
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 ((eventually_isCoordMetricOn hGinf hGs hconv hsym hcpt hsub).and hγ)
  have hA : IsOpen (expBox q₀ ρ) := isOpen_expBox q₀ ρ
  have hGp : ∀ n, IsCoordMetricOn Ω₀ (if N ≤ n then G n else Ginf) := by
    intro n
    by_cases hn : N ≤ n
    · simp only [hn, ↓reduceIte]; exact (hN n hn).1
    · simp only [hn, ↓reduceIte]; exact hGinf0
  have hconv0 : MapCInfConvergenceOnCompacts Ω₀ G Ginf := fun K hK hKU =>
    hconv K hK (hKU.trans hsub0)
  have hconvp : MapCInfConvergenceOnCompacts Ω₀ (fun n => if N ≤ n then G n else Ginf) Ginf :=
    hconv0.congr_eventually hΩ₀
      (eventually_atTop.2 ⟨N, fun n hn q _ => by simp only [hn, ↓reduceIte]⟩) (fun _ _ => rfl)
  have hγp : ∀ n, ∀ z ∈ expBox q₀ ρ, (if N ≤ n then γ n else γinf) z 0 = z ∧
      IsIntegralCurveOn ((if N ≤ n then γ n else γinf) z)
        (fun _ => field (if N ≤ n then G n else Ginf)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (((if N ≤ n then γ n else γinf) z t).1,
        ((if N ≤ n then γ n else γinf) z t).2.1) ∈ Ω₀ := by
    intro n z hz
    by_cases hn : N ≤ n
    · simp only [hn, ↓reduceIte]; exact (hN n hn).2 z hz
    · simp only [hn, ↓reduceIte]; exact hγinf z hz
  have hcd : ∀ n, ContDiffOn ℝ ∞ (fun z => (if N ≤ n then γ n else γinf) z 1) (expBox q₀ ρ) :=
    fun n => flowEnd_contDiffOn hΩ₀ (hGp n) hA (hγp n)
  have hcdinf : ContDiffOn ℝ ∞ (fun z => γinf z 1) (expBox q₀ ρ) :=
    flowEnd_contDiffOn hΩ₀ hGinf0 hA hγinf
  have hlim := flowEnd_mapCInf hΩ₀ hGp hGinf0 hconvp hA
    (fun n z hz => ⟨(hγp n z hz).1, (hγp n z hz).2.1⟩) hγinf
  refine ⟨fun n z => projX E ((if N ≤ n then γ n else γinf) z 1), ?_,
    mapCInfConvergence_clm hA (projX E) hlim hcd hcdinf⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  refine ⟨(projX E).contDiff.comp_contDiffOn (hcd k), fun z hz => ?_⟩
  have h := (hN k hk).2 z hz
  have hgeo := isCoordGeodesic_of_integralCurve hΩ₀ hsub0 (hN k hk).1 h.2.1 h.2.2
  rw [h.1] at hgeo
  exact ⟨hgeo, h.1, by simp only [hk, ↓reduceIte, projX_apply]⟩

/-- **`G2NormalCoordStatement` for a symmetric sequence, over M1′ and M4** (M3 proved). -/
theorem g2NormalCoord_symm_of_flow (h1 : G2SeqGeodFlowStatement)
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
  obtain ⟨Ω₀, hΩ₀, hcpt, hsub, ρ1, hρ1, γ, γinf, hγinf, hγ⟩ :=
    h1 E Ω hΩ G Ginf hGinf hGs hconv hsym q₀ hq₀
  obtain ⟨ρ4, hρ4, hmin4⟩ := h4 E Ω hΩ G Ginf hGinf hGs hconv hsym q₀ hq₀
  obtain ⟨Exp, hEk, hEconv⟩ := exp_of_flow hGinf hGs hconv hsym hΩ₀ hcpt hsub hγinf hγ
  have hsub0 : Ω₀ ⊆ Ω := subset_closure.trans hsub
  set ρ := min (min ρi ρ1) (min ρ4 ρ5) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρi hρ1) (lt_min hρ4 hρ5)
  have hρi' : ρ ≤ ρi := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1' : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ4' : ρ ≤ ρ4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ5' : ρ ≤ ρ5 := (min_le_right _ _).trans (min_le_right _ _)
  have hEic' : ContDiffOn ℝ ∞ Expinf (expBox q₀ ρ) := hEic.mono (expBox_mono q₀ hρi')
  have hEi' : ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
      ∃ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => Ginf (s, x)) γ γ' ∧
        γ 0 = p ∧ γ' 0 = w ∧ γ 1 = Expinf (s, p, w) := fun s hs p hp w hw =>
    (hEi s (Metric.ball_subset_ball hρi' hs) p (Metric.ball_subset_ball hρi' hp)).2.2 w
      (Metric.ball_subset_ball hρi' hw)
  have hid : ∀ z ∈ expBox q₀ ρ, Expinf z = (γinf z 1).2.1 := by
    rintro ⟨s, p, w⟩ ⟨hs, hp, hw⟩
    obtain ⟨h0, hint, hstay⟩ := hγinf (s, p, w) (expBox_mono q₀ hρ1' ⟨hs, hp, hw⟩)
    obtain ⟨g, g', hg, hg0, hg0', hg1⟩ := hEi' s hs p hp w hw
    have hg2 : IsCoordGeodesic {x | ((γinf (s, p, w) 0).1, x) ∈ Ω}
        (fun x => Ginf ((γinf (s, p, w) 0).1, x)) g g' := by rw [h0]; exact hg
    have he := endpoint_eq_of_isCoordGeodesic hΩ hGinf hint (fun t ht => hsub0 (hstay t ht)) hg2
      (by rw [h0]; exact hg0) (by rw [h0]; exact hg0')
    rw [← hg1, he]
  have hconv1 : MapCInfConvergenceOnCompacts (expBox q₀ ρ) Exp (fun z => (γinf z 1).2.1) :=
    fun K hK hKU => hEconv K hK (hKU.trans (expBox_mono q₀ hρ1'))
  have hconvE : MapCInfConvergenceOnCompacts (expBox q₀ ρ) Exp Expinf :=
    hconv1.congr (isOpen_expBox q₀ ρ) (fun _ _ _ => rfl) hid
  obtain ⟨r, hr, hrρ, V, Vinf, hVs, hVi, hVconv, hVk, hVinf⟩ := seqExpInverse E q₀ ρ hρ Exp Expinf
    (hEk.mono fun k hk => hk.1.mono (expBox_mono q₀ hρ1')) hEic' hconvE
    (fun s hs p hp => ⟨(hEi s (Metric.ball_subset_ball hρi' hs) p
      (Metric.ball_subset_ball hρi' hp)).1,
      (hEi s (Metric.ball_subset_ball hρi' hs) p (Metric.ball_subset_ball hρi' hp)).2.1⟩)
  refine ⟨r, hr, V, Vinf, hVs, hVi, hVconv, ?_, ?_⟩
  · filter_upwards [hVk, hEk, hmin4] with k hk hkE hkm
    rintro ⟨s, y, p⟩ ⟨hs, hy, hp⟩
    obtain ⟨hVρ, hVeq⟩ := hk (s, y, p) ⟨hs, hy, hp⟩
    have hs' : s ∈ Metric.ball q₀.1 ρ := Metric.ball_subset_ball hrρ hs
    have hp' : p ∈ Metric.ball q₀.2 ρ := Metric.ball_subset_ball hrρ hp
    have hz : (s, p, V k (s, y, p)) ∈ expBox q₀ ρ1 :=
      ⟨Metric.ball_subset_ball hρ1' hs', Metric.ball_subset_ball hρ1' hp',
        mem_ball_zero_iff.2 (lt_of_lt_of_le hVρ hρ1')⟩
    obtain ⟨hgeo, h0, hExp⟩ := hkE.2 _ hz
    have hm := hkm s (Metric.ball_subset_ball hρ4' hs') p (Metric.ball_subset_ball hρ4' hp')
      (V k (s, y, p)) (lt_of_lt_of_le hVρ hρ4') _ _ hgeo
      (by simp only [h0]) (by simp only [h0])
    beta_reduce at hm
    rw [← hExp, hVeq] at hm
    exact hm
  · rintro ⟨s, y, p⟩ ⟨hs, hy, hp⟩
    obtain ⟨hVρ, hVeq⟩ := hVinf (s, y, p) ⟨hs, hy, hp⟩
    have hs' : s ∈ Metric.ball q₀.1 ρ := Metric.ball_subset_ball hrρ hs
    have hp' : p ∈ Metric.ball q₀.2 ρ := Metric.ball_subset_ball hrρ hp
    obtain ⟨g, g', hg, h0, h0', h1'⟩ := hEi' s hs' p hp' (Vinf (s, y, p))
      (mem_ball_zero_iff.2 hVρ)
    have hm := hmin5 s (Metric.ball_subset_ball hρ5' hs') p (Metric.ball_subset_ball hρ5' hp')
      (Vinf (s, y, p)) (lt_of_lt_of_le hVρ hρ5') g g' hg h0 h0'
    rw [h1', hVeq] at hm
    exact hm

/-- **`G2NormalCoordStatement` over M1′ and M4**, applied to the symmetrised sequence. -/
theorem g2NormalCoord_of_flow (h1 : G2SeqGeodFlowStatement)
    (h4 : G2SeqGeodesicMinimizingStatement) : G2NormalCoordStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv q₀ hq₀
  have hGs' : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K,
      ContDiffAt ℝ ∞ (fun q => symPart E (G k q)) q := fun K hK hKc =>
    (hGs K hK hKc).mono fun k hk q hq => (symPart E).contDiff.contDiffAt.comp q (hk q hq)
  have hconv' : MapCInfConvergenceOnCompacts Ω (fun k q => symPart E (G k q)) Ginf :=
    (mapCInf_clm_comp_of_eventually hΩ (symPart E) hGs hGinf.1 hconv).congr hΩ
      (fun _ _ _ => rfl) (fun q hq => (symPart_of_symm (hGinf.2.1 q hq)).symm)
  obtain ⟨r, hr, V, Vinf, hV1, hV2, hV3, hV4, hV5⟩ := g2NormalCoord_symm_of_flow h1 h4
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
