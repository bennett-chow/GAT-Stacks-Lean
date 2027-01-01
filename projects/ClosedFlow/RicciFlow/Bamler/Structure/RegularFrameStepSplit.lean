/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularCurveFramedChainSplit
import RicciFlow.Analysis.Calculus.NearIdentityInterpolation

/-! # Box 2.18, (Tu-step): one chart step between regular frames, split over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 (route J457); clause 3
of Definition 2.15 (l.690–700). The target is (Tu-step) `RegularFrameStepStatement`
(`RegularCurveFramedChainSplit.lean`, frozen).

Construction (in the chart `φ` at `p`). For a regular frame `e` at `q` put `ψ = φ ∘ e` and
`A = Dψ(0)` (invertible); the new frame is `e'(v) = φ⁻¹(φ q' + A v)` and the tube is
`σ_v(s) = φ⁻¹((1 - s) ψ(v) + s (φ q' + A v))`: for each `v` an affine chart segment from
`φ(e v)` to `φ(e' v)`. Its chart velocity is `(φ q' - φ q) + (A v - (ψ v - ψ 0))`, so with the
chart comparison (Tu-1/2) its variation is `≤ (1 + δ) d(q, q') + η` for `|v|` small; the tube
bound is the near-identity interpolation (Tu-4) followed by the chart volume comparison (Tu-3).

* (Tu-frame-chart, child) `RegularFrameChartChangeStatement`: regularity of a frame may be read
  in any chart containing its base point.
* (Tu-3, child) `RegularChartVolumeStatement`: `Lebesgue ≤ C · vol_g` near `φ p` in the chart.
* (Tu-1/2, child) `RegularChartComparisonStatement`: a convex chart neighbourhood `W` and a linear
  `T` with `‖T(φ q' - φ q)‖ ≤ d(q, q')` on `U` and `d(φ⁻¹ y, φ⁻¹ z) ≤ (1 + δ) ‖T(y - z)‖` on `W`.
* (Tu-4, PROVED, generic) `RicciFlow.Analysis.nearIdentityInterpolation_volume`
  (`Analysis/Calculus/NearIdentityInterpolation.lean`).
* (Glue, PROVED here) `regularFrameStep_of_children`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric Manifold
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (Tu-frame-chart): regular frames in any chart.** If `e` is continuous at `0` and
`e 0` lies in the source of the chart `φ` at `p`, then `e` is a regular frame iff `v ↦ φ(e v)` is
`C¹` at `0` with invertible derivative there.
*Why true:* near `0`, `φ_{e 0} ∘ e = (φ_{e 0} ∘ φ⁻¹) ∘ (φ ∘ e)` and conversely (`e v` lies in
both chart sources for `v` near `0`, by continuity); the chart transitions are smooth on the open
overlap (`𝓡 n` has no boundary) with mutually inverse derivatives, so the chain rule transfers
`C¹` and invertibility in both directions.
*Size:* 80–120 lines (`contDiffWithinAt_extCoordChange`-type lemmas, `range I = univ`). -/
def RegularFrameChartChangeStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (p : reg.R)
    (e : EuclideanSpace ℝ (Fin n) → reg.R), ContinuousAt e 0 →
    e 0 ∈ (extChartAt (𝓡 n) p).source →
      (RegularFrame reg e ↔ ContDiffAt ℝ 1 (fun v => extChartAt (𝓡 n) p (e v)) 0 ∧
        (fderiv ℝ (fun v => extChartAt (𝓡 n) p (e v)) 0).IsInvertible)

/-- **Child (Tu-3): Lebesgue measure in a chart is bounded by `vol_g`.** For `p ∈ ℛ_X` there are a
neighbourhood `N` of `φ p` (`φ` the chart at `p`) and `C < ∞` with
`|N ∩ φ⁻¹⁻¹(A)| ≤ C vol_g(A)` for every `A ⊆ ℛ_X`.
*Why true:* take `N` a closed chart ball inside the (open) chart target, on which
`√det G ≥ c > 0` (continuity and positivity of `det G` on a compact); for a measurable hull `A'`
of `A` (same `vol_g`), `N ∩ φ⁻¹⁻¹(A) ⊆ φ(A' ∩ φ⁻¹(N))` and, by J515's `chartVolumeImage`
(`RiemannianVolumeConformalImageLocalSplit.lean`), `vol_g(A' ∩ φ⁻¹(N)) = ∫_{φ(A' ∩ φ⁻¹ N)} √det G
≥ c |φ(A' ∩ φ⁻¹ N)|`; `C = 1 / c`. For `n = 0` both sides are point masses.
*Size:* 60–100 lines. -/
def RegularChartVolumeStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (p : reg.R),
    ∃ N ∈ 𝓝 (extChartAt (𝓡 n) p p), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Set reg.R,
      volume (N ∩ (extChartAt (𝓡 n) p).symm ⁻¹' A) ≤
        C * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A

/-- **Child (Tu-1/2): chart comparison.** For `p ∈ ℛ_X`, `δ > 0` and a neighbourhood `N` of `φ p`
(`φ` the chart at `p`) there are a neighbourhood `U` of `p`, an open convex `W ⊆ N ∩ φ(target)`
and a linear `T` with `φ(U) ⊆ W`, `‖T(φ q' - φ q)‖ ≤ d(q, q')` for `q, q' ∈ U`, and
`d(φ⁻¹ y, φ⁻¹ z) ≤ (1 + δ) ‖T(y - z)‖` for `y, z ∈ W`.
*Source:* clause 3 of Definition 2.15 (`d = d_g` on `ℛ_X`).
*Why true:* let `N₀(ξ) = |ξ|_{g(p)}` and take a chart ball `W₀ ⊆ N` (in `N₀`, radius `ρ`) on
which `(1 + δ)^{-1/2} N₀ ≤ |·|_g ≤ (1 + δ)^{1/2} N₀`; `T = (1 + δ)^{-1/2} G(p)^{1/2}`, so
`‖T ξ‖ ≤ |ξ|_g ≤ (1 + δ) ‖T ξ‖` on `W₀`. Upper bound: `d = d_g ≤` the `g`-length of the chart
segment, inside the convex `W = W₀`. Lower bound: with `U = φ⁻¹(N₀-ball of radius ρ / 4)`, a
curve from `q` to `q'` either stays in `φ⁻¹(W₀)` (length `≥ ‖T(φ q' - φ q)‖`) or leaves it
(length `≥ (1 + δ)^{-1/2} 3ρ / 4 ≥ ‖T(φ q' - φ q)‖`).
*Size:* 150–250 lines; split next into the upper bound (segment length) and the lower bound (exit
argument). -/
def RegularChartComparisonStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (p : reg.R) (δ : ℝ),
    0 < δ → ∀ N ∈ 𝓝 (extChartAt (𝓡 n) p p),
      ∃ U ∈ 𝓝 p, ∃ (W : Set (EuclideanSpace ℝ (Fin n)))
        (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        IsOpen W ∧ Convex ℝ W ∧ W ⊆ N ∧ W ⊆ (extChartAt (𝓡 n) p).target ∧
        (∀ q ∈ U, q ∈ (extChartAt (𝓡 n) p).source ∧ extChartAt (𝓡 n) p q ∈ W) ∧
        (∀ q ∈ U, ∀ q' ∈ U,
          ‖T (extChartAt (𝓡 n) p q' - extChartAt (𝓡 n) p q)‖ ≤ dist (reg.ι q) (reg.ι q')) ∧
        ∀ y ∈ W, ∀ z ∈ W,
          dist (reg.ι ((extChartAt (𝓡 n) p).symm y)) (reg.ι ((extChartAt (𝓡 n) p).symm z)) ≤
            (1 + δ) * ‖T (y - z)‖

/-! ## Glue -/

/-- **(Tu-step) over (Tu-frame-chart), (Tu-3), (Tu-1/2), with (Tu-4) proved.** In the chart `φ`
at `p`: `ψ = φ ∘ e`, `A = Dψ(0)`, `e' v = φ⁻¹(φ q' + A v)`,
`σ_v(s) = φ⁻¹((1 - s) ψ v + s (φ q' + A v))` on `B(0, r)`, `r` so small that `e v` is in the chart,
`ψ v`, `φ q' + A v` lie in `ρ`-balls inside `W` and `(1 + δ) ‖T‖ ‖A v - (ψ v - ψ 0)‖ < η`;
`Q = φ⁻¹(K)` for the compact `K` of convex combinations of the two balls, `L = (1 + δ) d + η`,
`C = C₄ C₃`. -/
theorem regularFrameStep_of_children (hchart : RegularFrameChartChangeStatement)
    (hvol : RegularChartVolumeStatement) (hcmp : RegularChartComparisonStatement) :
    RegularFrameStepStatement := by
  intro n X _ reg p δ hδ
  obtain ⟨N, hN, C₃, hC₃, hvolN⟩ := hvol reg p
  obtain ⟨U, hU, W, T, hWo, hWc, hWN, hWt, hUW, hlow, hup⟩ := hcmp reg p δ hδ N hN
  refine ⟨U, hU, fun q hq q' hq' e he he0 η hη => ?_⟩
  set φ := extChartAt (𝓡 n) p with hφ
  obtain ⟨hqs, hqW⟩ := hUW q hq
  obtain ⟨hq's, hq'W⟩ := hUW q' hq'
  have he0s : e 0 ∈ φ.source := by rw [he0]; exact hqs
  obtain ⟨hψC, hψA⟩ := (hchart reg p e he.1 he0s).1 he
  set ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => φ (e v) with hψ
  set A := fderiv ℝ ψ 0 with hA
  have hψ0 : ψ 0 = φ q := by simp only [ψ, he0]
  -- The new frame.
  let e' : EuclideanSpace ℝ (Fin n) → reg.R := fun v => φ.symm (φ q' + A v)
  have he'0 : e' 0 = q' := by
    simp only [e', map_zero, add_zero]; exact φ.left_inv hq's
  have he' : RegularFrame reg e' := by
    have hts : φ q' ∈ φ.target := φ.map_source hq's
    have hc : ContinuousAt e' 0 := by
      have hs : ContinuousAt φ.symm (φ q' + A 0) := by
        rw [map_zero, add_zero]; exact continuousAt_extChartAt_symm'' hts
      exact hs.comp (f := fun v => φ q' + A v) (by fun_prop)
    have hev : (fun v => φ (e' v)) =ᶠ[𝓝 0] fun v => φ q' + A v := by
      have ht : φ.target ∈ 𝓝 (φ q' + A 0) := by
        rw [map_zero, add_zero]; exact (isOpen_extChartAt_target p).mem_nhds hts
      have hc' : ContinuousAt (fun v => φ q' + A v) 0 := by fun_prop
      filter_upwards [hc'.preimage_mem_nhds ht] with v hv
      exact φ.right_inv hv
    refine (hchart reg p e' hc (by rw [he'0]; exact hq's)).2 ⟨?_, ?_⟩
    · exact (contDiffAt_const.add A.contDiff.contDiffAt).congr_of_eventuallyEq hev
    · rw [hev.fderiv_eq, fderiv_const_add, A.fderiv]; exact hψA
  -- (Tu-4).
  obtain ⟨r₄, hr₄, C₄, hC₄, htu4⟩ := RicciFlow.Analysis.nearIdentityInterpolation_volume
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (hψC.hasStrictFDerivAt one_ne_zero) hψA
  -- Balls in `W` around `φ q` and `φ q'`.
  obtain ⟨ρ₁, hρ₁, hρ₁W⟩ := Metric.isOpen_iff.1 hWo _ hqW
  obtain ⟨ρ₂, hρ₂, hρ₂W⟩ := Metric.isOpen_iff.1 hWo _ hq'W
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρ₁ ρ₂ / 2 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; exact half_pos (lt_min hρ₁ hρ₂)
  have hBq : closedBall (φ q) ρ ⊆ W :=
    (closedBall_subset_ball (by rw [hρ]; linarith [min_le_left ρ₁ ρ₂])).trans hρ₁W
  have hBq' : closedBall (φ q') ρ ⊆ W :=
    (closedBall_subset_ball (by rw [hρ]; linarith [min_le_right ρ₁ ρ₂])).trans hρ₂W
  -- The radius.
  have hψc : ContinuousAt ψ 0 := hψC.continuousAt
  have hev1 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), e v ∈ φ.source :=
    he.1.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds he0s)
  have hev2 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ψ v ∈ closedBall (φ q) ρ := by
    rw [← hψ0]; exact hψc.eventually_mem (closedBall_mem_nhds _ hρpos)
  have hev3 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), A v ∈ closedBall 0 ρ :=
    A.continuous.continuousAt.eventually_mem (by rw [map_zero]; exact closedBall_mem_nhds _ hρpos)
  have hev4 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      (1 + δ) * (‖T‖ * ‖A v - (ψ v - ψ 0)‖) < η := by
    have hc : ContinuousAt (fun v => (1 + δ) * (‖T‖ * ‖A v - (ψ v - ψ 0)‖)) 0 := by fun_prop
    refine hc.eventually_lt continuousAt_const ?_
    simp [hη]
  obtain ⟨r₀, hr₀, hr₀'⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hev1.and (hev2.and (hev3.and hev4)))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min r₀ r₄ := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; exact lt_min hr₀ hr₄
  have hv' : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, e v ∈ φ.source ∧
      ψ v ∈ closedBall (φ q) ρ ∧ A v ∈ closedBall 0 ρ ∧
      (1 + δ) * (‖T‖ * ‖A v - (ψ v - ψ 0)‖) < η :=
    fun v hv => hr₀' v (ball_subset_ball (by rw [hr]; exact min_le_left _ _) hv)
  -- The curves.
  let y : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun v s => (1 - s) • ψ v + s • (φ q' + A v)
  let σ : EuclideanSpace ℝ (Fin n) → ℝ → reg.R := fun v s => φ.symm (y v s)
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (1 - z.1) • z.2.1 + z.1 • z.2.2) '' (Icc 0 1 ×ˢ (closedBall (φ q) ρ ×ˢ closedBall (φ q') ρ))
  have hKc : IsCompact K :=
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  have hKW : K ⊆ W := by
    rintro _ ⟨⟨s, a, b⟩, ⟨hs, ha, hb⟩, rfl⟩
    exact hWc (hBq ha) (hBq' hb) (sub_nonneg.2 hs.2) hs.1 (by ring)
  have hyK : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ s ∈ Icc (0 : ℝ) 1, y v s ∈ K := by
    intro v hv s hs
    obtain ⟨-, h2, h3, -⟩ := hv' v hv
    refine ⟨(s, ψ v, φ q' + A v), ⟨hs, h2, ?_⟩, rfl⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    rwa [mem_closedBall, dist_zero_right] at h3
  -- Lipschitz bound.
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (1 + δ) * dist (reg.ι q) (reg.ι q') + η := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]; exact add_nonneg (mul_nonneg (by linarith) dist_nonneg) hη.le
  have hlipσ : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ s₁ ∈ Icc (0 : ℝ) 1,
      ∀ s₂ ∈ Icc (0 : ℝ) 1, dist (reg.ι (σ v s₁)) (reg.ι (σ v s₂)) ≤ L * |s₁ - s₂| := by
    intro v hv s₁ hs₁ s₂ hs₂
    obtain ⟨-, -, -, h4⟩ := hv' v hv
    have hdiff : y v s₁ - y v s₂ = (s₁ - s₂) • ((φ q' - φ q) + (A v - (ψ v - ψ 0))) := by
      simp only [y]; rw [hψ0]; module
    have hT : ‖T ((φ q' - φ q) + (A v - (ψ v - ψ 0)))‖ ≤
        dist (reg.ι q) (reg.ι q') + ‖T‖ * ‖A v - (ψ v - ψ 0)‖ := by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hlow q hq q' hq') (T.le_opNorm _))
    have h1δ : 0 ≤ 1 + δ := by linarith
    calc dist (reg.ι (σ v s₁)) (reg.ι (σ v s₂)) ≤ (1 + δ) * ‖T (y v s₁ - y v s₂)‖ :=
          hup _ (hKW (hyK v hv s₁ hs₁)) _ (hKW (hyK v hv s₂ hs₂))
      _ = (1 + δ) * ‖T ((φ q' - φ q) + (A v - (ψ v - ψ 0)))‖ * |s₁ - s₂| := by
          rw [hdiff, map_smul, norm_smul, Real.norm_eq_abs]; ring
      _ ≤ L * |s₁ - s₂| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc (1 + δ) * ‖T ((φ q' - φ q) + (A v - (ψ v - ψ 0)))‖
              ≤ (1 + δ) * (dist (reg.ι q) (reg.ι q') + ‖T‖ * ‖A v - (ψ v - ψ 0)‖) :=
                mul_le_mul_of_nonneg_left hT h1δ
            _ ≤ L := by rw [hL, mul_add]; linarith
  -- Tube bound.
  have hvolσ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ B : Set reg.R,
      volume {v | v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r ∧ σ v s ∈ B} ≤
        (C₄ * C₃) * riemannianVolumeMeasure (𝓡 n) reg.R reg.g B := by
    intro s hs B
    have hsub : {v | v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r ∧ σ v s ∈ B} ⊆
        {v | v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₄ ∧
          (1 - s) • ψ v + s • (φ q' + A v) ∈ N ∩ φ.symm ⁻¹' B} := by
      rintro v ⟨hv, hvB⟩
      exact ⟨ball_subset_ball (by rw [hr]; exact min_le_right _ _) hv,
        hWN (hKW (hyK v hv s hs)), hvB⟩
    calc volume {v | v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r ∧ σ v s ∈ B}
        ≤ C₄ * volume (N ∩ φ.symm ⁻¹' B) := (measure_mono hsub).trans (htu4 (φ q') s hs _)
      _ ≤ C₄ * (C₃ * riemannianVolumeMeasure (𝓡 n) reg.R reg.g B) := by
          gcongr; exact hvolN B
      _ = (C₄ * C₃) * riemannianVolumeMeasure (𝓡 n) reg.R reg.g B := (mul_assoc _ _ _).symm
  refine ⟨e', he', he'0, r, σ, φ.symm '' K, L, C₄ * C₃, hrpos,
    hKc.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono (hKW.trans hWt)), hL0,
    ENNReal.mul_ne_top hC₄ hC₃, fun v hv => ⟨?_, ?_, ?_, ?_⟩,
    fun v hv s hs => ⟨y v s, hyK v hv s hs, rfl⟩, hlipσ, hvolσ⟩
  · obtain ⟨h1, -⟩ := hv' v hv
    simp only [σ, y, sub_zero, one_smul, zero_smul, add_zero]
    exact φ.left_inv h1
  · simp only [σ, y, e', sub_self, zero_smul, one_smul, zero_add]
  · have hyc : Continuous (y v) := by
      change Continuous fun s : ℝ => (1 - s) • ψ v + s • (φ q' + A v)
      fun_prop
    exact (continuousOn_extChartAt_symm p).comp hyc.continuousOn
      fun s hs => hWt (hKW (hyK v hv s hs))
  · rw [← hL]
    exact RicciFlow.Analysis.eVariationOn_Icc_le_of_dist_le_mul hL0 (hlipσ v hv)

end RicciFlow.Bamler.Structure
