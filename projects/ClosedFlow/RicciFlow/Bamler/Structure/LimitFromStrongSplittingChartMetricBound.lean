/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Geometry.Flow.RicciFlow.Estimates.TerminalShi
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm

/-! # The Shi-type chart metric child of `Thm_limit_from_strong_splitting`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem
`Thm_limit_from_strong_splitting` (line 5331), "by standard local derivative estimates".
We close `RicciFlowChartMetricFamilyBoundStatement E` (in
`LimitFromStrongSplittingCoordinateBound.lean`) over two named children and one proved
theorem of the pinned foundation:

* (i) **Shi's local derivative estimates** (proved, not a child):
  `RicciFlow.Geometry.Flow.IsRicciFlowOn.curvature_derivatives_on_terminal_ball`, the
  pinned terminal-ball Shi estimate: `|Rm| ≤ K` on a compact `g(b)`-ball of radius `R` over
  `[a, b]` bounds every `|∇^m Rm|` at the centre at time `b`, by a constant depending only
  on `n, m, K, R, b - a`.
* (ii) `ChartMetricUniformBallStatement E`: the eventual-diffeomorphism and uniform-ball
  step for `Φᵢ`.
* (iii) `HamiltonChartMetricDerivativeStatement E`: integration of
  `∂_σ ∂^α g = -2 ∂^α Ric` in the coordinates `Φᵢ` from `σ = 0` (Hamilton, A compactness
  property for solutions of the Ricci flow, Amer. J. Math. 117 (1995), Lemma 2.4).

Proved here, without children:

* the eventual smoothness of the chart metric family on `(-ρ², ρ²) × U × ℝ^d × ℝ^d`
  (`chartMetricFamily_contDiffAt`), from the joint smoothness of the Ricci flow on the
  window (`IsRicciFlowOn.metric_local_extension`) and the smoothness of `Φᵢ`;
* the uniform ellipticity on compacta of `(-ρ², ρ²) × U`: the `C⁰` convergence at `σ = 0`
  to the positive definite `G∞` gives `gᵢ(sᵢ)(dΦᵢ v, dΦᵢ v) ≥ (m/2)‖v‖²`; along the flow
  `|∂_σ g(u, u)| = 2|Ric(u, u)| ≤ 2|n - 1| A g(u, u)`
  (`abs_ricciTensor_le_pred_mul_rmNorm`), so `g(sᵢ + σ) ≥ e^{-2|n-1|Aρ²} g(sᵢ)` on the
  whole window (`exp_mul_le_of_abs_deriv_le`). The window `(-ρ², ρ²)` is thus uniform;
* the Shi glue: on a compact `K ⊆ U` and a window `[-ρ² + δ, ρ²]`, the uniform ball of (ii)
  and the curvature bound feed (i) on `[sᵢ + σ - δ, sᵢ + σ]`, giving the curvature
  derivative bounds that (iii) consumes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic estimates -/

/-- **Exponential two-sided comparison.** If `|f'| ≤ c f` on an open interval, then
`f t ≥ e^{-c |t - t₀|} f t₀` for any two of its points. -/
theorem exp_mul_le_of_abs_deriv_le {f f' : ℝ → ℝ} {a b c t₀ t : ℝ}
    (hf : ∀ τ ∈ Ioo a b, HasDerivAt f (f' τ) τ) (hb : ∀ τ ∈ Ioo a b, |f' τ| ≤ c * f τ)
    (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    Real.exp (-(c * |t - t₀|)) * f t₀ ≤ f t := by
  rcases le_total t₀ t with h | h
  · have hsub : Icc t₀ t ⊆ Ioo a b := Icc_subset_Ioo ht₀.1 ht.2
    have hmono : MonotoneOn (fun τ => Real.exp (c * τ) * f τ) (Icc t₀ t) := by
      have hd : ∀ τ ∈ Icc t₀ t, HasDerivAt (fun τ => Real.exp (c * τ) * f τ)
          (Real.exp (c * τ) * c * f τ + Real.exp (c * τ) * f' τ) τ := by
        intro τ hτ
        have h1 := ((hasDerivAt_id τ).const_mul c).exp
        simp only [id, mul_one] at h1
        exact h1.mul (hf τ (hsub hτ))
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ => ?_)
      rw [(hd τ (interior_subset hτ)).deriv]
      have h2 := hb τ (hsub (interior_subset hτ))
      have h3 : -(c * f τ) ≤ f' τ := (neg_le_neg h2).trans (neg_abs_le _)
      have h4 := Real.exp_pos (c * τ)
      nlinarith
    have hm := hmono ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only at hm
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc Real.exp (-(c * (t - t₀))) * f t₀
        = Real.exp (-(c * t)) * (Real.exp (c * t₀) * f t₀) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(c * t)) * (Real.exp (c * t) * f t) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
      _ = f t := by rw [← mul_assoc, ← Real.exp_add]; simp
  · have hsub : Icc t t₀ ⊆ Ioo a b := Icc_subset_Ioo ht.1 ht₀.2
    have hanti : AntitoneOn (fun τ => Real.exp (-(c * τ)) * f τ) (Icc t t₀) := by
      have hd : ∀ τ ∈ Icc t t₀, HasDerivAt (fun τ => Real.exp (-(c * τ)) * f τ)
          (Real.exp (-(c * τ)) * (-c) * f τ + Real.exp (-(c * τ)) * f' τ) τ := by
        intro τ hτ
        have h1 := (((hasDerivAt_id τ).const_mul c).neg).exp
        simp only [id, mul_one] at h1
        exact h1.mul (hf τ (hsub hτ))
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ => ?_)
      rw [(hd τ (interior_subset hτ)).deriv]
      have h2 := hb τ (hsub (interior_subset hτ))
      have h3 : f' τ ≤ c * f τ := (le_abs_self _).trans h2
      have h4 := Real.exp_pos (-(c * τ))
      nlinarith
    have hm := hanti ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only at hm
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    calc Real.exp (-(c * -(t - t₀))) * f t₀
        = Real.exp (c * t) * (Real.exp (-(c * t₀)) * f t₀) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (c * t) * (Real.exp (-(c * t)) * f t) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
      _ = f t := by rw [← mul_assoc, ← Real.exp_add]; simp

section ChartFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Smoothness of the chart metric family** at a point where the metric family is
jointly smooth and `Φ` is smooth. -/
theorem chartMetricFamily_contDiffAt (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → M)
    (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (s + q.1, Φ q.2.1))
    (hΦ : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Φ q.2.1) :
    ContDiffAt ℝ ∞ (chartMetricFamily g s Φ) q := by
  have hD : ContMDiffAt (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] E)) ∞
      (fun y => (⟨Φ y, mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin d) →L[ℝ] E)
          (fun m => Bundle.Trivial M (EuclideanSpace ℝ (Fin d)) m →L[ℝ]
            TangentSpace 𝓘(ℝ, E) m))) q.2.1 := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨hΦ, ?_⟩
    have hd := hΦ.mfderiv_const (m := ∞) (by simp)
    apply hd.congr_of_eventuallyEq
    filter_upwards [] with y
    ext v
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def]
    rfl
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.2) (q.1, q.2.1) :=
    (contDiff_snd.contMDiff (n := ∞)).contMDiffAt
  have hDp := ContMDiffAt.comp (x := (q.1, q.2.1)) hD hsnd
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (s + p.1, Φ p.2)) (q.1, q.2.1) :=
    ContMDiffAt.prodMk ((contDiff_const.add contDiff_fst).contMDiff.contMDiffAt)
      (ContMDiffAt.comp (x := (q.1, q.2.1)) hΦ hsnd)
  have hG := ContMDiffAt.comp (x := (q.1, q.2.1)) hg hmap
  have hB := hG.clm_bundle_bilinearComp
    (U₁ := TangentSpace 𝓘(ℝ, E)) (U₂ := TangentSpace 𝓘(ℝ, E)) (U₃ := Bundle.Trivial M ℝ)
    (U₄ := Bundle.Trivial M (EuclideanSpace ℝ (Fin d)))
    (U₅ := Bundle.Trivial M (EuclideanSpace ℝ (Fin d))) hDp hDp
  have h := (contMDiffAt_totalSpace.mp hB).2.contDiffAt
  have hB2 : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ((g (s + p.1)).inner (Φ p.2) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
        (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] E)) (q.1, q.2.1) := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [] with y
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
  have hpr : ContDiffAt ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) => (x.1, x.2.1)) q :=
    contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)
  have h3 := ((hB2.comp q hpr).clm_apply
    (contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd))).clm_apply
    (contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_snd))
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [] with x
  rfl

/-- The chart metric family is bilinear in the two vector slots. -/
theorem chartMetricFamily_smul_smul (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → M) (σ : ℝ) (z v w : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    chartMetricFamily g s Φ (σ, z, a • v, b • w) =
      a * b * chartMetricFamily g s Φ (σ, z, v, w) := by
  have hD (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z (r • x) = r • mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z x :=
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z).map_smul r x
  simp only [chartMetricFamily]
  rw [hD, hD]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

end ChartFamily

/-! ## The children -/

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (ii): eventual diffeomorphism and uniform balls.** Same setting as
`RicciFlowChartMetricFamilyBoundStatement`, for Ricci flows `gᵢ` on closed manifolds `Mᵢ`
on the window `[sᵢ - ρ², sᵢ + ρ²]`, with `|Rm| ≤ A` on `Φᵢ(closure U)` over the window.
Conclusion: for every compact `K ⊆ U` there is `R > 0` such that eventually, for every
`z ∈ K` and every time `b` of the window, the closed `gᵢ(b)`-ball of radius `R` about
`Φᵢ z` is compact and lies in `Φᵢ(closure U)`.

True: compactness holds since `Mᵢ` is compact and the Riemannian distance is continuous.
By the `C⁰` convergence of the coordinate metrics at `sᵢ` to the positive definite `G∞`,
eventually `dΦᵢ` is injective on `closure U`, so (with `d = dim Mᵢ`, inverse function
theorem and injectivity on the compact `closure U`) `Φᵢ` is a diffeomorphism of `U` onto
an open set, with `∂Φᵢ(U) ⊆ Φᵢ(∂U)`. A `gᵢ(sᵢ)`-curve from `Φᵢ(K)` leaving `Φᵢ(U)` has
length at least `(1/2)·dist_{G∞}(K, ∂U) > 0`. Along the flow
`|∂_t g| ≤ 2|Ric| ≤ 2(n - 1) A g` on `Φᵢ(closure U)`, so the metrics at times of the
window are `e^{2(n-1)Aρ²}`-equivalent there, and the first exit portion of any curve
compares; this gives a uniform `R`. Source: the standard step of Hamilton, Compactness
(1995), §2, and of Bamler III, proof of `Thm_limit_from_strong_splitting`. -/
def ChartMetricUniformBallStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ),
    d = Module.finrank ℝ E → 0 < ρ → IsOpen U → IsCompact (closure U) → IsOpen V →
    closure U ⊆ V →
    (∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2))) →
    (∀ᶠ i in atTop, ∀ z ∈ closure U, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z) →
    (∀ᶠ i in atTop, InjOn (Φ i) (closure U)) →
    ContDiffOn ℝ ∞ Ginf (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i q => (g i (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf) →
    (∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (normSq0S (g i σ) (Φ i z) 4 (metricRm04At (g i σ) (Φ i z))) ≤ A) →
    ∀ K ⊆ U, IsCompact K → ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop, ∀ z ∈ K,
      ∀ b ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
        IsCompact (riemannianClosedBallOf (g i b) (Φ i z) R) ∧
          riemannianClosedBallOf (g i b) (Φ i z) R ⊆ Φ i '' closure U

/-- **Child (iii): Hamilton's coordinate lemma (integration of `∂_σ ∂^α g = -2 ∂^α Ric`).**
Same setting as `ChartMetricUniformBallStatement`, and in addition: on every compact
`K ⊆ U` and every window `[-ρ² + δ, ρ²]` (`δ > 0`), every covariant derivative of the
curvature `|∇^m Rm|(gᵢ(sᵢ + σ))` is eventually bounded at the points `Φᵢ z`, `z ∈ K`.
Conclusion: every derivative of the chart metric family is eventually bounded on every
compact subset of `(-ρ², ρ²) × U × ℝ^d × ℝ^d`.

True: Hamilton, A compactness property for solutions of the Ricci flow, Amer. J. Math.
117 (1995), Lemma 2.4 (see also Chow–Knopf, The Ricci flow: an introduction, Ch. 3, §6,
and Chow et al., The Ricci flow: techniques and applications I, Ch. 3, Lemma 3.11). On a
compact `Q`, all its times lie in some `[-ρ² + δ, ρ² - δ]`. The coordinate derivatives of
`gᵢ(sᵢ)` are bounded by the `C^∞` convergence; the metrics are uniformly equivalent on the
window (from the `m = 0` bound); `∂_σ g = -2 Ric`, and `∂^α Ric` in coordinates is a
polynomial in `∇^j Rm`, `g^{-1}` and `∂^β g` with `|β| ≤ |α|`, linear in the top order, so
integrating from `σ = 0` with Grönwall bounds every `∂^α g` inductively; time derivatives
reduce to spatial ones by the flow equation, and the dependence on the vector slots is
bilinear. -/
def HamiltonChartMetricDerivativeStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ),
    d = Module.finrank ℝ E → 0 < ρ → IsOpen U → IsCompact (closure U) → IsOpen V →
    closure U ⊆ V →
    (∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2))) →
    (∀ᶠ i in atTop, ∀ z ∈ closure U, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z) →
    (∀ᶠ i in atTop, InjOn (Φ i) (closure U)) →
    ContDiffOn ℝ ∞ Ginf (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i q => (g i (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf) →
    (∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (normSq0S (g i σ) (Φ i z) 4 (metricRm04At (g i σ) (Φ i z))) ≤ A) →
    (∀ K ⊆ U, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ∀ σ ∈ Icc (-ρ ^ 2 + δ) (ρ ^ 2), curvDerivNorm m (g i (s i + σ)) (Φ i z) ≤ C) →
    ∀ Q, IsCompact Q → Q ⊆ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ (U ×ˢ univ) → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ x ∈ Q,
        ‖iteratedFDeriv ℝ m (chartMetricFamily (g i) (s i) (Φ i)) x‖ ≤ C

/-! ## The general theorem -/

/-- **The chart metric family bound for Ricci flows**, over children (ii) and (iii) and
the pinned Shi estimate (i). -/
theorem chartMetricFamilyBound_of_children
    (hball : ChartMetricUniformBallStatement.{u} E)
    (hham : HamiltonChartMetricDerivativeStatement.{u} E)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ)
    (hd : d = Module.finrank ℝ E) (hρ : 0 < ρ) (hUo : IsOpen U) (hUc : IsCompact (closure U))
    (hVo : IsOpen V) (hUV : closure U ⊆ V)
    (hflow : ∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2)))
    (hsm : ∀ᶠ i in atTop, ∀ z ∈ closure U, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z)
    (hinj : ∀ᶠ i in atTop, InjOn (Φ i) (closure U))
    (hG : ContDiffOn ℝ ∞ Ginf (V ×ˢ univ))
    (hGpos : ∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v))
    (hconv : ∀ p : ℕ, MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i q => (g i (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf)
    (hcurv : ∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (normSq0S (g i σ) (Φ i z) 4 (metricRm04At (g i σ) (Φ i z))) ≤ A) :
    EventuallyUniformlySmoothOn (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ (U ×ˢ univ))
        (fun i => chartMetricFamily (g i) (s i) (Φ i)) ∧
      ∀ Q, IsCompact Q → Q ⊆ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U → ∃ lam : ℝ, 0 < lam ∧
        ∀ᶠ i in atTop, ∀ p ∈ Q, ∀ v,
          lam * ‖v‖ ^ 2 ≤ chartMetricFamily (g i) (s i) (Φ i) (p.1, p.2, v, v) := by
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- smoothness
    filter_upwards [hflow, hsm] with i hfi hsi
    intro q hq
    have hJ : Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ×ˢ (univ : Set (M i)) ∈
        𝓝 (s i + q.1, Φ i q.2.1) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith [hq.1.1]) (by linarith [hq.1.2])) univ_mem
    exact (chartMetricFamily_contDiffAt (g i) (s i) (Φ i) q
      (hfi.metric_local_extension.contMDiffOn.contMDiffAt hJ)
      (hsi _ (subset_closure hq.2.1))).contDiffWithinAt
  · -- derivative bounds: Shi glue and Hamilton's lemma
    obtain ⟨A, hA⟩ := hcurv
    refine hham M g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hinj hG hGpos hconv
      ⟨A, hA⟩ ?_
    intro K hKU hK δ hδ m
    obtain ⟨R, hR, hRb⟩ := hball M g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hinj hG
      hGpos hconv ⟨A, hA⟩ K hKU hK
    refine ⟨RicciFlow.Geometry.Flow.terminalBallShiBound (Module.finrank ℝ E) m (max A 1) R δ,
      ?_⟩
    filter_upwards [hRb, hA, hflow] with i hRi hAi hfi z hz σ hσ
    have hsub : Icc (s i + σ - δ) (s i + σ) ⊆ Icc (s i - ρ ^ 2) (s i + ρ ^ 2) :=
      Icc_subset_Icc (by linarith [hσ.1]) (by linarith [hσ.2])
    have hb : s i + σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    obtain ⟨hcpt, hin⟩ := hRi z hz (s i + σ) hb
    have h := (hfi.mono hsub).curvature_derivatives_on_terminal_ball
      (by linarith : s i + σ - δ < s i + σ) (lt_of_lt_of_le one_pos (le_max_right A 1)) hR
      (Φ i z) hcpt
      (fun t ht y hy => by
        obtain ⟨w, hw, rfl⟩ := hin hy
        exact (hAi w hw t (hsub ht)).trans (le_max_left _ _))
      m (s i + σ) ⟨by linarith, le_rfl⟩ (Φ i z)
      ((le_of_eq (riemannianEDistOf_self _ _)).trans (zero_le))
    rwa [sub_sub_cancel] at h
  · -- ellipticity
    intro Q _ hQsub
    obtain ⟨A, hA⟩ := hcurv
    set c : ℝ := 2 * (|(Module.finrank ℝ E : ℝ) - 1| * max A 0) with hc
    have hc0 : 0 ≤ c := by positivity
    have hcont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => Ginf (p.1, p.2, p.2))
        (closure U ×ˢ Metric.sphere 0 1) :=
      hG.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        (fun p hp => ⟨hUV hp.1, mem_univ _⟩)
    obtain ⟨m, hm0, hm⟩ := (hUc.prod (isCompact_sphere 0 1)).exists_forall_le' hcont
      (a := 0) (fun p hp => hGpos p.1 (hUV hp.1) p.2 (by
        intro h0
        have h1 := hp.2
        simp [h0] at h1))
    obtain ⟨k0, hk0⟩ := hconv 0 (m / 2) (half_pos hm0)
    refine ⟨Real.exp (-(c * ρ ^ 2)) * (m / 2), by positivity, ?_⟩
    filter_upwards [hflow, hA, eventually_ge_atTop k0] with i hfi hAi hik p hp v
    obtain ⟨hσ, hz⟩ := hQsub hp
    set u := mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) p.2 v with hu
    set f : ℝ → ℝ := fun τ => (g i τ).inner (Φ i p.2) u u with hf
    have hnn : ∀ τ, 0 ≤ f τ := fun τ => by
      rcases eq_or_ne u 0 with h0 | h0
      · simp [hf, h0]
      · exact ((g i τ).pos _ u h0).le
    have hderiv : ∀ τ ∈ Ioo (s i - ρ ^ 2) (s i + ρ ^ 2),
        HasDerivAt f (-2 * ricciTensor (g i τ) (Φ i p.2) u u) τ :=
      fun τ hτ => (hfi.equation τ (Ioo_subset_Icc_self hτ) (Φ i p.2) u u).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)
    have hbd : ∀ τ ∈ Ioo (s i - ρ ^ 2) (s i + ρ ^ 2),
        |-2 * ricciTensor (g i τ) (Φ i p.2) u u| ≤ c * f τ := by
      intro τ hτ
      have hR := RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm
        (g i τ) (Φ i p.2) u
      have hS := (hAi p.2 (subset_closure hz) τ (Ioo_subset_Icc_self hτ)).trans
        (le_max_left A 0)
      have h1 := hR.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_abs_self _) hS (Real.sqrt_nonneg _) (abs_nonneg _)) (hnn τ))
      calc |-2 * ricciTensor (g i τ) (Φ i p.2) u u|
          = 2 * |ricciTensor (g i τ) (Φ i p.2) u u| := by rw [abs_mul]; norm_num
        _ ≤ 2 * (|(Module.finrank ℝ E : ℝ) - 1| * max A 0 * f τ) := by gcongr
        _ = c * f τ := by rw [hc]; ring
    have hσ' : s i + p.1 ∈ Ioo (s i - ρ ^ 2) (s i + ρ ^ 2) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hs' : s i ∈ Ioo (s i - ρ ^ 2) (s i + ρ ^ 2) := ⟨by linarith, by linarith⟩
    have hcmp := exp_mul_le_of_abs_deriv_le hderiv hbd hs' hσ'
    have habs : |s i + p.1 - s i| ≤ ρ ^ 2 := by
      rw [add_sub_cancel_left, abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    have hexp : Real.exp (-(c * ρ ^ 2)) ≤ Real.exp (-(c * |s i + p.1 - s i|)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left habs hc0))
    have h0 : m / 2 * ‖v‖ ^ 2 ≤ f (s i) := by
      rcases eq_or_ne v 0 with h0 | hv
      · simp only [h0, norm_zero]
        simpa using hnn (s i)
      · set w := ‖v‖⁻¹ • v with hwdef
        have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
        have hvw : v = ‖v‖ • w := by
          rw [hwdef, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
        have hkey := hk0 i hik 0 le_rfl (p.2, w, w)
          ⟨subset_closure hz, by simp [hw], by simp [hw]⟩
        simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hkey
        have hmw := hm (p.2, w) ⟨subset_closure hz, by simpa using hw⟩
        have hfs : f (s i) = ‖v‖ * ‖v‖ * chartMetricFamily (g i) (s i) (Φ i) (0, p.2, w, w) := by
          rw [← chartMetricFamily_smul_smul, ← hvw]
          simp [hf, hu, chartMetricFamily]
        have hF : m / 2 ≤ chartMetricFamily (g i) (s i) (Φ i) (0, p.2, w, w) := by
          have h2 := (abs_le.mp hkey).1
          simp only [chartMetricFamily, add_zero]
          simp only at hmw
          linarith
        rw [hfs]
        nlinarith [norm_nonneg v]
    calc Real.exp (-(c * ρ ^ 2)) * (m / 2) * ‖v‖ ^ 2
        = Real.exp (-(c * ρ ^ 2)) * (m / 2 * ‖v‖ ^ 2) := by ring
      _ ≤ Real.exp (-(c * |s i + p.1 - s i|)) * f (s i) :=
          mul_le_mul hexp h0 (by positivity) (Real.exp_pos _).le
      _ ≤ f (s i + p.1) := hcmp

/-! ## The row statement -/

/-- **`RicciFlowChartMetricFamilyBoundStatement`, over the uniform-ball child (ii) and
Hamilton's coordinate lemma (iii)**, with Shi's estimate (i) from the pinned foundation. -/
theorem ricciFlowChartMetricFamilyBound_of_children
    (hball : ChartMetricUniformBallStatement.{u} E)
    (hham : HamiltonChartMetricDerivativeStatement.{u} E) :
    RicciFlowChartMetricFamilyBoundStatement.{u} E := by
  intro Y X s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hD hsm hinj hG hGpos hconv hcurv
  refine chartMetricFamilyBound_of_children E hball hham (fun i => (X i).M)
    (fun i => (X i).S.base.metric) s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV
    (hD.mono fun i hi => (X i).flow.mono hi) hsm hinj hG hGpos hconv ?_
  obtain ⟨A, hA⟩ := hcurv
  refine ⟨A, hA.mono fun i hi z hz σ hσ => ?_⟩
  simpa only [SolutionFamily.rm04, metricRm04_apply] using hi z hz σ hσ

end RicciFlow.Bamler.Structure
