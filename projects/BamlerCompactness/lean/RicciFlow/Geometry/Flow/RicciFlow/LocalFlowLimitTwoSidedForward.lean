/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSidedStatic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.InitialConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.LocalPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.PartialDiffeomorph

/-!
# The forward stage of the pointed limit `P′` in the proof of Theorem 9.24

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24
(TeX l.6240–6242), takes a pointed limit `P′` of incomplete Ricci flows. Following scout S-PP, one
two-sided, full-radius stage of `P′` is built from DifferentialGeometry's local engines: a static
extraction at the base time `0` (`LocalFlowLimitTwoSidedStatic`), a forward extraction in time on
`[0, b]` (this file), and a backward extraction from `b` over `[a, b]`. This is not Hamilton's
compactness theorem as printed, and DifferentialGeometry is only called.

The flows are smooth Ricci flows on `[a, b]`, `a < 0 < b`, with `|Rm| ≤ C` everywhere on the
window. Under this global bound the metrics at two times of the window are uniformly equivalent,
which makes small closed balls at every time of the window compact, so Shi's estimate applies at
every time with the backward room it needs.

## Main results

- `inner_le_windowDistortion_sq_mul`, `riemannianEDistOf_le_windowDistortion_mul`: **the window
  distortion.** `g(s) ≤ Λ² g(t)` and `d_{g(s)} ≤ Λ d_{g(t)}` for `s, t ∈ [a, b]`, with
  `Λ = windowDistortion n C (b - a) = exp(n² |C| (b - a))`. This is DifferentialGeometry's
  `PDE.RicciFlow.metric_inner_exp_bounds_of_curvature_bound` with `edistOf_le_of_quad`.
- `curvDerivNorm_le_shiJetConst_of_window`: **jets on the window.** At every time `t ≥ a + τ` of
  the window and every point of the base ball `B_{g(0)}(y, R)`, `R < D`, all derivatives of the
  curvature are bounded by Shi's constant, uniformly. It is Part 1's recentred Shi estimate
  `curvDerivNorm_le_shiJetConst` on a time-`t` ball that is compact by the window distortion.
- `chartGramMatrix_contMDiffOn_of_localPullback`: the joint smoothness in time and space of the
  chart Gram matrices of a local pull-back of a Ricci flow, the hypothesis `hgram` of the forward
  engine (DifferentialGeometry's `chartGramMatrix_joint_contMDiffOn_of_pullback`).
- `exists_forward_stage`: **the forward stage.** Given partial diffeomorphisms `Φ k` from a
  manifold `Q` into the connected components of the base points, an open `V` in all their sources
  with images in the base balls, and pull-backs of the base-time metrics converging on compact
  subsets of `V`, a subsequence of the pulled-back flows converges on compact subsets of `V`,
  uniformly on `[0, b]`, to a Ricci flow on `V` that starts at the limit metric. The engine is
  DifferentialGeometry's
  `PDE.RicciFlow.exists_solution_subsequence_on_closed_interval_of_initial_convergence`, applied to
  the local pull-backs of DifferentialGeometry's
  `Perelman.KappaSolutions.exists_local_solution_of_partialDiffeomorph`.
-/

open Set Filter TopologicalSpace Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

universe u

/-- The distance distortion factor `exp(n² |C| T)` of a Ricci flow with `|Rm| ≤ C` over a window
of length `T` in dimension `n`: the square root of the factor of DifferentialGeometry's
`PDE.RicciFlow.metric_inner_exp_bounds_of_curvature_bound`. -/
def windowDistortion (n : ℕ) (C T : ℝ) : ℝ :=
  Real.exp ((n : ℝ) ^ 2 * |C| * T)

/-- The window distortion is at least `1`. -/
theorem one_le_windowDistortion (n : ℕ) (C : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ windowDistortion n C T :=
  Real.one_le_exp (by positivity)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Single

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
/-- **The window distortion of the metric.** Let `g` be a smooth Ricci flow on `[a, b]`, `a < b`,
with `|Rm_{g(σ)}|(x) ≤ C` for `σ ∈ [a, b]`. Then `g(s) ≤ Λ² g(t)` at `x` for `s, t ∈ [a, b]`, with
`Λ = windowDistortion n C (b - a)`. This is DifferentialGeometry's
`PDE.RicciFlow.metric_inner_exp_bounds_of_curvature_bound`. -/
theorem inner_le_windowDistortion_sq_mul {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {a b C s t : ℝ} (hab : a < b) (hg : IsRicciFlowOn g (Icc a b)) (x : N)
    (hRm : ∀ σ ∈ Icc a b, curvDerivNorm 0 (g σ) x ≤ C) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (g s).inner x v v ≤
      windowDistortion (Module.finrank ℝ E) C (b - a) ^ 2 * (g t).inner x v v := by
  set S := toSolutionOn g (RealTimeInterval.closed a b hab.le) with hSdef
  have hS : IsSolutionOn S := hg.isSolutionOn_closed hab subset_rfl
  have hsq : ∀ σ ∈ Icc a b,
      Tensor0SBundle.normSq0S (S.base.metric σ) x 4 (S.base.rm04 σ x) ≤ C ^ 2 := by
    intro σ hσ
    have h := hRm σ hσ
    rw [curvDerivNorm_zero_eq_sqrt] at h
    change Tensor0SBundle.normSq0S (g σ) x 4 (metricRm04 (g σ) x) ≤ _
    rw [metricRm04_apply]
    by_cases h0 : 0 ≤ Tensor0SBundle.normSq0S (g σ) x 4 (metricRm04At (g σ) x)
    · rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    · exact (lt_of_not_ge h0).le.trans (sq_nonneg _)
  have h := (metric_inner_exp_bounds_of_curvature_bound S hS subset_rfl subset_rfl x hsq hs ht
    v).2
  have hst : |s - t| ≤ b - a :=
    abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  have hexp : Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (C ^ 2) * |s - t|) ≤
      windowDistortion (Module.finrank ℝ E) C (b - a) ^ 2 := by
    rw [windowDistortion, ← Real.exp_nat_mul, Real.sqrt_sq_eq_abs]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 * |C| := by positivity
    push_cast
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right hexp (metric_inner_self_nonneg (g t) x v))

omit [SigmaCompactSpace N] in
/-- **The window distortion of the distance.** Let `g` be a smooth Ricci flow on `[a, b]`,
`a < b`, with `|Rm| ≤ C` everywhere on the window. Then `d_{g(s)} ≤ Λ d_{g(t)}` for
`s, t ∈ [a, b]`, with `Λ = windowDistortion n C (b - a)`: `inner_le_windowDistortion_sq_mul` and
DifferentialGeometry's `edistOf_le_of_quad`. -/
theorem riemannianEDistOf_le_windowDistortion_mul {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {a b C s t : ℝ} (hab : a < b) (hg : IsRicciFlowOn g (Icc a b))
    (hRm : ∀ σ ∈ Icc a b, ∀ z, curvDerivNorm 0 (g σ) z ≤ C) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (x y : N) :
    riemannianEDistOf (g s) x y ≤
      ENNReal.ofReal (windowDistortion (Module.finrank ℝ E) C (b - a)) *
        riemannianEDistOf (g t) x y := by
  have hΛ := one_le_windowDistortion (Module.finrank ℝ E) C (sub_nonneg.2 hab.le)
  have h := edistOf_le_of_quad (g t) (g s)
    (c := windowDistortion (Module.finrank ℝ E) C (b - a) ^ 2) (pow_pos (by linarith) 2)
    (fun z v => inner_le_windowDistortion_sq_mul hab hg z (fun σ hσ => hRm σ hσ z) hs ht v) x y
  rwa [Real.sqrt_sq (by linarith)] at h

/-- **Jets on the window.** Let `g` be a smooth Ricci flow on `[a, b]` with `0 ∈ [a, b]`,
`|Rm| ≤ C` everywhere on the window, and relatively compact balls `B_{g(0)}(y, D')` for `D' < D`.
Let `τ > 0`, `t ∈ [a + τ, b]` and `z ∈ B_{g(0)}(y, R)` with `R < D`. Then
`|∇^m Rm_{g(t)}|(z) ≤ shiJetConst n m (max C 1) τ ((D - R)/(2Λ))`,
`Λ = windowDistortion n C (b - a)`. The closed `g(t)`-ball of radius `(D - R)/(2Λ)` about `z` lies
in the compact ball `B̄_{g(0)}(y, (R + D)/2)` by the window distortion, and Part 1's recentred
Shi estimate `curvDerivNorm_le_shiJetConst` applies with the backward room `[t - τ, t]`. -/
theorem curvDerivNorm_le_shiJetConst_of_window {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    (y : N) {a b τ t C D R : ℝ} (hτ : 0 < τ) (hg : IsRicciFlowOn g (Icc a b))
    (h0 : (0 : ℝ) ∈ Icc a b) (ht : t ∈ Icc (a + τ) b) (hRD : R < D)
    (hcpt : ∀ D' < D, IsCompact (closure (riemannianBallOf (g 0) y D')))
    (hRm : ∀ σ ∈ Icc a b, ∀ z, curvDerivNorm 0 (g σ) z ≤ C)
    {z : N} (hz : z ∈ riemannianBallOf (g 0) y R) (m : ℕ) :
    curvDerivNorm m (g t) z ≤ shiJetConst (Module.finrank ℝ E) m (max C 1) τ
      ((D - R) / (2 * windowDistortion (Module.finrank ℝ E) C (b - a))) := by
  have hab : a < b := by linarith [ht.1, ht.2]
  have hz' : riemannianEDistOf (g 0) y z < ENNReal.ofReal R := hz
  have hR : 0 < R := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hz')
  set Λ := windowDistortion (Module.finrank ℝ E) C (b - a) with hΛdef
  have hΛ : 1 ≤ Λ := one_le_windowDistortion _ C (by linarith)
  have hΛ0 : 0 < Λ := by linarith
  set ρ := (D - R) / (2 * Λ) with hρdef
  have hρ : 0 < ρ := div_pos (by linarith) (by positivity)
  have hΛρ : Λ * ρ = (D - R) / 2 := by
    rw [hρdef]
    field_simp
  have htI : t ∈ Icc a b := ⟨by linarith [ht.1], ht.2⟩
  have hsub : riemannianClosedBallOf (g t) z ρ ⊆
      riemannianClosedBallOf (g 0) y ((R + D) / 2) := by
    intro w hw
    have hw' : riemannianEDistOf (g t) z w ≤ ENNReal.ofReal ρ := hw
    change riemannianEDistOf (g 0) y w ≤ _
    have hzw : riemannianEDistOf (g 0) z w ≤ ENNReal.ofReal (Λ * ρ) := by
      calc riemannianEDistOf (g 0) z w
          ≤ ENNReal.ofReal Λ * riemannianEDistOf (g t) z w :=
            riemannianEDistOf_le_windowDistortion_mul hab hg hRm h0 htI z w
        _ ≤ ENNReal.ofReal Λ * ENNReal.ofReal ρ := by gcongr
        _ = ENNReal.ofReal (Λ * ρ) := (ENNReal.ofReal_mul hΛ0.le).symm
    calc riemannianEDistOf (g 0) y w
        ≤ riemannianEDistOf (g 0) y z + riemannianEDistOf (g 0) z w :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal R + ENNReal.ofReal (Λ * ρ) := add_le_add hz'.le hzw
      _ = ENNReal.ofReal ((R + D) / 2) := by
          rw [hΛρ, ← ENNReal.ofReal_add hR.le (by linarith)]
          congr 1
          ring
  have hcompact : IsCompact (riemannianClosedBallOf (g t) z ρ) :=
    (isCompact_riemannianClosedBallOf_of_lt (g 0) y hcpt (by linarith)
      (by linarith)).of_isClosed_subset
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) hsub
  have hgt : IsRicciFlowOn g (Icc (t - τ) t) :=
    hg.mono (Icc_subset_Icc (by linarith [ht.1]) ht.2)
  exact curvDerivNorm_le_shiJetConst hτ (lt_of_lt_of_le one_pos (le_max_right C 1)) hρ hgt z
    hcompact (fun σ hσ w _ => (hRm σ ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩
      w).trans (le_max_left C 1)) m

end Single

section Pullback

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Joint smoothness of the chart Gram matrices of a local pull-back** (the hypothesis `hgram`
of DifferentialGeometry's
`PDE.RicciFlow.exists_solution_subsequence_on_closed_interval_of_initial_convergence`). Let `g` be
a smooth Ricci flow on `[c, d]`, `c ≤ d`, on `M`, `U ⊆ M` open, `Φ` a partial diffeomorphism from
`Q` into `U` and `V ⊆ Φ.source` open. If the family `h` on `V` is the pull-back of `g|_U` by `Φ`
(the form of the conclusion of DifferentialGeometry's
`Perelman.KappaSolutions.exists_local_solution_of_partialDiffeomorph`), its chart Gram matrices
are jointly smooth on `[c, d] × (trivialization base set)`. The proof is DifferentialGeometry's
`chartGramMatrix_joint_contMDiffOn_of_pullback` with `Y = val ∘ Φ ∘ val : V → M`. -/
theorem chartGramMatrix_contMDiffOn_of_localPullback (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {c d : ℝ} (hg : IsRicciFlowOn g (Icc c d)) (hcd : c ≤ d) (U : Opens M) (V : Opens Q)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q U ∞) (hV : (V : Set Q) ⊆ Φ.source)
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
    (hinner : ∀ t (x : V) (v w : TangentSpace 𝓘(ℝ, E) x), (h t).inner x v w =
      ((g t).restrictOpen U).inner (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w))
    (x₀ : V) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × V => chartGramMatrix (h p.1) x₀ p.2 i j)
      (Icc c d ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet) := by
  have hjoint :=
    (hg.locallySmooth c (left_mem_Icc.2 hcd) d (right_mem_Icc.2 hcd) hcd).contMDiffOn
  let Y : V → M := fun x => ((Φ (x : Q) : U) : M)
  have hΦ : ∀ x : V, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : Q → U) (x : Q) := fun x =>
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hV x.2))).mdifferentiableAt
      (by decide)
  have hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Y := by
    intro x
    have hx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : V => Φ (x : Q)) x := by
      rw [contMDiffAt_subtype_iff]
      exact Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hV x.2))
    exact (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U)).contMDiffAt.comp x hx
  have hdY : ∀ (x : V) (v : TangentSpace 𝓘(ℝ, E) x),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Y x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (x : Q) v := by
    intro x v
    have hvalU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) (Φ (x : Q)) :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U)).contMDiffAt.mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hvalV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : V → Q) x :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := V)).contMDiffAt.mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Y x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) (Φ (x : Q))).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : V => Φ (x : Q)) x) :=
      mfderiv_comp x hvalU ((hΦ x).comp x hvalV)
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : V => Φ (x : Q)) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : Q → U) (x : Q)).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : V → Q) x) :=
      mfderiv_comp x (hΦ x) hvalV
    rw [h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) V x v]
    exact mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) U _ _
  refine chartGramMatrix_joint_contMDiffOn_of_pullback g (Icc c d) hjoint h Y hY ?_ x₀ i j
  intro t _ x u v
  rw [hinner, SmoothRiemannianMetric.restrictOpen_inner, hdY x u, hdY x v]

end Pullback

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

/-- **The forward stage of `P′`** (proof of Bamler's Theorem 9.24, TeX l.6240–6242, in the
one-stage form of scout S-PP). Let `g i` be smooth Ricci flows on `[a, b]`, `a < 0 < b`, on
Hausdorff σ-compact manifolds `M i` modelled on `E`, with base points `y i`, relatively compact
balls `B_{g_i(0)}(y_i, D')` for `D' < D`, and `|Rm| ≤ C` everywhere on the window. Let `Q` be a
Hausdorff second countable manifold modelled on `E` with a metric `gQ`, `V ⊆ Q` open, `phi` a
sequence of indices, and `Φ k` partial diffeomorphisms from `Q` into the connected component of
`y (phi k)` whose sources contain `V` and which send `V` into the base ball
`B_{g_{phi k}(0)}(y_{phi k}, R)`, `R < D`. Suppose the pull-backs `G k` of the base-time metrics
to `V` converge to `gQ` in `C^∞` on compact subsets of `V`.

Then the pull-backs `P k t` of `g_{phi k}(t)` to `V` (for every time `t`), a subsequence `rho` and
a Ricci flow `gF` on `V` over `[0, b]` with `gF 0 = gQ|_V` satisfy: `P (rho i) t → gF t` in every
`C^m` norm, measured with `gQ`, uniformly on compact subsets of `V` and in `t ∈ [0, b]`.

The engine is DifferentialGeometry's
`PDE.RicciFlow.exists_solution_subsequence_on_closed_interval_of_initial_convergence`, applied to
the local pull-backs of DifferentialGeometry's
`Perelman.KappaSolutions.exists_local_solution_of_partialDiffeomorph`; its hypotheses `hgram` and
`hcurv` are `chartGramMatrix_contMDiffOn_of_localPullback` and
`curvDerivNorm_le_shiJetConst_of_window` (with the backward room `[a, 0]`). -/
theorem exists_forward_stage (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i))
    (y : ∀ i, M i) {a b C D R : ℝ} (ha : a < 0) (hb : 0 < b) (hRD : R < D)
    (hg : ∀ i, IsRicciFlowOn (g i) (Icc a b))
    (hcpt : ∀ i, ∀ D' < D, IsCompact (closure (riemannianBallOf (g i 0) (y i) D')))
    (hRm : ∀ i, ∀ σ ∈ Icc a b, ∀ z, curvDerivNorm 0 (g i σ) z ≤ C)
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
    [SecondCountableTopology Q] (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (V : Opens Q)
    (phi : ℕ → ℕ)
    (Φ : ∀ k, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q
      (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k))) ∞)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
    (hsource : ∀ k, (V : Set Q) ⊆ (Φ k).source)
    (himage : ∀ k, Subtype.val '' (Φ k '' (V : Set Q)) ⊆
      riemannianBallOf (g (phi k) 0) (y (phi k)) R)
    (hmetric : ∀ k (x : V) (v w : TangentSpace 𝓘(ℝ, E) x), (G k).inner x v w =
      ((g (phi k) 0).restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)))).inner
        (Φ k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) w))
    (hconv : MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V)) :
    ∃ P : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V,
      (∀ k t (x : V) (v w : TangentSpace 𝓘(ℝ, E) x), (P k t).inner x v w =
        ((g (phi k) t).restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)))).inner
          (Φ k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) w)) ∧
      ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ gF : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V,
        gF 0 = gQ.restrictOpen V ∧
        IsSolutionOn (toSolutionOn gF (RealTimeInterval.closed 0 b hb.le)) ∧
        ∀ K : Set V, IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N,
          ∀ t ∈ Icc 0 b, metricDerivNormSupOn K m (P (rho i) t) (gF t) (gQ.restrictOpen V) < ε := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace E Q
  have : SigmaCompactSpace Q := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) V.isOpen)
  have hab : a < b := ha.trans hb
  have hUc : ∀ k, IsClosed
      ((connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)) : Opens (M (phi k))) :
        Set (M (phi k))) := fun _ => isClosed_connectedComponent
  have : ∀ k, SigmaCompactSpace (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k))) :=
    fun k => (hUc k).sigmaCompactSpace
  let D0 := RealTimeInterval.closed a b hab.le
  let SU : ∀ k, SolutionOn (I := 𝓘(ℝ, E))
      (M := connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k))) D0 := fun k =>
    solutionOnRestrictOpen (toSolutionOn (g (phi k)) D0)
      (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)))
  have hSU : ∀ k, IsSolutionOn (SU k) := fun k =>
    isSolutionOn_restrict_connCompOpen _ ((hg (phi k)).isSolutionOn_closed hab subset_rfl)
      (y (phi k))
  choose S hS hSmetric using fun k =>
    Perelman.KappaSolutions.exists_local_solution_of_partialDiffeomorph (SU k) (hSU k) (Φ k) V
      (hsource k)
  have hS0 : ∀ k, (S k).base.metric 0 = G k := fun k =>
    SmoothRiemannianMetric.ext_inner fun x v w => (hSmetric k 0 x v w).trans (hmetric k x v w).symm
  have hinitial : MetricCInfConvergenceOnCompacts (fun k => (S k).base.metric 0)
      (gQ.restrictOpen V) (gQ.restrictOpen V) := by
    rw [show (fun k => (S k).base.metric 0) = G from funext hS0]
    exact hconv
  have hcurv : ∀ K : Set V, IsCompact K → ∀ q : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc 0 b, ∀ x ∈ K, curvDerivNorm q ((S i).base.metric t) x ≤ C' := by
    intro K _ q
    refine ⟨max (shiJetConst (Module.finrank ℝ E) q (max C 1) (-a)
      ((D - R) / (2 * windowDistortion (Module.finrank ℝ E) C (b - a)))) 0, le_max_right _ _,
      Eventually.of_forall fun i t ht x _ => ?_⟩
    rw [curvDerivNorm_eq_of_partialDiffeomorph_restriction (Φ i) V (hsource i) _ _
      (hSmetric i t) q x]
    refine le_trans ?_ (le_max_left _ _)
    refine (curvDerivNorm_restrictOpen _ _ q _).trans_le ?_
    exact curvDerivNorm_le_shiJetConst_of_window (y (phi i)) (neg_pos.2 ha) (hg (phi i))
      ⟨ha.le, hb.le⟩ ⟨by linarith [ht.1], ht.2⟩ hRD (hcpt (phi i)) (hRm (phi i))
      (himage i ⟨_, ⟨x, x.2, rfl⟩, rfl⟩) q
  obtain ⟨rho, hrho, gF, hgF0, hgFsol, -, hgFconv⟩ :=
    exists_solution_subsequence_on_closed_interval_of_initial_convergence S hS
      (gQ.restrictOpen V) hb (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (fun n x i j => chartGramMatrix_contMDiffOn_of_localPullback (g (phi n))
        ((hg (phi n)).mono (Icc_subset_Icc ha.le le_rfl)) hb.le _ V (Φ n) (hsource n)
        (fun t => (S n).base.metric t) (hSmetric n) x i j)
      hinitial hcurv
  exact ⟨fun k t => (S k).base.metric t, hSmetric, rho, hrho, gF, hgF0, hgFsol, hgFconv⟩

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
