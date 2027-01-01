/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlatSegmentGenProof

/-! # (P-a-1) the flat level segment in one chart, split (job J419)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143 (line 7140: `{y∞ = 0}` is totally geodesic and flat). Target:
`WindowChartLevelFlatSegmentStatement` (`CentredWindowLevelFlatSegmentGenProof.lean:85`).

`windowChartLevelFlatSegment_of_leaves` proves the target over the two leaves (F-2a)
`WindowChartFlatEikonalBoundStatement` and (F-2b) `WindowChartFlatOrbitDirectionStatement`
(`windowChartFlatEikonalDirection_of_children` gives (F-2) from them), and
`windowChartLevelFlatSegment_of_children` proves the target over the intermediate

* (F-2) `WindowChartFlatEikonalDirectionStatement`: at every chart point there is a flat chart `Φ`
  (Riemannian distance = Euclidean distance on `Φ.source`) and a ball `B(Φ b, r) ⊆ Φ.target` on
  which each `u'_a ∘ Φ⁻¹` is differentiable with `‖d(u'_a ∘ Φ⁻¹)‖ ≤ 1` and has derivative `1` in
  one fixed unit direction `e_a`;

and two pieces proved here:

* (F-1) `euclideanEikonalAffine`: a differentiable `f` on a convex set with `‖df‖ ≤ 1` and
  `df(e) = 1` for a fixed unit `e` is affine, `f z = f z₀ + ⟪e, z - z₀⟫` (equality case of
  Cauchy–Schwarz, then the mean value inequality);
* (F-3) the glue: the level set of the affine `u'_a ∘ Φ⁻¹` in a ball of radius `≤ 1/2` is convex,
  `β` is the clamped straight segment, `ℓ = |Φ b₁ - Φ b₀| < 1`.

No second derivatives (`hessTensorAt` is not used).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The child (F-2) -/

/-- **Child (F-2): eikonal coordinates with a fixed unit direction in a flat chart** (Bamler III
lines 7137–7143). Let `(u', Ψ)` be a past spacetime splitting, `c` a regular chart, `τ` an open
time of `c` with `τ < -1/2` and `Rm(g_c(τ)) = 0`. Every `b` lies in the source of a smooth chart
`Φ` in which `d_{g_c(τ)}` is Euclidean, with a ball `B(Φ b, r) ⊆ Φ.target` on which, for each
`a`, `f_a = u'_a ∘ c(Φ⁻¹(·), τ)` is differentiable, `‖df_a‖ ≤ 1`, and `df_a(e_a) = 1` for one
unit vector `e_a` (independent of the point).

*TeX.* Line 7140; the splitting map `y∞` and its action (line 7131).

*Why true.* `flatChartDistance` gives `Φ` (if `c.dim = 0` then `k = 0`, since `identities` asks
`|∇u'_a| = 1`, and `Φ` is the chart of the isolated point `b`). (i) `identities`: `gradientFun`
is `metricSharp ∘ mvfderiv`, junk `0` off differentiability, so `|∇u'_a| = 1` makes `u'_a`
differentiable at every chart point; `|du'_a|_g = 1` and `d_g = d_Euclid` on `Φ.source` give
`‖df_a‖ ≤ 1` (mean value along segments: `f_a` is `1`-Lipschitz on the convex ball, so its
derivative has norm `≤ 1`). (ii) The orbit `o(s) = Φ(Ψ_{s eₐ} x)` stays in the chart for
`|s|` small (`continuousOn`, open chart image), is `1`-Lipschitz (`lipschitz`, slice distance =
chart distance locally) and `f_a(o s) = f_a(o 0) + s` (`shift`); with `f_a` `1`-Lipschitz this
forces `|o s - o s'| = |s - s'|`, so `o(s) = Φ x + s e(x)` with `|e(x)| = 1` (equality in the
triangle inequality of `ℝ^d`) and `df_a(e(x)) = 1`. (iii) `Ψ_{s eₐ}` preserves chart distances
(`chart`), so `|z - w + s (e(z) - e(w))| = |z - w|` for nearby `z, w` and both signs of small
`s`: `2s⟪z - w, e(z) - e(w)⟫ + s²|e(z) - e(w)|² = 0`, so `e(z) = e(w)`. Shrinking `r`, `e`
is constant on the ball. *Toy.* `u = z` on `ℝ³`, `Ψ` the `z`-translation: `e = ∂_z`. Without
(i) (`u = z + f(x, y)`), `df(∂_z) = 1` still holds but `‖df‖ ≤ 1` fails, so the gradient
identity is used exactly in the bound.
*Size.* 200–320 (flat chart restriction 30, differentiability/eikonal bound 60–100, straight
orbits 60–100, constant direction 50–90). -/
def WindowChartFlatEikonalDirectionStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {k : ℕ} (u' : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t),
    IsPastSpacetimeSplittingGen F u' Ψ →
    ∀ (c : F.RegularChart) (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ c.openTimes → τ < -1 / 2 →
    (∀ q, metricRm04At (c.metric τ) q = 0) →
    ∀ b : c.Carrier, ∃ (Φ : PartialDiffeomorph (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
        c.Carrier (EuclideanSpace ℝ (Fin c.dim)) ∞) (r : ℝ),
      b ∈ Φ.source ∧ 0 < r ∧ Metric.ball (Φ b) r ⊆ Φ.target ∧
      (∀ y ∈ Φ.source, ∀ y' ∈ Φ.source,
        riemannianEDistOf (c.metric τ) y y' = edist (Φ y) (Φ y')) ∧
      ∀ a, ∃ e : EuclideanSpace ℝ (Fin c.dim), ‖e‖ = 1 ∧ ∀ z ∈ Metric.ball (Φ b) r,
        DifferentiableAt ℝ (fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩))) z ∧
        ‖fderiv ℝ (fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩))) z‖ ≤ 1 ∧
        fderiv ℝ (fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩))) z e = 1

/-! ## The two children of (F-2) -/

/-- **Child (F-2a): a flat eikonal chart** (Bamler III line 7140, identities
`eq_y_infty_identities`, line 5336). In the setting of (F-2), every `b` lies in the source of a
smooth chart `Φ` in which `d_{g_c(τ)}` is Euclidean, with a ball `B(Φ b, r) ⊆ Φ.target` on which
each `f_a = u'_a ∘ c(Φ⁻¹(·), τ)` is differentiable with `‖df_a‖ ≤ 1`.

*Why true.* `flatChartDistance` (`FlatIsometricChartChildren.lean:342`) gives `Φ` with convex
target when `c.dim ≥ 1`; if `c.dim = 0` then `k = 0` (`|∇u'_a| = 1` is impossible in `ℝ⁰`) and
`Φ` is the chart of the isolated point `b`. `identities`: `gradientFun = metricSharp ∘ mvfderiv`
and `mfderiv` is `0` off differentiability, so `g(∇u'_a, ∇u'_a) = 1` makes `u'_a ∘ c(·, τ)`
manifold-differentiable everywhere, hence `f_a` differentiable on `Φ.target`. Since `Φ` preserves
distance it is a Riemannian isometry (`Φ^* δ = g`, from `FlatIsometricChartStatement`, or by the
mean value inequality along segments, `|f_a z - f_a w| ≤ d_g = |z - w|` on the convex target),
so `‖df_a‖ ≤ |du'_a|_g = 1`. *Toy.* `u = z` on flat `ℝ³`: `f = z`, `‖df‖ = 1`.
*Size.* 80–140. -/
def WindowChartFlatEikonalBoundStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {k : ℕ} (u' : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t),
    IsPastSpacetimeSplittingGen F u' Ψ →
    ∀ (c : F.RegularChart) (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ c.openTimes → τ < -1 / 2 →
    (∀ q, metricRm04At (c.metric τ) q = 0) →
    ∀ b : c.Carrier, ∃ (Φ : PartialDiffeomorph (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
        c.Carrier (EuclideanSpace ℝ (Fin c.dim)) ∞) (r : ℝ),
      b ∈ Φ.source ∧ 0 < r ∧ Metric.ball (Φ b) r ⊆ Φ.target ∧
      (∀ y ∈ Φ.source, ∀ y' ∈ Φ.source,
        riemannianEDistOf (c.metric τ) y y' = edist (Φ y) (Φ y')) ∧
      ∀ a, ∀ z ∈ Metric.ball (Φ b) r,
        DifferentiableAt ℝ (fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩))) z ∧
        ‖fderiv ℝ (fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩))) z‖ ≤ 1

/-- **Child (F-2b): the orbit direction is a fixed unit vector** (Bamler III lines 7131,
7137–7143). In the setting of (F-2), let `Φ` be a chart at `b` in which `d_{g_c(τ)}` is Euclidean
on `Φ.source`, with `B(Φ b, r) ⊆ Φ.target` on which each `f_a = u'_a ∘ c(Φ⁻¹(·), τ)` is
differentiable with `‖df_a‖ ≤ 1`. Then on a smaller ball `B(Φ b, r')` each `f_a` has derivative
`1` in one fixed unit direction `e_a`.

*Why true.* (ii) For `x = Φ⁻¹ z` near `b` and `|s|` small, `Ψ_{s eₐ}(c(x, τ)) = c(y_s, τ)` with
`y_s ∈ Φ.source` (`continuousOn`, `zero`, `c.isOpenEmbedding`; the action keeps the time), and
`o(s) = Φ y_s` is `1`-Lipschitz (`lipschitz`, `c.localIsometry`, Euclidean distance on
`Φ.source`) with `f_a(o s) = f_a(z) + s` (`shift`). As `f_a` is `1`-Lipschitz on the convex ball
(`‖df_a‖ ≤ 1`), `|s - s'| ≤ |o s - o s'| ≤ |s - s'|`; equality in the triangle inequality of
`ℝ^d` gives `o(s) = z + s e(z)`, `‖e(z)‖ = 1`, so `df_a(z) e(z) = 1`. (iii) `Ψ_{s eₐ}` preserves
`d_{g_c(τ)}` locally (`chart` with `localIsometry` of `c` and `c'`), so
`|z - w + s (e(z) - e(w))| = |z - w|` for `z, w` near `Φ b` and small `s` of both signs:
`2s⟪z - w, e(z) - e(w)⟫ + s²‖e(z) - e(w)‖² = 0`, hence `e(z) = e(w)`. Take `r'` so small that all
this holds on `B(Φ b, r')`. *Toy.* `u = z` on `ℝ³`, `Ψ` the `z`-translation, `e = ∂_z`; the
radial `u = |z|` (straight unit-speed orbits, not isometric) shows (iii) is needed.
*Size.* 150–220 (orbit in chart 40–60, straight orbit 60–80, constant direction 50–80). -/
def WindowChartFlatOrbitDirectionStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {k : ℕ} (u' : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t),
    IsPastSpacetimeSplittingGen F u' Ψ →
    ∀ (c : F.RegularChart) (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ c.openTimes → τ < -1 / 2 →
    (∀ q, metricRm04At (c.metric τ) q = 0) →
    ∀ (Φ : PartialDiffeomorph (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
        c.Carrier (EuclideanSpace ℝ (Fin c.dim)) ∞) (b : c.Carrier) (r : ℝ),
      b ∈ Φ.source → 0 < r → Metric.ball (Φ b) r ⊆ Φ.target →
      (∀ y ∈ Φ.source, ∀ y' ∈ Φ.source,
        riemannianEDistOf (c.metric τ) y y' = edist (Φ y) (Φ y')) →
      (∀ a, ∀ z ∈ Metric.ball (Φ b) r,
        DifferentiableAt ℝ (fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩))) z ∧
        ‖fderiv ℝ (fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩))) z‖ ≤ 1) →
      ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∀ a, ∃ e : EuclideanSpace ℝ (Fin c.dim), ‖e‖ = 1 ∧
        ∀ z ∈ Metric.ball (Φ b) r',
          fderiv ℝ (fun w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩))) z e = 1

/-- **(F-2) over (F-2a) and (F-2b).** -/
theorem windowChartFlatEikonalDirection_of_children
    (hA : WindowChartFlatEikonalBoundStatement.{u})
    (hB : WindowChartFlatOrbitDirectionStatement.{u}) :
    WindowChartFlatEikonalDirectionStatement.{u} := by
  intro I F k u' Ψ hS c τ hτ hτo hτneg hflat b
  obtain ⟨Φ, r, hb, hr, hball, hdist, hbd⟩ := hA F u' Ψ hS c τ hτ hτo hτneg hflat b
  obtain ⟨r', hr', hr'r, hdir⟩ :=
    hB F u' Ψ hS c τ hτ hτo hτneg hflat Φ b r hb hr hball hdist hbd
  refine ⟨Φ, r', hb, hr', (Metric.ball_subset_ball hr'r).trans hball, hdist, fun a => ?_⟩
  obtain ⟨e, he, hfe⟩ := hdir a
  exact ⟨e, he, fun z hz =>
    ⟨(hbd a z (Metric.ball_subset_ball hr'r hz)).1,
      (hbd a z (Metric.ball_subset_ball hr'r hz)).2, hfe z hz⟩⟩

/-! ## (F-1) the Euclidean eikonal lemma -/

/-- **(F-1) eikonal functions with a fixed unit direction are affine.** On a convex set
`U` of a real inner product space, a differentiable `f` with `‖df‖ ≤ 1` and `df(e) = 1` for a
fixed unit `e` satisfies `f z = f z₀ + ⟪e, z - z₀⟫`: the Riesz vector `g` of `df` has `‖g‖ ≤ 1`
and `⟪g, e⟫ = 1`, so `‖g - e‖² ≤ 0`; then the mean value inequality with `φ = ⟪e, ·⟫`. -/
theorem euclideanEikonalAffine {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {U : Set H} {f : H → ℝ} {e : H} (hU : Convex ℝ U) (he : ‖e‖ = 1)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ 1 ∧ fderiv ℝ f z e = 1)
    {z₀ z : H} (hz₀ : z₀ ∈ U) (hz : z ∈ U) : f z = f z₀ + ⟪e, z - z₀⟫ := by
  have hd : ∀ x ∈ U, fderiv ℝ f x = innerSL ℝ e := by
    intro x hx
    obtain ⟨-, hn, h1⟩ := hf x hx
    set g := (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x) with hg
    have hgx : ∀ h, fderiv ℝ f x h = ⟪g, h⟫ := fun h => by
      rw [hg, InnerProductSpace.toDual_symm_apply]
    have hgn : ‖g‖ ≤ 1 := by rw [hg, LinearIsometryEquiv.norm_map]; exact hn
    have hge : ⟪g, e⟫ = 1 := by rw [← hgx]; exact h1
    have hsq : ‖g - e‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hge, he]
      nlinarith [norm_nonneg g]
    have hge' : g = e := by
      have : ‖g - e‖ = 0 := by nlinarith [norm_nonneg (g - e)]
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    ext h
    rw [hgx, hge', innerSL_apply_apply]
  have key := hU.norm_image_sub_le_of_norm_fderiv_le' (f := f) (φ := innerSL ℝ e) (C := 0)
    (fun x hx => (hf x hx).1) (fun x hx => by rw [hd x hx, sub_self, norm_zero]) hz₀ hz
  rw [zero_mul, norm_le_zero_iff, innerSL_apply_apply] at key
  linarith

/-! ## (F-3) the glue -/

/-- **(P-a-1) over (F-2)** (Bamler III lines 7137–7143). In the ball `B(Φ b, r')`, `r' ≤ 1/2`,
each `u'_a ∘ Φ⁻¹` is affine (`euclideanEikonalAffine`), so two level points `b₀, b₁` of
`V = Φ⁻¹ B(Φ b, r')` are joined by `β t = Φ⁻¹((1 - t)Φ b₀ + tΦ b₁)` (clamped to `[0, 1]`),
which stays on the level set, with `d(β t, β s) = |s - t| |Φ b₁ - Φ b₀|` and
`ℓ = |Φ b₁ - Φ b₀| < 2r' ≤ 1`. -/
theorem windowChartLevelFlatSegment_of_children
    (hF2 : WindowChartFlatEikonalDirectionStatement.{u}) :
    WindowChartLevelFlatSegmentStatement.{u} := by
  intro I F k u' Ψ hS c τ hτ hτo hτneg hflat b
  obtain ⟨Φ, r, hb, hr, hball, hdist, hdir⟩ := hF2 F u' Ψ hS c τ hτ hτo hτneg hflat b
  set p := Φ b with hp
  set r' := min r (1 / 2) with hr'
  have hr'0 : 0 < r' := lt_min hr (by norm_num)
  have hballr' : Metric.ball p r' ⊆ Φ.target :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  set f : Fin k → EuclideanSpace ℝ (Fin c.dim) → ℝ :=
    fun a w => u' a (c.toSpaceTime (Φ.symm w, ⟨τ, hτ⟩)) with hfdef
  -- each `f a` is affine on `B(p, r)`
  have haff : ∀ a, ∃ e : EuclideanSpace ℝ (Fin c.dim), ∀ z ∈ Metric.ball p r,
      f a z = f a p + ⟪e, z - p⟫ := by
    intro a
    obtain ⟨e, he, hfe⟩ := hdir a
    exact ⟨e, fun z hz =>
      euclideanEikonalAffine (convex_ball p r) he hfe (Metric.mem_ball_self hr) hz⟩
  choose e he using haff
  have hcont : ContinuousOn Φ Φ.source := Φ.contMDiffOn_toFun.continuousOn
  refine ⟨Φ.source ∩ Φ ⁻¹' Metric.ball p r', ?_, ?_⟩
  · exact inter_mem (Φ.open_source.mem_nhds hb) ((hcont.continuousAt
      (Φ.open_source.mem_nhds hb)).preimage_mem_nhds (Metric.ball_mem_nhds p hr'0))
  intro b₀ hb₀ b₁ hb₁ hl₀ hl₁
  set z₀ := Φ b₀ with hz₀
  set z₁ := Φ b₁ with hz₁
  have hinv : ∀ y ∈ Φ.source, Φ.symm (Φ y) = y := fun y hy => Φ.toPartialEquiv.left_inv hy
  have hsrc : ∀ w ∈ Φ.target, Φ.symm w ∈ Φ.source := fun w hw => Φ.toPartialEquiv.map_target hw
  have hright : ∀ w ∈ Φ.target, Φ (Φ.symm w) = w := fun w hw => Φ.toPartialEquiv.right_inv hw
  have hw₀ : z₀ ∈ Metric.ball p r' := hb₀.2
  have hw₁ : z₁ ∈ Metric.ball p r' := hb₁.2
  set L : ℝ → EuclideanSpace ℝ (Fin c.dim) :=
    fun t => AffineMap.lineMap z₀ z₁ ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) with hL
  have hLball : ∀ t, L t ∈ Metric.ball p r' := fun t =>
    (convex_ball p r').lineMap_mem hw₀ hw₁ (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hLr : ∀ t, L t ∈ Metric.ball p r :=
    fun t => Metric.ball_subset_ball (min_le_left _ _) (hLball t)
  have hLcont : Continuous L :=
    (AffineMap.lineMap_continuous (p := z₀) (q := z₁)).comp
      (continuous_subtype_val.comp continuous_projIcc)
  have hdℓ : dist z₀ z₁ < 1 := by
    have h₀ := Metric.mem_ball.1 hw₀
    have h₁ := Metric.mem_ball.1 hw₁
    have := dist_triangle_right z₀ z₁ p
    have : r' ≤ 1 / 2 := min_le_right _ _
    linarith
  have hLt : ∀ t ∈ Icc (0 : ℝ) 1, L t = t • (z₁ - z₀) + z₀ := fun t ht => by
    simp only [hL, projIcc_of_mem _ ht, AffineMap.lineMap_apply_module']
  have hL0 : L 0 = z₀ := by
    rw [hLt 0 (left_mem_Icc.2 zero_le_one), zero_smul, zero_add]
  have hL1 : L 1 = z₁ := by
    rw [hLt 1 (right_mem_Icc.2 zero_le_one), one_smul, sub_add_cancel]
  refine ⟨fun t => Φ.symm (L t), dist z₀ z₁, ?_, dist_nonneg, hdℓ, ?_, ?_, ?_, ?_⟩
  · exact Φ.contMDiffOn_invFun.continuousOn.comp_continuous hLcont
      (fun t => hballr' (hLball t))
  · change Φ.symm (L 0) = b₀
    rw [hL0]
    exact hinv b₀ hb₀.1
  · change Φ.symm (L 1) = b₁
    rw [hL1]
    exact hinv b₁ hb₁.1
  · intro t ht a
    have hz₀l : f a z₀ = 0 := by
      change u' a (c.toSpaceTime (Φ.symm (Φ b₀), ⟨τ, hτ⟩)) = 0
      rw [hinv b₀ hb₀.1]; exact hl₀ a
    have hz₁l : f a z₁ = 0 := by
      change u' a (c.toSpaceTime (Φ.symm (Φ b₁), ⟨τ, hτ⟩)) = 0
      rw [hinv b₁ hb₁.1]; exact hl₁ a
    change f a (L t) = 0
    have hr₀ := he a z₀ (Metric.ball_subset_ball (min_le_left _ _) hw₀)
    have hr₁ := he a z₁ (Metric.ball_subset_ball (min_le_left _ _) hw₁)
    have h0 : ⟪e a, z₀ - p⟫ = -f a p := by linarith
    have h1 : ⟪e a, z₁ - p⟫ = -f a p := by linarith
    rw [he a (L t) (hLr t), hLt t ht]
    have hlin : (t • (z₁ - z₀) + z₀ - p) = t • (z₁ - p) + (1 - t) • (z₀ - p) := by
      module
    rw [hlin, inner_add_right, inner_smul_right, inner_smul_right, h0, h1]
    ring
  · intro t ht s hs
    change riemannianEDistOf (c.metric τ) (Φ.symm (L t)) (Φ.symm (L s)) ≤ _
    rw [hdist _ (hsrc _ (hballr' (hLball t))) _ (hsrc _ (hballr' (hLball s))),
      hright _ (hballr' (hLball t)), hright _ (hballr' (hLball s)), edist_dist]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [hL, projIcc_of_mem _ ht, projIcc_of_mem _ hs, dist_lineMap_lineMap]
    rw [Real.dist_eq, abs_sub_comm]

/-- **(P-a-1) over the two leaves (F-2a), (F-2b)** (Bamler III lines 7137–7143). -/
theorem windowChartLevelFlatSegment_of_leaves
    (hA : WindowChartFlatEikonalBoundStatement.{u})
    (hB : WindowChartFlatOrbitDirectionStatement.{u}) :
    WindowChartLevelFlatSegmentStatement.{u} :=
  windowChartLevelFlatSegment_of_children (windowChartFlatEikonalDirection_of_children hA hB)

end RicciFlow.Bamler.Structure
