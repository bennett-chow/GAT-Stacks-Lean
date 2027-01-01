/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideRadiusProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabFinalWindowFill

/-! # (PW-S) of `Cl_x_pp_no_expansion` over an early flat centre and a capture lemma

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7240–7290; Perelman's pseudolocality (§10 of arXiv:math/0211159).

The target is `WeakBckwdsDevNoExpansionCurvPastWideSlabStatement` (PW-S,
`WeakBckwdsDevNoExpansionCurvPastWideRadiusProof.lean`). It is closed here over two children:

* **(S1)** `WeakBckwdsDevNoExpansionWideSlabFlatCentreStatement` (limit side, lines
  7262–7284): row points `cᵢ` whose time-`(Tᵢ - τ)` balls of any prescribed radius are almost
  Euclidean for every `τ ∈ [120, 130]`, with the conjugate heat kernels of the far points
  `W₁`-close to `cᵢ` on those slices;
* **(S3)** `WeakBckwdsDevWideSlabCaptureStatement` (single row, lines 7284–7288): a closed
  Ricci flow with such a centre places the time-`T` ball `B_T(x, 2ϱ)` inside the time-`(T - 121)`
  ball of half the radius about the centre.

The pseudolocality step (S2) is proved here: `weakBckwdsDevNoExpansionCurvPastWideSlab_of_children`
applies `ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end` (`a = 1`) at each
`z ∈ B_T(x'ᵢ, 2ϱ)`, base slice `Tᵢ - 121`, radius `11 / e`: the almost Euclidean ball about
`z` is a sub-ball of the one about `cᵢ` (`initialGeometry_of_ball_subset`), and on
`[Tᵢ - 101, Tᵢ]` the bound is `1/20 + 1/121 ≤ 1`, so `K = 1`.

**The early slice (checked on paper).** Monotonicity of `W₁` under the conjugate heat flow
points the wrong way for a lower bound at an earlier slice, and none is used: the flat ball is
transported from `t*` to the slices `t* - τ` along the static worldlines of the limit
`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` (its time vector field is a Killing isometry between slices), so
`B(z'∞, A')` stays Euclidean and relatively compact in `ℛ`. What (S3) needs at the early slices
is an *upper* bound `∫ d(cᵢ, ·) dν_{x'ᵢ, Tᵢ; Tᵢ - τ} ≤ C₀`: in the static flat limit
`Var(μ_{t*}, δ_{z'∞}) ≤ C` (line 7268) and `Δ d² ≤ 2n` on the cone give
`∫ d²(z'∞(t* - τ'), ·) dμ_{t* - τ'} ≤ C + 2nτ'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Sub-balls of an almost Euclidean ball -/

section IGMono
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- **Initial geometry passes to sub-balls and to larger defects.** If the ball of radius `r`
about `p` has scalar curvature `≥ -1/r²` and is `δ`-almost Euclidean, then every ball of radius
`r' ∈ (0, r]` inside it is `δ'`-almost Euclidean for `δ' ≥ δ`, with scalar curvature
`≥ -1/r'²`. -/
theorem initialGeometry_of_ball_subset {g : SmoothRiemannianMetric I N} {p q : N}
    {r r' δ δ' : ℝ} (h : RicciFlow.Pseudolocality.InitialGeometry g p r δ)
    (hr' : 0 < r') (hrr : r' ≤ r) (hδ : δ ≤ δ')
    (hsub : riemannianBallOf g q r' ⊆ riemannianBallOf g p r) :
    RicciFlow.Pseudolocality.InitialGeometry g q r' δ' := by
  refine ⟨fun x hx => ?_, fun Ω hΩ hc hb hΩV => ?_⟩
  · have h1 := h.1 x (hsub hx)
    have h2 : 1 / r ^ 2 ≤ 1 / r' ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr'.le hrr 2)
    linarith
  · have h3 := h.2 Ω hΩ hc hb (hΩV.trans hsub)
    unfold RicciFlow.Geometry.Comparison.Isoperimetry.IsoperimetricInequality at h3 ⊢
    refine le_trans ?_ h3
    gcongr

end IGMono

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

/-- **Child (S1): an early flat centre for the far points** (Bamler III, lines 7262–7284).
For a row-maximal cone limit `L` there is `C₀` such that for every `δ > 0` and radius `r > 0`
there is `A₀` such that for `A ≥ A₀` and far points `x'ᵢ` there are row points `cᵢ` with,
eventually along `L`'s indices and for every `τ ∈ [120, 130]`: the time-`(Tᵢ - τ)` ball of
radius `r` about `cᵢ` is `δ`-almost Euclidean with scalar curvature `≥ -1/r²`, and
`∫ d_{Tᵢ - τ}(cᵢ, ·) dν_{x'ᵢ, Tᵢ; Tᵢ - τ} ≤ C₀`.

*Why true (route).* Pass to any subsequence and a further one with `𝔽`-convergence to the
static flat cone `𝒳` (lines 7186–7199) and `ν_{x'ᵢ} → μ` (line 7244). The source's point
`z'∞ ∈ ℛ_{t*}` (line 7268: `d_{W₁}(ν_{x∞;t*}, δ_{z'∞}) ≥ A/2`, `Var(μ_{t*}, δ_{z'∞}) ≤ C`,
`|y∞(z'∞)|² ≤ C`) lies at distance `≳ A` from the axis of the cone, whose angle is
`≥ 2π e^{-Y}`; so for `A ≥ A₀(n, Y, r)` the ball `B(z'∞, 2r)` is Euclidean and relatively
compact in `ℛ_{t*}`, and so is its translate along the static worldlines to every slice
`t* - τ'` (`τ' ∈ [118, 129]`, covering `Tᵢ - τ` since `Tᵢ - tᵢ ∈ [1, 2]`). Take `cᵢ` the
row points of the worldline; smooth convergence on that compact part of `ℛ` gives the
`δ`-almost Euclidean isoperimetry (`exists_isoperimetric_chart_error`) and scalar curvature
`→ 0`. The `W₁` bound with `C₀ = C(n)` comes from `Var(μ_{t*}, δ_{z'∞}) ≤ C` transported by
the static heat flow (`Δ d² ≤ 2n`) and `W₁`-convergence within the correspondence. No `W₁`
*lower* bound at the early slices is needed. The `∀ᶠ` along `L` follows by the
sub-subsequence argument, as `C₀`, `A₀` are universal.

*Refute note.* Static flat rows (`ℝⁿ`): `cᵢ = x'ᵢ`, exact Euclidean balls, `∫ d ≤ √(2nτ)`. -/
def WeakBckwdsDevNoExpansionWideSlabFlatCentreStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₀ : ℝ, ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ c : ∀ i, (X i).data.M, ∀ᶠ k in atTop, ∀ τ ∈ Icc (120 : ℝ) 130,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X (L.subsequence k)).data.S.base.metric
          ((X (L.subsequence k)).time - τ)))
        (c (L.subsequence k) : ModelChanged E (X (L.subsequence k)).data.M) r δ ∧
      ∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - τ)
          (c (L.subsequence k)) w
        ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
          (X (L.subsequence k)).kernel (X (L.subsequence k)).time (x' (L.subsequence k))
          ((X (L.subsequence k)).time - τ)) ≤ C₀

/-- **Child (S3): capture of the time-`T` ball by an early flat centre** (Bamler III,
lines 7284–7288; Bamler HK, `P*`-neighbourhoods versus conventional ones). There is a
universal `δ₀ > 0` such that for all `C₀, ϱ` there is `r₁` with: for `r ≥ r₁`, every closed row
`X` regular on its kernel slab, which reaches back to `T - 130`, and points `x, c` such that for
every `τ ∈ [120, 130]` the time-`(T - τ)` ball of radius `r` about `c` is `δ₀`-almost Euclidean
with scalar curvature `≥ -1/r²` and `∫ d_{T - τ}(c, ·) dν_{x, T; T - τ} ≤ C₀`, every `z` with
`d_T(x, z) < 2ϱ` has `d_{T - 121}(c, z) < r / 2`.

*Why true (route).* Pseudolocality (`a = a(n)` small, radius `√130/e`) at every centre of
`B_{T - 130}(c, r/2)` bounds `|Rm| ≤ a/(σ - T + 130) + 1/130` on the moving balls up to `T`;
on `[T - 124, T]` this is `≤ 1`. The `W₁` bound at `T - 124` puts `(x, T)` in
`P*(c, T - 124; C₀ + 1, 0, 124)`, which under that curvature bound lies in the conventional
neighbourhood `P(c, T - 124; C(n, C₀), 0, 124)` (Bamler HK, corollaries on `P*` versus `P`,
cited at line 7286). Distance distortion on `[T - 124, T]` (Perelman, Lemma 8.3, with the
bounded curvature) moves `d(c, x)` and `d(x, z)` by factors and additive terms depending on
`n` only; so `d_{T - 121}(c, z) ≤ C(n, C₀, ϱ) < r / 2` once `r ≥ r₁`.

*Refute note.* Flat `ℝⁿ` (static): `∫ d(c, ·) dν_x ≥ |c - x|`, so `|c - z| < C₀ + 2ϱ`; take
`r₁ = 2(C₀ + 2ϱ) + 1`. `δ₀` comes before `C₀` (it is the pseudolocality constant). -/
def WeakBckwdsDevWideSlabCaptureStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ C₀ ϱ : ℝ, ∃ r₁ : ℝ, ∀ r : ℝ, r₁ ≤ r →
  ∀ (X : ClosedUnitRicciSource.{u} E) (x c : X.data.M),
    X.kernelStart ≤ X.time - 130 → Icc X.kernelStart X.time ⊆ X.domain.regular →
    (∀ τ ∈ Icc (120 : ℝ) 130,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric (X.data.S.base.metric (X.time - τ)))
        (c : ModelChanged E X.data.M) r δ₀ ∧
      ∫ w, weakBckwdsDevDist X (X.time - τ) c w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x (X.time - τ)) ≤ C₀) →
    ∀ z : X.data.M, weakBckwdsDevDist X X.time x z < 2 * ϱ →
      riemannianEDistOf (X.data.S.base.metric (X.time - 121)) c z < ENNReal.ofReal (r / 2)

/-! ## (PW-S) over the children -/

/-- **(PW-S) over (S1) and (S3).** Pseudolocality (`a = 1`, constants `δₚ, e`) at each
`z ∈ B_{Tᵢ}(x'ᵢ, 2ϱ)` from the base slice `Tᵢ - 121` with radius `11/e`; the initial
geometry at `z` is inherited from the flat ball of radius `r = max r₁ (22/e)` about `cᵢ`
since `d_{Tᵢ - 121}(cᵢ, z) < r/2` (S3). On `[Tᵢ - 101, Tᵢ]`, `|Rm| ≤ 1/20 + 1/121 ≤ 1`. -/
theorem weakBckwdsDevNoExpansionCurvPastWideSlab_of_children
    (hS1 : WeakBckwdsDevNoExpansionWideSlabFlatCentreStatement.{u} E)
    (hS3 : WeakBckwdsDevWideSlabCaptureStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  obtain ⟨δp, hδp, e, he, -, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end (E := E) hdim h2n
      (a := 1) one_pos
  obtain ⟨δ₀, hδ₀, hcap⟩ := hS3 n hdim h2n
  obtain ⟨C₀, hC₀⟩ := hS1 n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨r₁, hr₁⟩ := hcap C₀ ϱ
  set rp : ℝ := 11 / e with hrp_def
  have hrp : 0 < rp := by positivity
  have herp : e * rp = 11 := by rw [hrp_def]; field_simp
  set r : ℝ := max r₁ (2 * rp) with hr_def
  have hr : 0 < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hrpr : rp ≤ r / 2 := by linarith [le_max_right r₁ (2 * rp)]
  set δ : ℝ := min δp δ₀ with hδ_def
  have hδ : 0 < δ := lt_min hδp hδ₀
  obtain ⟨A₀, hA₀⟩ := hC₀ δ hδ r hr
  refine ⟨A₀, fun A hA R x' hx' => ?_⟩
  obtain ⟨c, hc⟩ := hA₀ A hA R x' hx'
  refine ⟨1, ?_⟩
  have hDt : Tendsto (fun k => D (L.subsequence k)) atTop atTop :=
    hrows.window_tendsto.comp L.strictMono.tendsto_atTop
  filter_upwards [hc, hDt.eventually_ge_atTop 130] with k hk hDk s hs z hz
  have hks := hrows.kernel_start (L.subsequence k)
  -- (S3): `z` lies in the half ball about the centre at the slice `T - 121`
  have hzc := hr₁ r (le_max_left _ _) (X (L.subsequence k)) (x' (L.subsequence k))
    (c (L.subsequence k)) (by linarith) (hrows.regular (L.subsequence k))
    (fun τ hτ => ⟨initialGeometry_of_ball_subset (hk τ hτ).1 hr le_rfl (min_le_right _ _)
      subset_rfl, (hk τ hτ).2⟩) z hz
  -- the initial geometry at `z`, radius `11/e`, slice `T - 121`
  have h121 : (121 : ℝ) ∈ Icc (120 : ℝ) 130 := ⟨by norm_num, by norm_num⟩
  have hIGz : RicciFlow.Pseudolocality.InitialGeometry
      (modelChangedMetric ((X (L.subsequence k)).data.S.base.metric
        ((X (L.subsequence k)).time - 121)))
      (z : ModelChanged E (X (L.subsequence k)).data.M) rp δp := by
    refine initialGeometry_of_ball_subset (hk 121 h121).1 hrp (by linarith) (min_le_left _ _) ?_
    intro w hw
    have hw' : riemannianEDistOf ((X (L.subsequence k)).data.S.base.metric
        ((X (L.subsequence k)).time - 121)) z w < ENNReal.ofReal rp :=
      lt_of_eq_of_lt (modelChangedMetric_edist _ _ _).symm hw
    refine lt_of_eq_of_lt (modelChangedMetric_edist _ _ _) ?_
    calc _ ≤ riemannianEDistOf ((X (L.subsequence k)).data.S.base.metric
            ((X (L.subsequence k)).time - 121)) (c (L.subsequence k)) z +
          riemannianEDistOf ((X (L.subsequence k)).data.S.base.metric
            ((X (L.subsequence k)).time - 121)) z w :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal rp :=
          ENNReal.add_lt_add hzc hw'
      _ = ENNReal.ofReal (r / 2 + rp) := (ENNReal.ofReal_add (by linarith) hrp.le).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
  -- pseudolocality from the slice `T - 121`
  have he2 : (e * rp) ^ 2 = 121 := by rw [herp]; norm_num
  have hreg : Icc ((X (L.subsequence k)).time - 121)
      ((X (L.subsequence k)).time - 121 + (e * rp) ^ 2) ⊆
        (X (L.subsequence k)).domain.regular := by
    refine (Icc_subset_Icc ?_ ?_).trans (hrows.regular (L.subsequence k))
    · linarith
    · rw [he2]; linarith
  have hb := hrow (X (L.subsequence k)) ((X (L.subsequence k)).time - 121) rp hrp hreg z hIGz
    (s - ((X (L.subsequence k)).time - 121))
    ⟨by linarith [hs.1], by rw [he2]; linarith [hs.2]⟩
  rw [show (X (L.subsequence k)).time - 121 + (s - ((X (L.subsequence k)).time - 121)) = s by
    ring, he2] at hb
  have hinv : 1 / (s - ((X (L.subsequence k)).time - 121)) ≤ 1 / 20 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [hs.1])
  have hcn : weakBckwdsDevRmNorm (X (L.subsequence k)) s z =
      RicciFlow.Pseudolocality.curvatureNorm ((X (L.subsequence k)).data.S.base.metric s) z := by
    simp only [weakBckwdsDevRmNorm, RicciFlow.Pseudolocality.curvatureNorm,
      SolutionFamily.rm04, metricRm04_apply]
  rw [hcn]
  linarith

end RicciFlow.Bamler.Structure
