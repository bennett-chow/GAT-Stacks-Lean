/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabFinalWindowFill

/-! # Child (a2) of `Cl_x_pp_no_expansion`: pseudolocality over the initial geometry

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7280–7288; Perelman, pseudolocality (§10 of arXiv:math/0211159).

The target is `WeakBckwdsDevNoExpansionCurvBallStatement`
(`WeakBckwdsDevNoExpansionCurvSplit.lean`). It is closed here over one child posed in its
context, by the pattern of `weakBckwdsDevFinalWindowCurvBound_of_initialGeometry`:

* **Child (a2-IG)** `WeakBckwdsDevNoExpansionCurvBallInitialGeometryStatement`: for every
  `δ > 0` there is `A₀` such that for `A ≥ A₀` and far points `x'ᵢ` there is `r₀ > 0` such that,
  for `r ∈ (0, r₀]` and every past slice `Tᵢ + t₂`, `t₂ ∈ (-1, 0)`, some `ρ > 0` has: eventually
  along `L`'s indices, the time-`(Tᵢ + t₂)` ball of radius `r` about every point `q` with
  `d_{g(σ)}(z, q) ≤ ρ`, `d_{Tᵢ}(x'ᵢ, z) < 10`, `σ ∈ [Tᵢ + t₂/2, Tᵢ]`, is `δ`-almost Euclidean
  with scalar curvature `≥ -1/r²`.

`weakBckwdsDevNoExpansionCurvBall_of_initialGeometry` takes the pseudolocality constants
`δ, e` for `a = 1` first, then `A₀` from (a2-IG) at that `δ`, `r = min r₀ (1/2)`, the base
slice `Tᵢ - (e r)²`, `τ = (e r)²/2` and `K = 3/(e r)²`.

**Refute notes.** Not refuted. Static flat rows satisfy (a2-IG) for `r` below the
injectivity radius, and the target for any `K > 0`. At fixed `A` pseudolocality gives only
`|Rm| ≤ a/t + (e r)⁻²`; for the *bound* `K` of the target that suffices (smallness is the job
of (a1) and Shi), so the parent needs no Shi step. The ball clause (`d_{g(σ)}(z, q) ≤ ρ`) is
handled pointwise: pseudolocality is applied at the centre `q` itself, so no distance
comparison between `g(σ)` and the base slice is needed in the adapter; it is all in (a2-IG).

**What (a2-IG) needs (not an adapter).** The initial geometry about the far points is the
same new mathematics as the capture in (a1) and child (b): the source puts a limit point
`z'∞`, at `W₁`-distance `≳ A` from `ν_{x∞}`, at distance `≳ A` from the cone's axis, so its
large balls are Euclidean in the static limit, and the rows' points about `x'ᵢ` lie in the
`P*`-neighbourhood of the approximations of `z'∞`. `L` alone (time window `[-η, η]` about
`tᵢ`) does not reach the slice `Tᵢ + t₂`, and the capture child (b) of the parent itself uses
(a)'s curvature bound, so (a2-IG) cannot be fed from (b) without a cycle.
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
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

/-- **Child (a2-IG): almost-Euclidean balls about the far points on past slices**
(Bamler III, lines 7270–7288). For a row-maximal cone limit `L` and every `δ > 0` there is
`A₀` such that for `A ≥ A₀` and far points `x'ᵢ` there is `r₀ > 0` such that for every
`r ∈ (0, r₀]` and `t₂ ∈ (-1, 0)` some `ρ > 0` has: eventually along `L`'s indices, for
`d_{Tᵢ}(x'ᵢ, z) < 10`, `σ ∈ [Tᵢ + t₂/2, Tᵢ]` and `d_{g(σ)}(z, q) ≤ ρ`, the time-`(Tᵢ + t₂)`
ball of radius `r` about `q` is `δ`-almost Euclidean with scalar curvature `≥ -1/r²`.

*Why true (route).* The source's flat ball: `z'∞` with `d_{W₁}(ν_{x∞; t*}, ·) ≥ A/2` and
bounded coordinates lies at distance `≳ A` from the axis of the cone, so for `A ≥ A₀(n, Y)`
its ball of radius `A'` is Euclidean and relatively compact in the regular part, and by
staticity so are its translates to the slice `t* + t₂ + (Tᵢ - tᵢ)`; smooth convergence on
that compact set (the `𝔽`-limit of (a1)) makes the row balls of radius `r ≤ r₀` about its
images `δ`-almost Euclidean (`exists_isoperimetric_chart_error`, as in
`chartsInitialGeometryGen`), and the `P*`-neighbourhood containment of the source puts the
points `q` (within `10 + ρ` of `x'ᵢ` at the times `≥ Tᵢ + t₂/2`) in that region.

*Refute note.* `δ` comes first (it is the universal pseudolocality constant); `r₀` after `x'`;
`ρ` after `t₂`. Static flat rows: exact Euclidean balls for `r` below the injectivity radius.
*Estimate.* The capture of (a1) at one slice plus a chart-to-isoperimetry transfer; share it
with (a1) and child (b) rather than proving it separately. -/
def WeakBckwdsDevNoExpansionCurvBallInitialGeometryStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ δ : ℝ, 0 < δ →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ t₂ ∈ Ioo (-1 : ℝ) 0,
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < 10 →
        ∀ σ ∈ Icc ((X (L.subsequence i)).time + t₂ / 2) (X (L.subsequence i)).time,
        ∀ q : (X (L.subsequence i)).data.M,
          riemannianEDistOf ((X (L.subsequence i)).data.S.base.metric σ) z q ≤
            ENNReal.ofReal ρ →
          RicciFlow.Pseudolocality.InitialGeometry
            (modelChangedMetric ((X (L.subsequence i)).data.S.base.metric
              ((X (L.subsequence i)).time + t₂)))
            (q : ModelChanged E (X (L.subsequence i)).data.M) r δ

/-! ## The target over the child -/

/-- **`WeakBckwdsDevNoExpansionCurvBallStatement` over (a2-IG).** Pseudolocality up to the
final time (`centre_curvature_le_of_initialGeometry_end`, `a = 1`) at the base slice
`Tᵢ - (e r)²`, `r = min r₀ (1/2)`, applied at each centre `q`: on `[Tᵢ - (e r)²/2, Tᵢ]`,
`|Rm|(q, ·) ≤ 2/(e r)² + 1/(e r)²`. The rows are regular on `[Tᵢ - (e r)², Tᵢ]` once
`Dᵢ ≥ 1`. -/
theorem weakBckwdsDevNoExpansionCurvBall_of_initialGeometry
    (hIG : WeakBckwdsDevNoExpansionCurvBallInitialGeometryStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨δ, hδ, e, he, he1, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end (E := E) hdim h2n
      (a := 1) one_pos
  obtain ⟨A₀, hA₀⟩ := hIG n hdim h2n Y X D ε y U ψ hrows t ht L hL δ hδ
  refine ⟨A₀, fun A hA R x' hx' => ?_⟩
  obtain ⟨r₀, hr₀, hIGr⟩ := hA₀ A hA R x' hx'
  set r : ℝ := min r₀ (1 / 2) with hr_def
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have her0 : 0 < e * r := mul_pos he hr
  have her : e * r ≤ 1 / 2 := by nlinarith
  have hτ : 0 < (e * r) ^ 2 := by positivity
  have hτ1 : (e * r) ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨ρ, hρ, hev⟩ := hIGr r ⟨hr, min_le_left _ _⟩ (-(e * r) ^ 2)
    ⟨by linarith, by linarith⟩
  have hDt : Tendsto (fun i => D (L.subsequence i)) atTop atTop :=
    hrows.window_tendsto.comp L.strictMono.tendsto_atTop
  refine ⟨(e * r) ^ 2 / 2, ⟨by positivity, by linarith⟩, ρ, hρ, 3 / (e * r) ^ 2,
    by positivity, ?_⟩
  filter_upwards [hev, hDt.eventually_ge_atTop 1] with i hi hDi z hz σ hσ q hq s hs
  have hσ' : σ ∈ Icc ((X (L.subsequence i)).time + -(e * r) ^ 2 / 2)
      (X (L.subsequence i)).time := ⟨by linarith [hσ.1], hσ.2⟩
  have hreg : Icc ((X (L.subsequence i)).time + -(e * r) ^ 2)
      ((X (L.subsequence i)).time + -(e * r) ^ 2 + (e * r) ^ 2) ⊆
        (X (L.subsequence i)).domain.regular := by
    refine (Icc_subset_Icc ?_ ?_).trans (hrows.regular (L.subsequence i))
    · linarith [hrows.kernel_start (L.subsequence i)]
    · linarith
  have hb := hrow (X (L.subsequence i)) ((X (L.subsequence i)).time + -(e * r) ^ 2) r hr
    hreg q (hi z hz σ hσ' q hq) (s - ((X (L.subsequence i)).time + -(e * r) ^ 2))
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [show (X (L.subsequence i)).time + -(e * r) ^ 2 +
      (s - ((X (L.subsequence i)).time + -(e * r) ^ 2)) = s by ring] at hb
  have hinv : 1 / (s - ((X (L.subsequence i)).time + -(e * r) ^ 2)) ≤
      1 / ((e * r) ^ 2 / 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [hs.1])
  have h2 : 1 / ((e * r) ^ 2 / 2) + 1 / (e * r) ^ 2 = 3 / (e * r) ^ 2 := by
    field_simp
    norm_num
  have hcn : weakBckwdsDevRmNorm (X (L.subsequence i)) s q =
      RicciFlow.Pseudolocality.curvatureNorm ((X (L.subsequence i)).data.S.base.metric s) q := by
    simp only [weakBckwdsDevRmNorm, RicciFlow.Pseudolocality.curvatureNorm,
      SolutionFamily.rm04, metricRm04_apply]
  rw [hcn]
  linarith

end RicciFlow.Bamler.Structure
