/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreW1Proof

/-! # (W-D) `WeakBckwdsDevWideSlabCentreDriftStatement` over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, line 7268;
Bamler HK (arXiv:2008.07093v3), `Prop_Var_location_Ric_bound`, `Cor_P_sub_Pvar`.

Target: `WeakBckwdsDevWideSlabCentreDriftStatement` (`WeakBckwdsDevWideSlabCentreW1Proof.lean`).
It is closed here (`weakBckwdsDevWideSlabCentreDrift_of_children`) over

* **(D-K)** `WeakBckwdsDevWideSlabCentreCurvStatement`: limit level, `|Rm| ≤ 1` on the moving
  balls `B_s(cᵢ, r)` for every `s ∈ [Tᵢ - 130, Tᵢ - 120]`, eventually along `L`, for `A ≥ A₀(r)`;
* **(D-R)** `WeakBckwdsDevWideSlabRowDriftStatement`: row level, no limit: on one closed row with
  `|Rm| ≤ 1` on `B_s(c, R₀)` for `s ∈ [T - 130, T - 120]` and `c` an `H_n`-centre of
  `ν_{x, T; T - 125}`, every `H_n`-centre `z` of `ν_{x, T; T - τ}`, `τ ∈ [120, 130]`, has
  `d_{T - τ}(c, z) ≤ C₁(n)`.

The split separates the geometry (D-K, from the static flat limit) from the heat-kernel
arithmetic (D-R, from the worldline moment bound and `W₁` monotonicity, as in (Cap-L)).

**Why (D-K) is not discharged by (F) + (Cap-P).** (F) at `τ = 130` with (Cap-P) gives `|Rm| ≤ 1`
on `B_s(c, e r)` only for `s ∈ [T - 124, T]`; pseudolocality from the slice `T - 130` gives no
curvature bound near `s = T - 130`, and (F) supplies no earlier initial slice. (D-R) needs
curvature on `[T - 130, T - 125]` (worldline of `(c, T - 125)` back to `T - τ`, `τ > 125`) and on
`[T - 130, T - 120]` (location of `(z, T - τ)`, `τ < 125`), so the early part comes from the
static limit, exactly as in the why-true of (F).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (D-K): curvature on moving balls about the centres over the whole slab**
(Bamler III, lines 7186–7199, 7262–7268). For a row-maximal cone limit `L` and every `r > 0`
there is `A₀` such that for `A ≥ A₀`, far points `x'ᵢ` (as in (S1)) and `H_n`-centres `cᵢ` of
`ν_{x'ᵢ, Tᵢ; Tᵢ - 125}` (eventually), eventually along `L`, `|Rm| ≤ 1` on `B_s(cᵢ, r)` for every
`s ∈ [Tᵢ - 130, Tᵢ - 120]`.

*Why true.* As for (F): along any subsequence pass to a further one with `𝔽`-convergence to the
static flat cone `ℛ` over the slab `[-131, -119]` and `ν_{x'ᵢ} → μ` (line 7244). The `H_n`-centres
converge within the correspondence to points at distance `≤ √(125 H_n) + √(C + 250 n)` from the
static worldline of `z'∞` (line 7268), hence at distance `≥ A - C(n, Y)` from the axis; for
`A ≥ A₀(n, Y, r)` the closed `2r`-tube about that worldline over `[-130, -120]` is a compact
subset of the flat regular part. Local smooth convergence there (Bamler II, Thm 9.31) gives
`|Rm| → 0` uniformly on it, and the moving balls `B_s(cᵢ, r)` lie in its image eventually. `A₀`
is universal, so the sub-subsequence argument yields `∀ᶠ` along `L`.

*Partial discharge.* For `s ∈ [Tᵢ - 124, Tᵢ - 120]` this follows from (F) at `τ = 130`
(`δ = δ₀`, radius `r₁` with `(e r₁)² ≥ 130`, `e r₁ ≥ r`) and (Cap-P)
`weakBckwdsDevWideSlabCapturePseudo`; the slices `[Tᵢ - 130, Tᵢ - 124)` need the static limit.

*Refute note.* Static flat rows `ℝⁿ`: `Rm ≡ 0`. -/
def WeakBckwdsDevWideSlabCentreCurvStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ r : ℝ, 0 < r →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ c : ∀ i, (X i).data.M,
    (∀ᶠ i in atTop, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time
      ((X i).time - 125) (c i)) →
    ∀ᶠ k in atTop,
      ∀ s ∈ Icc ((X (L.subsequence k)).time - 130) ((X (L.subsequence k)).time - 120),
      ∀ w : (X (L.subsequence k)).data.M,
        riemannianEDistOf ((X (L.subsequence k)).data.S.base.metric s) (c (L.subsequence k)) w <
          ENNReal.ofReal r →
        RicciFlow.Pseudolocality.curvatureNorm ((X (L.subsequence k)).data.S.base.metric s) w ≤ 1

variable (E) in
/-- **Child (D-R): drift of `H_n`-centres on one row under a curvature bound about the centre**
(Bamler HK, `Prop_Var_location_Ric_bound`, `Cor_P_sub_Pvar`(b); `W₁` monotonicity). There are
`C₁, R₀ > 0` depending on `n` only such that for every closed row whose regular kernel slab
reaches back to `T - 130`, and points `x, c`: if `|Rm| ≤ 1` on `B_s(c, R₀)` for every
`s ∈ [T - 130, T - 120]` and `c` is an `H_n`-centre of `ν_{x, T; T - 125}`, then for every
`τ ∈ [120, 130]` and every `H_n`-centre `z` of `ν_{x, T; T - τ}`, `d_{T - τ}(c, z) ≤ C₁`.

*Why true.* Write `s = T - τ`, `W₁^s` for `W₁` with respect to `g_s`. Each `H_n`-centre has
`W₁` distance `≤ √(130 H_n)` to its measure. With `q = e^{-10 K}` (`K` of (Cap-D)) and
`R₀ ≥ 2 · 12 / q² + 1`, (Cap-D) gives `|Rm| ≤ 1`, hence `|Ric| ≤ n²`, on the conventional cylinders
`B_{t}(c, 12) × [T - 130, t]`, `t ∈ [T - 130, T - 120]`, and
`kernel_worldline_moment_le_on_subinterval` bounds `W₁^{s'}(ν_{c, t; s'}, δ_c) ≤ L(n)` for
`s' ∈ [T - 130, t]`.
(i) `τ ≥ 125`: by `W₁` monotonicity of the conjugate flow from `T - 125` to `s`,
`W₁^s(ν_{c, T-125; s}, ν_{x, T; s}) ≤ W₁^{T-125}(δ_c, ν_{x, T; T-125}) ≤ √(125 H_n)`, so
`d_s(c, z) ≤ L + √(125 H_n) + √(130 H_n)`.
(ii) `τ < 125`: by monotonicity from `T - 125` and from `s` down to `T - 130`,
`W₁^{T-130}(δ_c, ν_{z, s; T-130}) ≤ L + √(125 H_n) + √(130 H_n) =: C₀`; the reverse
transport/ordinary comparison (`ordinary_transport_neighborhoods_of_continuous_threshold`, as in
`weakBckwdsDevWideSlabCentreLocate`, base `(c, s)`, `T⁻ = s - (T - 130) ∈ [5, 10]`) gives
`d_s(c, z) < A'(n, C₀)`. Take `C₁` the larger bound.

*Refute note.* Static flat `ℝⁿ`: `c` and `z` lie within `√(125 H_n)` and `√(130 H_n)` of `x`. -/
def WeakBckwdsDevWideSlabRowDriftStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∃ C₁ R₀ : ℝ, 0 < R₀ ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (x c : X.data.M),
    X.kernelStart ≤ X.time - 130 → Icc X.kernelStart X.time ⊆ X.domain.regular →
    (∀ s ∈ Icc (X.time - 130) (X.time - 120), ∀ w : X.data.M,
      riemannianEDistOf (X.data.S.base.metric s) c w < ENNReal.ofReal R₀ →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s) w ≤ 1) →
    IsHnCenter X.data.S.base.metric X.kernel x X.time (X.time - 125) c →
    ∀ τ ∈ Icc (120 : ℝ) 130, ∀ z : X.data.M,
      IsHnCenter X.data.S.base.metric X.kernel x X.time (X.time - τ) z →
      weakBckwdsDevDist X (X.time - τ) c z ≤ C₁

/-! ## (W-D) over the children -/

/-- **(W-D) over (D-K) and (D-R).** `C₁, R₀` from (D-R); `A₁` is the threshold of (D-K) at radius
`R₀`; the rows of `L` reach back to `T - 130` once `Dᵢ ≥ 130`. -/
theorem weakBckwdsDevWideSlabCentreDrift_of_children
    (hK : WeakBckwdsDevWideSlabCentreCurvStatement.{u} E)
    (hR : WeakBckwdsDevWideSlabRowDriftStatement.{u} E) :
    WeakBckwdsDevWideSlabCentreDriftStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₁, R₀, hR₀, hRow⟩ := hR n hdim h2n
  obtain ⟨A₀, hA₀⟩ := hK n hdim h2n Y X D ε y U ψ hrows t ht L hL R₀ hR₀
  refine ⟨C₁, A₀, fun A hA R x' hx' c hc => ?_⟩
  filter_upwards [hA₀ A hA R x' hx' c hc, L.strictMono.tendsto_atTop.eventually hc,
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 130)]
    with k hcurv hck hwin τ hτ z hz
  exact hRow (X (L.subsequence k)) (x' (L.subsequence k)) (c (L.subsequence k))
    (by linarith [hrows.kernel_start (L.subsequence k)]) (hrows.regular (L.subsequence k))
    hcurv hck τ hτ z hz

end RicciFlow.Bamler.Structure
