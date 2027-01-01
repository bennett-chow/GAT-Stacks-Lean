/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideSlabSplit
import RicciFlow.Bamler.Variance.Centers

/-! # (S1) of `Cl_x_pp_no_expansion` over `H_n`-centres at the slice `T - 125`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7262–7284; Bamler II (arXiv:2008.07093v3), `Prop_exist_H-center`.

The target is `WeakBckwdsDevNoExpansionWideSlabFlatCentreStatement` (S1,
`WeakBckwdsDevNoExpansionCurvPastWideSlabSplit.lean`). The centres are chosen as
`H_n`-centres `cᵢ` of `ν_{x'ᵢ, Tᵢ; Tᵢ - 125}`, which fixes one point for the whole slab
`τ ∈ [120, 130]` and lets the two conclusions be proved separately:

* **(C1)** `WeakBckwdsDevWideSlabCentreExistsStatement`: `H_n`-centres exist on rows reaching
  back past `T - 126` (Bamler II, `Prop_exist_H-center`);
* **(F)** `WeakBckwdsDevWideSlabCentreFlatStatement`: for `A ≥ A₀(δ, r)` the time-`(Tᵢ - τ)`
  balls of radius `r` about any such centres are `δ`-almost Euclidean, eventually along `L`;
* **(W)** `WeakBckwdsDevWideSlabCentreW1Statement`: a universal `C₀` bounds
  `∫ d_{Tᵢ - τ}(cᵢ, ·) dν_{x'ᵢ, Tᵢ; Tᵢ - τ}` for `τ ∈ [120, 130]`, eventually along `L`.

`weakBckwdsDevNoExpansionWideSlabFlatCentre_of_children` assembles (S1): `cᵢ` is a chosen
centre where one exists (eventually every row, as `Dᵢ → ∞`), and `A₀` is the larger of the
two thresholds.

**Paper check (route of J57).** In the static flat cone limit `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`
(lines 7186–7199) the limit `μ` of `ν_{x'ᵢ}` has a point `z'∞ ∈ ℛ_{t*}` with
`Var(μ_{t*}, δ_{z'∞}) ≤ C` (line 7268) at distance `≳ A` from the axis. Static heat flow
(`Δ d² ≤ 2n`) gives `∫ d²(z'∞(t* - τ'), ·) dμ_{t* - τ'} ≤ C + 2nτ'`, so every `H_n`-centre of
`μ_{-125}` lies within `C(n)` of the worldline of `z'∞`: far from the axis (for (F)), and with
`W₁`-distance `≤ √(125 H_n) + √(10 n)` to `μ_{-τ}`, `τ ∈ [120, 130]` (for (W)). Neither child
uses a `W₁` lower bound at the early slices.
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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

/-- **Child (C1): `H_n`-centres at the slice `T - 125`** (Bamler II, arXiv:2008.07093v3,
`Prop_exist_H-center`). On a closed row whose kernel reaches back past `T - 126` and whose
kernel slab is regular, every conjugate heat kernel `ν_{x, T; T - 125}` has an `H_n`-centre.

*Why true.* `X.isKernel` is an evolving heat kernel on `[kernelStart, T]`, the metric is
smooth on the regular slab and satisfies `∂ₜg = -2 Ric` there; this is the input of the
proved `IsEvolvingHeatKernel.exists_isHnCenter` (`Bamler/Variance/Centers.lean`), used in the
same way by `ClosedUnitRicciSource.exists_isHnCenter_near_potential_sublevel_gen`
(`Prop173FloorSelectionGenStartupKernel.lean`). -/
def WeakBckwdsDevWideSlabCentreExistsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ X : ClosedUnitRicciSource.{u} E, 0 < Module.finrank ℝ E →
    X.kernelStart ≤ X.time - 126 → Icc X.kernelStart X.time ⊆ X.domain.regular →
    ∀ x : X.data.M, ∃ z : X.data.M,
      IsHnCenter X.data.S.base.metric X.kernel x X.time (X.time - 125) z

/-- **Child (F): flat early balls about `H_n`-centres** (Bamler III, lines 7186–7199,
7262–7268). For a row-maximal cone limit `L`, every `δ > 0` and radius `r > 0` there is `A₀`
such that for `A ≥ A₀`, far points `x'ᵢ` (as in (S1)) and `H_n`-centres `cᵢ` of
`ν_{x'ᵢ, Tᵢ; Tᵢ - 125}` (eventually), eventually along `L` and for every `τ ∈ [120, 130]` the
time-`(Tᵢ - τ)` ball of radius `r` about `cᵢ` is `δ`-almost Euclidean with scalar curvature
`≥ -1/r²`.

*Why true.* Along any subsequence pass to a further one with `𝔽`-convergence to the static
flat cone `ℛ` over the whole slab `[-131, -119]` (the window of `L` only covers the slices
`tᵢ`) and `ν_{x'ᵢ} → μ` (line 7244). With `z'∞` as in line 7268, the `H_n`-centres converge
(within the correspondence) to points at distance `≤ √(125 H_n) + √(C + 250 n)` from the
static worldline of `z'∞`, hence at distance `≥ A - C(n, Y)` from the axis; the cone angle is
`≥ 2π e^{-Y}`, so for `A ≥ A₀(n, Y, r)` the `2r`-balls there are Euclidean and relatively
compact in `ℛ`. Smooth convergence on that compact part, uniform in `τ`, gives the almost
Euclidean isoperimetry and scalar curvature `→ 0`. `A₀` is universal, so the sub-subsequence
argument yields `∀ᶠ` along `L`.

*Refute note.* Static flat rows `ℝⁿ`: `cᵢ` lies within `√(125 H_n)` of `x'ᵢ` and all balls
are exactly Euclidean. -/
def WeakBckwdsDevWideSlabCentreFlatStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ c : ∀ i, (X i).data.M,
    (∀ᶠ i in atTop, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time
      ((X i).time - 125) (c i)) →
    ∀ᶠ k in atTop, ∀ τ ∈ Icc (120 : ℝ) 130,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X (L.subsequence k)).data.S.base.metric
          ((X (L.subsequence k)).time - τ)))
        (c (L.subsequence k) : ModelChanged E (X (L.subsequence k)).data.M) r δ

/-- **Child (W): the `W₁` bound about `H_n`-centres across the slab** (Bamler III, line 7268;
static heat flow). For a row-maximal cone limit `L` there are `C₀` and `A₁` such that for
`A ≥ A₁`, far points `x'ᵢ` (as in (S1)) and `H_n`-centres `cᵢ` of `ν_{x'ᵢ, Tᵢ; Tᵢ - 125}`
(eventually), eventually along `L` and for every `τ ∈ [120, 130]`,
`∫ d_{Tᵢ - τ}(cᵢ, ·) dν_{x'ᵢ, Tᵢ; Tᵢ - τ} ≤ C₀`.

*Why true.* At `τ = 125` this is `√(125 H_n)` on every row (Cauchy–Schwarz on the defining
variance bound). Along a sub-subsequence with `𝔽`-convergence to the static limit
(lines 7186–7199), `W₁` converges within the correspondence, and in the static limit the
conjugate heat flow from `-125` to `-τ` moves `W₁` by at most `√(2n |τ - 125|) ≤ √(10 n)`
(`Δ d² ≤ 2n`, Ricci flat). So `C₀ = √(125 H_n) + √(10 n) + 1` works; `A₁` only places the
centres in the regular part (so the integrands converge), and is universal, so the
sub-subsequence argument yields `∀ᶠ` along `L`.

*Refute note.* Static flat rows `ℝⁿ`: `ν_{x'; T - τ}` is the Gaussian of variance `2nτ`, the
centre lies within `√(125 H_n)` of `x'`, and the integral is `≤ √(125 H_n) + √(260 n)`. -/
def WeakBckwdsDevWideSlabCentreW1Statement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₀ A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ c : ∀ i, (X i).data.M,
    (∀ᶠ i in atTop, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time
      ((X i).time - 125) (c i)) →
    ∀ᶠ k in atTop, ∀ τ ∈ Icc (120 : ℝ) 130,
      ∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - τ)
          (c (L.subsequence k)) w
        ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
          (X (L.subsequence k)).kernel (X (L.subsequence k)).time (x' (L.subsequence k))
          ((X (L.subsequence k)).time - τ)) ≤ C₀

/-! ## (S1) over the children -/

/-- **(S1) over (C1), (F) and (W).** The centres are chosen `H_n`-centres of
`ν_{x'ᵢ, Tᵢ; Tᵢ - 125}` (they exist once `Dᵢ ≥ 126`); `C₀` comes from (W), and `A₀` is the
larger of the thresholds of (F) and (W). -/
theorem weakBckwdsDevNoExpansionWideSlabFlatCentre_of_children
    (hC : WeakBckwdsDevWideSlabCentreExistsStatement.{u} E)
    (hF : WeakBckwdsDevWideSlabCentreFlatStatement.{u} E)
    (hW : WeakBckwdsDevWideSlabCentreW1Statement.{u} E) :
    WeakBckwdsDevNoExpansionWideSlabFlatCentreStatement.{u} E := by
  classical
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₀, A₁, hW'⟩ := hW n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨C₀, fun δ hδ r hr => ?_⟩
  obtain ⟨A₀, hA₀⟩ := hF n hdim h2n Y X D ε y U ψ hrows t ht L hL δ hδ r hr
  refine ⟨max A₀ A₁, fun A hA R x' hx' => ?_⟩
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  let c : ∀ i, (X i).data.M := fun i =>
    if h : ∃ z, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time
      ((X i).time - 125) z then h.choose else x' i
  have hcen : ∀ᶠ i in atTop, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i)
      (X i).time ((X i).time - 125) (c i) := by
    filter_upwards [hrows.window_tendsto.eventually_ge_atTop 126] with i hi
    have hex := hC (X i) hn (by linarith [hrows.kernel_start i]) (hrows.regular i) (x' i)
    rw [show c i = hex.choose from dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨c, ?_⟩
  filter_upwards [hA₀ A (le_of_max_le_left hA) R x' hx' c hcen,
    hW' A (le_of_max_le_right hA) R x' hx' c hcen] with k h1 h2 τ hτ
  exact ⟨h1 τ hτ, h2 τ hτ⟩

end RicciFlow.Bamler.Structure
