/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarRowProof

/-! # The far potential lower bound over a concentration and a Gaussian child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7240–7288. The frozen target is `WeakBckwdsDevNoExpansionFarPotentialLowerStatement`
(`WeakBckwdsDevNoExpansionFarRowProof.lean`): there are `C` and `κ > 0` such that for `A ≥ C`
and far points `x'ᵢ`, eventually along `L`'s indices
`κ (A - C)² - C ≤ 4τᵢ (fᵢ(x'ᵢ, tᵢ) - Wᵢ)`.

**Paper check.** True as stated. Static flat rows: `4τ (f - W) = |x' - x|²` and `|x' - x| ≥ A`.
In general, `x'ᵢ` read at the slice `tᵢ` is within `C₁` of its own kernel `ν_{x'ᵢ,Tᵢ; tᵢ}` in
`W₁` (`C₁` fixed before `A`: lines 7284–7285), the pole kernel `ν_{xᵢ,Tᵢ; tᵢ}` is within
`√(2Hₙ)` of an `Hₙ`-centre `cᵢ`, so `d_{tᵢ}(x'ᵢ, cᵢ) ≥ A - C₁ - √(2Hₙ)`; the Gaussian upper
bound at the centre turns this into the quadratic potential bound.

**The children.**

* `WeakBckwdsDevNoExpansionFarKernelConcentrationStatement`: for `A ≥ A₀` and far points,
  `∫ h dν_{x'ᵢ,Tᵢ; tᵢ} ≤ h(x'ᵢ) + C₁` for every `1`-Lipschitz `h` of `d_{tᵢ}`, eventually along
  `L`'s indices; `C₁` before `A`.
* `WeakBckwdsDevRowGaussianCentreStatement`: a row-level statement, no `L` and no far points:
  eventually every row has a point `cᵢ` with `h(cᵢ) ≤ ∫ h dν_{xᵢ,Tᵢ; tᵢ} + C₂` for every
  `1`-Lipschitz `h` and `d_{tᵢ}(w, cᵢ)² / C₂ - C₂ ≤ 4τᵢ (fᵢ(w, tᵢ) - Wᵢ)` for every `w`.

`weakBckwdsDevNoExpansionFarPotentialLower_of_children` is the algebra, with
`C = max (max A₀ (C₁ + C₂)) C₂` and `κ = 1 / C₂`: the far witness `h` gives
`A ≤ h(x') - h(c) + C₁ + C₂ ≤ d_{tᵢ}(x', c) + C₁ + C₂`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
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

/-- **The far points sit near their own kernels at the slice** (Bamler III, lines 7280–7285).
For a row-maximal cone limit `L` there are `A₀` and `C₁` such that for `A ≥ A₀`, `R` and far
points `x'ᵢ` as in child (1) of the development, eventually along `L`'s indices
`∫ h dν_{x'ᵢ,Tᵢ; tᵢ} ≤ h(x'ᵢ) + C₁` for every `h` that is `1`-Lipschitz for `d_{tᵢ}`, i.e.
`d_{W₁}^{tᵢ}(δ_{x'ᵢ}, ν_{x'ᵢ,Tᵢ; tᵢ}) ≤ C₁`. `C₁` does not depend on `A` or `R`.

*Why true (route, the source's).* Fix `A'` (line 7279, before `A`). For `A ≥ A(A')` the source
finds `z'ᵢ` with `|Rm| ≤ ε'ᵢ` on `P(z'ᵢ, tᵢ; A'/2, |tᵢ - Tᵢ|)`,
`ν_{x'ᵢ; tᵢ}(B(z'ᵢ, tᵢ, A'/4)) ≥ 0.8` (line 7284) and `(x'ᵢ, Tᵢ) ∈ P(z'ᵢ, tᵢ; A'/2, |tᵢ - Tᵢ|)`,
so `d_{tᵢ}(z'ᵢ, x'ᵢ) ≤ A'/2` (line 7285). With an `Hₙ`-centre `c'ᵢ` of `ν_{x'ᵢ; tᵢ}`, Chebyshev
gives mass `≥ 3/4` in `B(c'ᵢ, 2√(2Hₙ))`, so `d(c'ᵢ, z'ᵢ) ≤ A'/4 + 2√(2Hₙ)`, and
`d_{W₁}(δ_{x'ᵢ}, ν_{x'ᵢ; tᵢ}) ≤ (3/4) A' + 3√(2Hₙ) =: C₁`. Equivalently, a curvature bound
`|Rm| ≤ 1` on `B_{Tᵢ}(x'ᵢ, ϱ) × [tᵢ, Tᵢ]` with `ϱ` fixed gives `C₁ = C(n, ϱ)` by
`kernel_worldline_wasserstein_le_on` (the (LR-W) route). This is the same early-slice input as
`WeakBckwdsDevNoExpansionCurvBallSliceChartStatement`; it does not use `CurvBall`.

*Refute notes.* Static flat rows: `∫ |x' - w| dν_{x'} ≤ √(2nτ)`. Without the far hypotheses it
fails at fixed `C₁` (a row point in a high-curvature region at `Tᵢ` need not be near its kernel
at `tᵢ`); the far points are where the source proves flatness. *Estimate.* 300–400 lines over
the source's `z'ᵢ` construction (split into the flat ball and the `P*`-containment). -/
def WeakBckwdsDevNoExpansionFarKernelConcentrationStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ C₁ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∀ h : (X (L.subsequence i)).data.M → ℝ,
      (∀ a b, |h a - h b| ≤
        weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) a b) →
      ∫ z, h z ∂(conjugateKernelMeasure (X (L.subsequence i)).data.S.base.metric
          (X (L.subsequence i)).kernel (X (L.subsequence i)).time (x' (L.subsequence i))
          (t (L.subsequence i))) ≤ h (x' (L.subsequence i)) + C₁

/-- **The Gaussian upper bound at a centre of the pole kernel, on the rows** (Bamler I,
arXiv:2008.07093v3, `Thm_HK_pointwise_Gaussian` and `Prop_Var_location`; Bamler III lines
7249–7251 use the variance bound `Var ≤ Hₙ |t*|`). For rows with (i)–(v) and slices of age
`τᵢ = Tᵢ - tᵢ ∈ [1, 2]` there is `C₂ > 0` such that eventually every row has a point `cᵢ`
with `h(cᵢ) ≤ ∫ h dν_{xᵢ,Tᵢ; tᵢ} + C₂` for every `1`-Lipschitz `h` of `d_{tᵢ}`, and
`d_{tᵢ}(w, cᵢ)² / C₂ - C₂ ≤ 4τᵢ (fᵢ(w, tᵢ) - Wᵢ)` for every `w`, with `fᵢ` the potential of
`ν_{xᵢ,Tᵢ}` and `Wᵢ = 𝒩_{xᵢ,Tᵢ}(1)`.

*Why true (route).* Take `cᵢ` an `Hₙ`-centre of `(xᵢ, Tᵢ)` at `tᵢ` (`IsHnCenter`):
`|h(cᵢ) - ∫ h dν| ≤ ∫ d_{tᵢ}(cᵢ, ·) dν ≤ √(Hₙ τᵢ) ≤ √(2Hₙ)`. The rows are closed and regular on
`[Tᵢ - Dᵢ, Tᵢ]`, `Dᵢ → ∞`, so eventually `R ≥ -1` on `[tᵢ, Tᵢ]` (maximum principle,
`R ≥ -n / (2(s - Tᵢ + Dᵢ))`). `kernel_gaussian_bounds_of_scalar_lower_slab` with `ε = 1` and
`Rmin = -1` gives `K ≤ G τᵢ^{-n/2} e^{-𝒩(τᵢ)} e^{-d²/(9τᵢ)}`, `G = G(n)` for `τᵢ ∈ [1, 2]`, so
`fᵢ(w) ≥ 𝒩(τᵢ) + d²/(9τᵢ) - log G - (n/2) log 4π`; with `𝒩(τᵢ) ≥ 𝒩(1) - C(n)` for `τᵢ ∈ [1, 2]`
under `R ≥ -1`, `4τᵢ (fᵢ - Wᵢ) ≥ (4/9) d² - C(n)`. `C₂ = max (9/4) (max C(n) √(2Hₙ))`.

*Refute notes.* Static flat `ℝⁿ`: `c = x`, `4τ (f - W) = |w - x|²`, `C₂ = √(2nτ)` suffices for
the centre clause. No far point and no limit enter; only (i) (`Dᵢ → ∞`) is used, for the
scalar lower bound. *Estimate.* 150–250 lines over the proved Gaussian and variance lemmas. -/
def WeakBckwdsDevRowGaussianCentreStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ i in atTop, ∃ c : (X i).data.M,
    (∀ h : (X i).data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist (X i) (t i) a b) →
      h c ≤ ∫ z, h z ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (X i).time (X i).data.basepoint (t i)) + C₂) ∧
    ∀ w : (X i).data.M,
      weakBckwdsDevDist (X i) (t i) w c ^ 2 / C₂ - C₂ ≤
        4 * ((X i).time - t i) *
          (kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
            (X i).data.basepoint w - (X i).entropy)

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionFarPotentialLowerStatement` over the concentration and Gaussian
children.** With `A₀, C₁` from the concentration child and `C₂` from the Gaussian child, take
`C = max (max A₀ (C₁ + C₂)) C₂` and `κ = 1 / C₂`. The far witness `h` gives
`A ≤ ∫ h dν_{x'} - ∫ h dν_x ≤ (h(x') + C₁) - (h(c) - C₂) ≤ d(x', c) + C₁ + C₂`, so
`0 ≤ A - C ≤ d(x', c)` and `κ (A - C)² - C ≤ d²/C₂ - C₂ ≤ 4τ (f(x') - W)`. -/
theorem weakBckwdsDevNoExpansionFarPotentialLower_of_children
    (hconc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E)
    (hgauss : WeakBckwdsDevRowGaussianCentreStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarPotentialLowerStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, C₁, hC⟩ := hconc n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₂, hC₂, hG⟩ := hgauss n hdim h2n Y X D ε y U ψ hrows t ht
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  refine ⟨max (max A₀ (C₁ + C₂)) C₂, 1 / C₂, one_div_pos.mpr hC₂, fun A hA R x' hx' => ?_⟩
  have hA₀ : A₀ ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hA₁ : C₁ + C₂ ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hCC₂ : C₂ ≤ max (max A₀ (C₁ + C₂)) C₂ := le_max_right _ _
  have hCC₁ : C₁ + C₂ ≤ max (max A₀ (C₁ + C₂)) C₂ :=
    (le_max_right _ _).trans (le_max_left _ _)
  filter_upwards [hC A hA₀ R x' hx', hσ.eventually hx', hσ.eventually hG] with i hi hfar hgi
  obtain ⟨-, ⟨h, hLip, hAh⟩, -⟩ := hfar
  obtain ⟨c, hc, hpot⟩ := hgi
  have h1 := hi h hLip
  have h2 := hc h hLip
  have h3 := le_abs_self (h (x' (L.subsequence i)) - h c)
  have h4 := hLip (x' (L.subsequence i)) c
  have h5 := hpot (x' (L.subsequence i))
  set C := max (max A₀ (C₁ + C₂)) C₂ with hCdef
  set d := weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i))
    (x' (L.subsequence i)) c with hd
  have hAd : A - C ≤ d := by linarith
  have h0 : 0 ≤ A - C := by linarith
  have hsq : (A - C) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ h0 hAd 2
  have hκ : 1 / C₂ * (A - C) ^ 2 ≤ d ^ 2 / C₂ := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsq hC₂.le
  linarith

end RicciFlow.Bamler.Structure
