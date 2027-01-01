/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarLimitProof

/-! # The far row quantity: a split into a potential half and a coordinate half

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7258–7290. The frozen target is `WeakBckwdsDevNoExpansionFarRowStatement`
(`WeakBckwdsDevNoExpansionFarLimitProof.lean`): for `A ≥ A₀` the row quantity
`qᵢ = 4τᵢ (fᵢ(x'ᵢ, tᵢ) - Wᵢ) - Σₐ yᵢₐ(x'ᵢ, tᵢ)²` is eventually `≥ c > 0` along `L`'s indices.

**Paper check.** True as stated. Along every subsequence the source gives a further one with
`qᵢ → r(x''∞)² ≥ (A/2 - C)²`, `C = C(n)`, so `liminf qᵢ ≥ (A/2 - C)²` along all of `L`'s
indices; `c` depends on `A` only. The same bound follows without limits from the two row
estimates below, whose constants are fixed before `A` and `R`.

**Why `L` is not used.** Reducing to limit points of `L` (capture, child (b), then the far
limit, child (d)) is circular: child (d) is proved from this node. A row-level route avoids `L`:

* `WeakBckwdsDevNoExpansionFarPotentialLowerStatement`: `4τᵢ (fᵢ(x'ᵢ, tᵢ) - Wᵢ)` grows
  quadratically in `A` (Gaussian upper bound at an `Hₙ`-centre, and the far kernel concentrated
  at `x'ᵢ`).
* `WeakBckwdsDevNoExpansionFarCoordBoundStatement`: `Σₐ yᵢₐ(x'ᵢ, tᵢ)² ≤ C₃` with `C₃`
  independent of `A` and `R` (the source's `∫ y² dν_{x'ᵢ} ≤ 4` and `yᵢ(x'ᵢ, Tᵢ) = 0`).

`weakBckwdsDevNoExpansionFarRow_of_children` is the algebra: `qᵢ ≥ κ (A - C)² - C - C₃ ≥ 1`
for `A ≥ A₀`.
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

/-! ## The children -/

/-- **The far points have a large pole potential** (Bamler III, lines 7262–7276). There are
`C` and `κ > 0` such that for `A ≥ C`, `R` and far points `x'ᵢ` as in child (1) of the
development, eventually along `L`'s indices
`κ (A - C)² - C ≤ 4τᵢ (fᵢ(x'ᵢ, tᵢ) - Wᵢ)`, with `τᵢ = Tᵢ - tᵢ`, `fᵢ` the potential of
`ν_{xᵢ,Tᵢ}` and `Wᵢ = 𝒩_{xᵢ,Tᵢ}(1)`.

*Why true (route, row level).* (1) Child (a) (`WeakBckwdsDevNoExpansionCurvStatement`) gives
`|Rm| ≤ η` on `B(x'ᵢ, Tᵢ, 10) × [Tᵢ - 100, Tᵢ]` for `A ≥ A₀(a)`; with `r = √τᵢ`,
`kernel_worldline_wasserstein_le` gives `d_{W₁}^{tᵢ}(ν_{x'ᵢ,Tᵢ; tᵢ}, δ_{x'ᵢ}) ≤ C₁(n)`.
(2) With `cᵢ` an `Hₙ`-centre of `(xᵢ, Tᵢ)` at `tᵢ`, the separating `1`-Lipschitz `h` of
`WeakBckwdsDevKernelFar` gives `A ≤ C₁ + d_{tᵢ}(x'ᵢ, cᵢ) + √(2Hₙ)`. (3) The Gaussian upper bound
at the centre (`kernel_gaussian_bounds`, as in `LimitRow.kernel_le_gaussian_at_center`) gives
`fᵢ(x'ᵢ, tᵢ) ≥ 𝒩_{xᵢ,Tᵢ}(τᵢ) + d²/(9τᵢ) - C(n)`, and `𝒩(τᵢ) ≥ Wᵢ - (n/2) log 2` for
`τᵢ ∈ [1, 2]`. So `κ = 4/9`, `C = max(A₀(a), C₁ + √(2Hₙ)) + C(n)` work.

*Refute notes.* Static flat rows: `4τ(f - W) = |x' - x|²` and `|x' - x| ≥ A` (`W₁` of
translates). `C, κ` come before `A` and `R`; the rows are regular on `[Tᵢ - Dᵢ, Tᵢ]`,
`Dᵢ → ∞`, so the scalar lower bound needed by the Gaussian bound holds eventually.
*Estimate.* About 250 lines: 100 for (1), 150 for (2)–(3). -/
def WeakBckwdsDevNoExpansionFarPotentialLowerStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C κ : ℝ, 0 < κ ∧ ∀ A : ℝ, C ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop,
      κ * (A - C) ^ 2 - C ≤
        4 * ((X (L.subsequence i)).time - t (L.subsequence i)) *
          (kernelPotential (X (L.subsequence i)).data.S.base.metric
            (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
            (X (L.subsequence i)).data.basepoint (x' (L.subsequence i)) -
            (X (L.subsequence i)).entropy)

/-- **The far points have bounded splitting coordinates at the slice** (Bamler III, lines
7262–7276, the bound `∫ y∞² dμ ≤ 4`). There are `A₀` and `C₃` such that for `A ≥ A₀`, `R` and
far points `x'ᵢ` as in child (1) of the development, eventually along `L`'s indices
`Σₐ yᵢₐ(x'ᵢ, tᵢ)² ≤ C₃`. `C₃` does not depend on `A` or `R`.

*Why true (route, row level, `ν' = ν_{x'ᵢ,Tᵢ}`).* (i) Reproduction:
`∫ yₐ(·, s) dν'_s = yₐ(x'ᵢ, Tᵢ) = 0`. (ii) `d/ds ∫ yₐ² dν'_s = -2 ∫ |∇yₐ|² dν'_s` and
`∫ |∇yₐ|² dν'_s` is nonincreasing (`□|∇yₐ|² = -2|∇²yₐ|²`), so
`∫ yₐ(·, tᵢ)² dν'_{tᵢ} ≤ 2τᵢ ⨍_{[Tᵢ-4, Tᵢ-3]} ∫ |∇yₐ|² dν'`, and this is `≤ 2τᵢ (1 + o(1))` by
`Prop_inheriting_bounds` (`d_{W₁}(ν_{xᵢ}, ν') ≤ R`, the constant of `R` multiplies a weighted
Gram error that tends to `0`, `Prop_properties_splitting_map`). (iii) The same comparison at
points `(w, tᵢ)` with `d_{tᵢ}(x'ᵢ, w) ≤ 2C₁` gives `|∇yₐ|²(w, tᵢ) ≤ 2` eventually. (iv) With
the concentration `∫ d_{tᵢ}(x'ᵢ, ·) dν'_{tᵢ} ≤ C₁(n)` (route (1) of the potential child) and
`ν'(B(x'ᵢ, tᵢ, 2C₁)ᶜ) ≤ 1/2`: `|yₐ(x'ᵢ, tᵢ)| ≤ 2(√2 C₁ + √5)`. `C₃ = 4(n - 2)(√2 C₁ + √5)²`.

*Refute notes.* Static flat rows: `yₐ(x'ᵢ, tᵢ) = yₐ(x'ᵢ, Tᵢ) = 0`. Without `yᵢ(x'ᵢ, Tᵢ) = 0`
it fails (`x'ᵢ` far along `ℝ^{n-2}`). The `P*`-bound `weakBckwdsDevSplitHEControl` alone gives
`|y| ≤ Cb(Λ)` with `Λ ≈ R`, which is not uniform in `R`; the vanishing at `x'ᵢ` is what removes
`R`. *Estimate.* About 400 lines; split (ii)–(iii) (inheritance of the Gram bound to nearby
poles) from (i) and (iv). -/
def WeakBckwdsDevNoExpansionFarCoordBoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ C₃ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop,
      ∑ a, y (L.subsequence i) a (t (L.subsequence i)) (x' (L.subsequence i)) ^ 2 ≤ C₃

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionFarRowStatement` over the potential and coordinate children.**
With `C, κ` from the potential child and `A₁, C₃` from the coordinate child, take
`M = max 1 ((C + C₃ + 1)/κ)` and `A₀ = max (max C A₁) (C + M)`. For `A ≥ A₀`,
`A - C ≥ M ≥ 1`, so `κ (A - C)² ≥ κ M ≥ C + C₃ + 1` and `qᵢ ≥ 1`; `c = 1`. -/
theorem weakBckwdsDevNoExpansionFarRow_of_children
    (hpot : WeakBckwdsDevNoExpansionFarPotentialLowerStatement.{u} E)
    (hy : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarRowStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C, κ, hκ, hP⟩ := hpot n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₁, C₃, hY⟩ := hy n hdim h2n Y X D ε y U ψ hrows t ht L hL
  set M : ℝ := max 1 ((C + C₃ + 1) / κ) with hM
  refine ⟨max (max C A₁) (C + M), fun A hA R x' hx' => ⟨1, one_pos, ?_⟩⟩
  have hAC : C ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hA₁ : A₁ ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hAM : C + M ≤ A := (le_max_right _ _).trans hA
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMκ : C + C₃ + 1 ≤ κ * M := by
    have h := le_max_right 1 ((C + C₃ + 1) / κ)
    rw [← hM, div_le_iff₀ hκ] at h
    linarith
  have hsq : M ≤ (A - C) ^ 2 := by nlinarith
  have hκsq : C + C₃ + 1 ≤ κ * (A - C) ^ 2 :=
    hMκ.trans (mul_le_mul_of_nonneg_left hsq hκ.le)
  filter_upwards [hP A hAC R x' hx', hY A hA₁ R x' hx'] with i hi hyi
  linarith

end RicciFlow.Bamler.Structure
