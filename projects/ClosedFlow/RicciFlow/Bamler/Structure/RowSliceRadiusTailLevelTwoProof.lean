/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowMaximalSliceLevelTwo
import RicciFlow.Bamler.Structure.AlmostRadialPotential

/-! # The curvature-radius row tail at `Δ = 2`, `k = 2`, split along `q`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5856), case `k = n - Δ`. The frozen child `RowSliceRadiusTailLevelTwoStatement`
of `ConeLimitRowMaximalSliceLevelTwo.lean` is closed here over two children, by splitting the
slice `{r_Rm < ρ}` along the row almost radial function
`qᵢ = 4τᵢ(fᵢ - Wᵢ) - |yᵢ|²` (`almostRadialPotential`, `eq_def_almost_radial`, at scale one):

* `RowSliceRadiusClaimTailLevelTwoStatement`, the Claim (lines 5806–5830) read on the rows:
  for each `s > 0`, the slice points with `q > s` and `r_Rm < ρ` have small mass for small `ρ`;
* `RowSliceSmallRadialTailLevelTwoStatement`, the Gaussian small-`q` tail (lines 5776 and
  5838–5856): the slice points with `q ≤ s` have small mass for small `s`.

Neither child mentions the row-maximal slice or the split cone limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The two children -/

/-- **The Claim on the rows at `Δ = 2`, `k = 2`** (Bamler III, `RF-30-arxiv-2.tex`,
`Thm_limit_from_almost_cone`, Claim at lines 5806–5830, `eq_tdrrm_q_bound`). Under the working
assumption at `Δ = 2`, along `(2, δᵢ, 1)`-split, static and selfsimilar rows with `δᵢ → 0`, for
every `η > 0` and every `s > 0` there is `ρ > 0` such that the slices of age in `[1, 2]`
eventually give conjugate mass at most `η` to the points with `r_Rm < ρ` and `qᵢ > s`.

Why it is true. A slice point with `qᵢ > s` has, up to row mass tending to zero, a
`qᵢ₊`-average over a short earlier window of its own conjugate kernel bigger than `s / 2`
(`eq_intint_bigger_la2`). By `Prop_extending_splitting_maps_almost_radial` (with `Y + 1`,
`A = 1`, the almost selfsimilarity and `Prop_NN_almost_constant_selfsimilar`) it is then
strongly `(n + 3 - Δ, β λ r, ε)`-split for large `i`: the `k = n - Δ` splitting directions,
the radial one and the static time direction. Case (i) of `Aspt_working_ass` and
`Lem_tdrrm` give `r_Rm ≥ c(Y) √s` there. Mass outside a `P*`-neighbourhood is small by
`Lem_nu_Pstar_bound`. It uses the working assumption and `k = n - Δ`; it says nothing
about `{q ≤ s}`. -/
def RowSliceRadiusClaimTailLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ η : ℝ, 0 < η → ∀ s : ℝ, 0 < s → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∧
        s < almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x} ≤ ENNReal.ofReal η

/-- **The small-`q` Gaussian tail at `k = 2`** (Bamler III, `RF-30-arxiv-2.tex`,
`Thm_limit_from_almost_cone`, line 5776 and the volume computation at lines 5838–5856,
`eq_vol_link`). Along `(2, δᵢ, 1)`-split, static and selfsimilar rows with `δᵢ → 0` (here also
under the working assumption at `Δ = 2`), for every `η > 0` there is `s > 0` such that the
slices of age in `[1, 2]` eventually give conjugate mass at most `η` to `{qᵢ ≤ s}`.

Why it is true. On the model `C(N) × ℝ²` with Gaussian `e^{-f}`, `q = r²` on the cone factor
and `ν{q ≤ s} = 1 - e^{-s/(4τ)} ≤ s / 4`. On the rows, the almost radial identities
(`eq_q_infty_idenitities`, `Prop_construction_almost_radial`) give `|∇q|² ≈ 4τ q` and
`Δ_f q ≈ 2(n - k) - q / τ` in `L¹(ν)`; testing `∫ Δ_f ψ(q) dν = 0` with smooth `ψ` gives
`F(s) = ν{q ≤ s}` the approximate relation `4 s F'(s) ≈ ∫_{q ≤ s} (2(n - k) - q / τ) dν` with
errors tending to zero for fixed `s`, so no mass concentrates at `q = 0` and `F(s) ≤ C s + o(1)`.
It does not use `r_Rm`. -/
def RowSliceSmallRadialTailLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ η : ℝ, 0 < η → ∃ s : ℝ, 0 < s ∧ ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x ≤ s} ≤ ENNReal.ofReal η

/-! ## Assembly -/

/-- **The level-two radius tail over the two children.** Given `ε`, the small-`q` tail gives
`s` with `ν{q ≤ s} ≤ ε / 2`; the Claim tail at this `s` gives `ρ` with
`ν{r_Rm < ρ, q > s} ≤ ε / 2`; `{r_Rm < ρ}` lies in the union. -/
theorem rowSliceRadiusTailLevelTwo_of_children
    (hclaim : RowSliceRadiusClaimTailLevelTwoStatement.{u} E)
    (hsmall : RowSliceSmallRadialTailLevelTwoStatement.{u} E) :
    RowSliceRadiusTailLevelTwoStatement.{u} E := by
  intro hdim hWA A X δ y hrows htime hself t hage ε hε
  obtain ⟨s, hs, hS⟩ :=
    hsmall hdim hWA A X δ y hrows htime hself t hage (ε / 2) (half_pos hε)
  obtain ⟨ρ, hρ, hR⟩ :=
    hclaim hdim hWA A X δ y hrows htime hself t hage (ε / 2) (half_pos hε) s hs
  refine ⟨ρ, hρ, (hR.and hS).mono fun i hi => ?_⟩
  let q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) (t i)
  have hsub : {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ} ⊆
      {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∧ s < q x} ∪
        {x | q x ≤ s} := by
    intro x hx
    by_cases hq : s < q x
    · exact Or.inl ⟨hx, hq⟩
    · exact Or.inr (not_lt.mp hq)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hi.1 hi.2
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **`SplitConeLimitStatement E 2 1 2`** over the presentation, the two radius-tail children
and the commuting-flow action. -/
theorem splitConeLimitStatement_two_one_two_of_radiusChildren
    (hpres : RowSlicePresentationStatement.{u} E 2 2)
    (hclaim : RowSliceRadiusClaimTailLevelTwoStatement.{u} E)
    (hsmall : RowSliceSmallRadialTailLevelTwoStatement.{u} E)
    (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{u}) :
    SplitConeLimitStatement.{u} E 2 1 2 :=
  splitConeLimitStatement_two_one_two_of_children hpres
    (rowSliceRadiusTailLevelTwo_of_children hclaim hsmall) hG

end RicciFlow.Bamler.Structure
