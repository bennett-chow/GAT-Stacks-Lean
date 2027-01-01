/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.EpsRegCodimTwo
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Structure.StrongSplitting
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic

/-! # The cone and half-space contradiction in the proof of Prop 16.1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_2`, lines 5915–5976, in the canonical frame of
`CodimTwoBadRow`.

The frozen parent `CodimTwoStaticConeContradictionStatement` is closed over
three named children, one per analytic step of the source:

* `CodimTwoSelfsimilarRescalingStatement` (step 1, line 5886,
  `Prop_NN_almost_constant_selfsimilar`): inward parabolic rescaling produces
  bad rows that are also almost selfsimilar.
* `CodimTwoConeSliceLimitStatement` (step 2, lines 5915–5935 and 5950–5954,
  `Thm_limit_from_almost_cone` with `k = n - 1`, `Δ = 1`, and `eq_vol_link`):
  a cone limit at a good slice, recorded as `CodimTwoConeSlice`.
* `CodimTwoHalfSpaceDegreeStatement` (step 4, lines 5947–5976): if the link
  is one point, the degree argument and the `L^{4n}`/`L²` gradient bounds give
  `0 < c ≤ |φ'ᵢ(V''ᵢ)| → 0`.

Step 3 (lines 5937–5945, `#N = 2 e^{W∞} < 2` so `#N = 1`) is proved here
(`card_eq_one_of_card_eq_two_mul_exp`, `CodimTwoConeSlice.card_link_eq_one`),
and the negative entropy gap of the rescaled rows is reused from
`CodimTwoBadRow.exists_negative_entropy_gap` (Bamler I, Theorem 10.2).

Chat C's `SplitConeLimitStatement` is not consumed: it is stated for
`finrank E = 4` and a four-dimensional limit, while the parent is in arbitrary
dimension `n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRow.{u} n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRow.{u} n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## Row quantities -/

/-- The number `n - 1` of strong coordinates, in the signed convention of
`IsStronglySplit` (so `IsStronglySplit … ((n : ℤ) - 1)` unfolds to it). -/
abbrev codimTwoSplitDim (n : ℕ) : ℕ := ((n : ℤ) - 1).toNat

namespace CodimTwoBadRow

variable {n : ℕ} {Y : ℝ}

/-- The unit entropy `Wᵢ = 𝒩_{xᵢ, 0}(1)`. -/
def unitEntropy (X : CodimTwoBadRow.{u} n Y) : ℝ :=
  pointedNashEntropy X.S.base.metric X.K (X.T - 1) X.T X.p

/-- The kernel potential `fᵢ` at time `t`. -/
def potential (X : CodimTwoBadRow.{u} n Y) (t : ℝ) (x : X.M) : ℝ :=
  kernelPotential X.S.base.metric X.K t X.T X.p x

/-- The conjugate heat kernel measure `νᵢ_t` of the pole. -/
def sliceMeasure (X : CodimTwoBadRow.{u} n Y) (t : ℝ) : Measure X.M :=
  conjugateKernelMeasure X.S.base.metric X.K X.T X.p t

/-- The squared gradient norm `|∇u|²` at time `t`. -/
def gradSq (X : CodimTwoBadRow.{u} n Y) (t : ℝ) (u : X.M → ℝ) (x : X.M) : ℝ :=
  (X.S.base.metric t).inner x (gradientFun (X.S.base.metric t) u x)
    (gradientFun (X.S.base.metric t) u x)

/-- The source's `qᵢ = 4τ (fᵢ - Wᵢ) - Σ (yʲ)²` at time `t`
(`eq_def_q_i_codim_2`, line 5926). -/
def radial (X : CodimTwoBadRow.{u} n Y) (y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ)
    (t : ℝ) (x : X.M) : ℝ :=
  4 * (X.T - t) * (X.potential t x - X.unitEntropy) - ∑ j, y j t x ^ 2

end CodimTwoBadRow

/-! ## The cone limit at a good slice -/

/-- The cone limit of `Thm_limit_from_almost_cone` (`k = n - 1`, `Δ = 1`) at a
good slice `t = Tᵢ - age`, `age ∈ (1, 2)`, along a subsequence. The regular part
of the slice is `N × ℝ₊ × ℝ^{n-1}` for a finite link `N`, with the Euclidean
coordinates `(√q∞, y∞)`; `chart i a` are the maps `ψᵢ` on the copy of `a`.
Recorded: entropy convergence, `eq_vol_link` (`vol S⁰ = 2`), injectivity of the
charts on compact sets, smooth convergence of the coordinates and potentials to
`y` and `W∞ + (s² + |y|²)/(4 age)`, tightness of `νᵢ_t` on the regular part
(`ν^∞_t(𝒮_t) = 0`), and the `L^{4n}`/`L²` gradient bounds at this slice
(lines 5950–5954). -/
structure CodimTwoConeSlice {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRow.{u} n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The limit `W∞` of the unit entropies. -/
  entropy : ℝ
  /-- The unit entropies converge to `W∞`. -/
  entropy_converges :
    Tendsto (fun i => (X (subsequence i)).unitEntropy) atTop (𝓝 entropy)
  /-- The age `|t|` of the good slice. -/
  age : ℝ
  /-- The slice lies in `(-2, -1)` relative to the pole time. -/
  age_mem : age ∈ Ioo (1 : ℝ) 2
  /-- The `0`-dimensional link. -/
  Link : Type
  /-- The link is finite. -/
  [fintype : Fintype Link]
  /-- The link is nonempty. -/
  link_nonempty : Nonempty Link
  /-- `eq_vol_link`: `#N = vol N = e^{W∞} vol S⁰`. -/
  link_card : (Fintype.card Link : ℝ) = 2 * Real.exp entropy
  /-- The charts of the copies `ℝ₊ × ℝ^{n-1}` into the rows. -/
  chart : ∀ i, Link → ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)) →
    (X (subsequence i)).M
  /-- The charts are smooth on the open half-space (the source's `ψᵢ` are
  diffeomorphisms onto their images). Without it `MapCInfConvergenceOnCompacts`
  of the composites carries only `C⁰` information. -/
  chart_smooth : ∀ i (a : Link),
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (chart i a) {z | 0 < z.1}
  /-- On compact sets the charts are eventually jointly injective. -/
  chart_injOn : ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
    IsCompact K → K ⊆ {z | 0 < z.1} → ∀ᶠ i in atTop,
      InjOn (fun w : Link × (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))) =>
        chart i w.1 w.2) (univ ×ˢ K)
  /-- Smooth convergence of the splitting coordinates to `y∞`. -/
  coordinate_converges : ∀ (a : Link) (j : Fin (codimTwoSplitDim n)),
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => y (subsequence i) j ((X (subsequence i)).T - age) (chart i a z))
      (fun z => z.2 j)
  /-- Smooth convergence of the potentials to `W∞ + (s² + |y|²)/(4 age)`. -/
  potential_converges : ∀ a : Link,
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (subsequence i)).potential ((X (subsequence i)).T - age) (chart i a z))
      (fun z => entropy + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * age))
  /-- Tightness of the slice measures on the regular part. -/
  mass : ∀ η : ℝ, 0 < η →
    ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (subsequence i)).sliceMeasure ((X (subsequence i)).T - age)
          (⋃ a, chart i a '' K)ᶜ ≤ ENNReal.ofReal η
  /-- The `L^{4n}` bounds on `∇yʲ` and the `L²` bound on `∇q` at the slice. -/
  gradient_bound : ∃ C : ℝ, ∀ᶠ i in atTop,
    (∀ j, ∫⁻ x, ENNReal.ofReal ((X (subsequence i)).gradSq ((X (subsequence i)).T - age)
        (y (subsequence i) j ((X (subsequence i)).T - age)) x ^ (2 * n))
        ∂(X (subsequence i)).sliceMeasure ((X (subsequence i)).T - age) ≤
      ENNReal.ofReal C) ∧
    ∫⁻ x, ENNReal.ofReal ((X (subsequence i)).gradSq ((X (subsequence i)).T - age)
        ((X (subsequence i)).radial (y (subsequence i)) ((X (subsequence i)).T - age)) x)
        ∂(X (subsequence i)).sliceMeasure ((X (subsequence i)).T - age) ≤
      ENNReal.ofReal C

attribute [instance] CodimTwoConeSlice.fintype

/-! ## Children -/

/-- **Child (step 1, selfsimilar rescaling, line 5886,
`Prop_NN_almost_constant_selfsimilar`).** Bad rows with tolerances tending to
zero that are almost static at `δᵢ → 0` can be replaced by bad rows that are
almost static and almost selfsimilar at some `δ'ᵢ → 0`. Source route: rescale
by `r'ᵢ ∈ [σᵢ, 1]`, `σᵢ → 0` slowly; `𝒩(r'²) ≥ 𝒩(1) ≥ -Y` by monotonicity,
strong splitting and almost staticity pass to smaller scales with a worse
tolerance (`IsAlmostStatic.rescaled_unit_of_radius_le_one`),
`r_Rm / r'ᵢ ≤ εᵢ / σᵢ → 0`, and a pigeonhole on the `≥ Y / δ` disjoint
entropy drops in `[σᵢ², 1]` gives a selfsimilar scale. -/
def CodimTwoSelfsimilarRescalingStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∃ (X' : ℕ → CodimTwoBadRow.{u} n Y) (δ' : ℕ → ℝ),
      Tendsto (fun i => (X' i).tolerance) atTop (𝓝 0) ∧ Tendsto δ' atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, IsAlmostStatic (X' i).S (X' i).K (X' i).T (δ' i) 1 (X' i).p) ∧
      ∀ᶠ i in atTop, IsAlmostSelfsimilar (X' i).S (X' i).K (X' i).T (δ' i) 1 (X' i).p

/-- **Child (step 2, the cone limit at a good slice, lines 5915–5935 and
5950–5954).** Bad rows with tolerances tending to zero, chosen strong splitting
maps, and almost staticity and selfsimilarity at `δᵢ → 0` have a cone limit at
a good slice. Source route: `eq_F_convergence_codim_2`,
`Thm_limit_from_almost_cone` with `k = n - 1`, `Δ = 1` (working assumption
`canonicalSplittingRegularity_one`), so `{q∞ > 0}` is a cone over a compact
`0`-dimensional link with `eq_vol_link`; `Prop_improved_L2` and
`Prop_properties_splitting_map` choose the slice. For `n ≤ 1` there are no bad
rows (`curvatureRadius_eq_top_of_finrank_le_one`). -/
def CodimTwoConeSliceLimitStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    Nonempty (CodimTwoConeSlice X y)

/-- **Child (step 4, the degree argument, lines 5947–5976).** A cone limit at a
good slice whose link is a single point is impossible. Source route:
`φᵢ = (y, qᵢ)` is injective on `V'ᵢ = ψᵢ(Kᵢ)` (C¹ convergence to the embedding
`(s, y) ↦ (y, s²)`); by the mod-2 degree of `φᵢ : Mᵢ → ℝⁿ`, almost every value
in a fixed box `B` of the half-space has a preimage in `V''ᵢ ⊂ Mᵢ \ V'ᵢ`; on
`φᵢ⁻¹(B)` the potential is bounded, so `|V''ᵢ| ≤ C νᵢ(Mᵢ \ V'ᵢ) → 0`, and the
area formula, Hadamard and Hölder give `0 < |B| ≤ C |V''ᵢ|^{1/2n} → 0`. No
staticity, selfsimilarity or bad radius is used. -/
def CodimTwoHalfSpaceDegreeStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ L : CodimTwoConeSlice X y, Fintype.card L.Link = 1 → False

/-! ## Step 3: the link is one point -/

/-- A nonempty finite set with `#N = 2 e^W` and `W < 0` has one point. -/
theorem card_eq_one_of_card_eq_two_mul_exp {N : Type*} [Fintype N] [Nonempty N] {W : ℝ}
    (hcard : (Fintype.card N : ℝ) = 2 * Real.exp W) (hW : W < 0) :
    Fintype.card N = 1 := by
  have hexp : Real.exp W < 1 := Real.exp_lt_one_iff.mpr hW
  have hlt : (Fintype.card N : ℝ) < 2 := by linarith
  have hlt' : Fintype.card N < 2 := by exact_mod_cast hlt
  have hpos : 0 < Fintype.card N := Fintype.card_pos
  omega

/-- Under a uniform negative entropy gap, `W∞ < 0` and the link has one point,
so the regular part is the half-space `ℝ₊ × ℝ^{n-1}` (lines 5937–5945). -/
theorem CodimTwoConeSlice.card_link_eq_one {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRow.{u} n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ}
    (L : CodimTwoConeSlice X y) {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ᶠ i in atTop, (X i).unitEntropy < -κ) :
    Fintype.card L.Link = 1 := by
  have hsub : ∀ᶠ i in atTop, (X (L.subsequence i)).unitEntropy < -κ :=
    L.strictMono.tendsto_atTop.eventually hgap
  have hle : L.entropy ≤ -κ :=
    le_of_tendsto L.entropy_converges (hsub.mono fun _ h => h.le)
  have : Nonempty L.Link := L.link_nonempty
  exact card_eq_one_of_card_eq_two_mul_exp L.link_card (by linarith)

/-! ## Assembly -/

/-- **The cone and half-space contradiction (lines 5915–5976) over its
children.** The supplied entropy gap is not needed: the gap is re-derived for
the rescaled rows, as in the source (line 5884 applied after step 1). -/
theorem codimTwoStaticConeContradiction_of_children {n : ℕ}
    (hSelf : CodimTwoSelfsimilarRescalingStatement.{u} n)
    (hCone : CodimTwoConeSliceLimitStatement.{u} n)
    (hDeg : CodimTwoHalfSpaceDegreeStatement.{u} n) :
    CodimTwoStaticConeContradictionStatement.{u} n := by
  intro Y X δ htol hδ hst _
  obtain ⟨X', δ', htol', hδ', hst', hss'⟩ := hSelf Y X δ htol hδ hst
  obtain ⟨κ, hκ, hgap⟩ := CodimTwoBadRow.exists_negative_entropy_gap X' htol'
  have hsplit (i : ℕ) : ∃ z : Fin (codimTwoSplitDim n) → ℝ → (X' i).M → ℝ,
      IsStrongSplittingMap (X' i).S.base.metric (X' i).K (X' i).T (X' i).tolerance 1
        (X' i).p z := (X' i).split
  choose y hy using hsplit
  obtain ⟨L⟩ := hCone Y X' y δ' htol' hδ' hy hst' hss'
  exact hDeg Y X' y htol' hy L (L.card_link_eq_one hκ hgap)

end RicciFlow.Bamler.Structure
