/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoStaticConeGeneric
import RicciFlow.Bamler.Regularity.LowDimensionalRadius

/-! # The cone limit at a good slice in the proof of Prop 16.1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_2`, lines 5915–5935 and 5950–5954, in the canonical frame of
`CodimTwoBadRow`.

The frozen parent `CodimTwoConeSliceLimitStatement` is closed over four named
children, one per source ingredient:

* `CodimTwoConeFamilyStatement` (`Thm_limit_from_almost_cone`, lines 5742–5776,
  with `k = n - 1`, `Δ = 1`, working assumption
  `canonicalSplittingRegularity_one`): along a subsequence, at every age in
  `(1, 2)`, the regular part of the limit slice is `N × ℝ₊ × ℝ^{n-1}` for a
  finite nonempty link `N`, with charts `ψᵢ` carrying the coordinates, the
  potentials and the conjugate heat kernel measures to their cone models, and
  exhausting the row points of controlled curvature radius, potential and `qᵢ`.
* `CodimTwoConeTightnessStatement` (`ν^∞_t(𝒮_t) = 0` for almost every `t`,
  line 5894, used at line 5946): along any subsequence, after a further
  subsequence, some age in `(1, 2)` carries almost all of the row mass on such
  controlled points.
* `CodimTwoConeLinkVolumeStatement` (`eq_vol_link`, lines 5841–5856): the link
  of a cone family has `#N = e^{W∞} vol S⁰` once the slice measures are tight on
  the charts.
* `CodimTwoSliceGradientBoundStatement` (lines 5950–5954, `Prop_improved_L2`,
  `Prop_properties_splitting_map`): the `L^{4n}` bounds on `∇yʲ` and the `L²`
  bound on `∇qᵢ` at every age in `(1, 2)`.

The age is strictly below the top (`age > 1`), where the cone theorem applies.
The selection of the slice and of the subsequence, the passage from row
tightness to chart tightness, and the assembly of `CodimTwoConeSlice` are proved
here (`codimTwoConeSliceLimit_of_children`).

The same closure is proved for the model-generic frame
(`codimTwoConeSliceLimitGen_of_children`, over `CodimTwoBadRowGen E n Y` with
`finrank E = n`); its children are the `…Gen` forms of the four above, and the
Gaussian model measure `codimTwoConeGaussian` is shared.

Chat C's `SplitConeLimitStatement` is not consumed: it is stated for
`finrank E = 4`, a single tolerance for splitting and staticity, and a limit
object without row charts on the cone, while the parent is in dimension `n` with
charts of the half-space copies into the rows.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRow.{u} n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRow.{u} n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## Controlled points and the cone model measure -/

/-- The row points at time `t` of curvature radius at least `ρ`, potential at
most `ρ⁻¹` and `qᵢ ≥ ρ`. -/
def CodimTwoBadRow.coneGoodSet {n : ℕ} {Y : ℝ} (X : CodimTwoBadRow.{u} n Y)
    (y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ) (t ρ : ℝ) : Set X.M :=
  {x | ENNReal.ofReal ρ ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.S x t ∧
    X.potential t x ≤ ρ⁻¹ ∧ ρ ≤ X.radial y t x}

/-- The Gaussian model measure `(4πa)^{-n/2} e^{-W - (s² + |y|²)/(4a)} ds dy` on one
copy `ℝ × ℝ^{n-1}` of the half-space (it is used on compact subsets of `s > 0`). -/
def codimTwoConeGaussian (n : ℕ) (W a : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))) :=
  volume.withDensity fun z => ENNReal.ofReal ((4 * Real.pi * a) ^ (-(n : ℝ) / 2) *
    Real.exp (-W - (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a)))

/-! ## The cone family -/

/-- The almost-cone limit of `Thm_limit_from_almost_cone` (`k = n - 1`, `Δ = 1`)
along a subsequence, at every age `a ∈ (1, 2)`: charts `chart i a b` of the copy
`ℝ₊ × ℝ^{n-1}` of each link point `b` into the slice `Tᵢ - a`, with the smooth
convergence of the coordinates and potentials, the convergence of the slice
measures of chart images of compact sets to the Gaussian cone mass, and the
exhaustion of the controlled row points by chart images of one compact set. -/
structure CodimTwoConeFamily {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRow.{u} n Y)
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
  /-- The `0`-dimensional link. -/
  Link : Type
  /-- The link is finite. -/
  [fintype : Fintype Link]
  /-- The link is nonempty. -/
  link_nonempty : Nonempty Link
  /-- The charts at age `a`. -/
  chart : ∀ i, ℝ → Link → ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)) →
    (X (subsequence i)).M
  /-- The charts are smooth on the open half-space. -/
  chart_smooth : ∀ i (a : ℝ) (b : Link),
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (chart i a b) {z | 0 < z.1}
  /-- On compact sets the charts are eventually jointly injective. -/
  chart_injOn : ∀ a ∈ Ioo (1 : ℝ) 2,
    ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
    IsCompact K → K ⊆ {z | 0 < z.1} → ∀ᶠ i in atTop,
      InjOn (fun w : Link × (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))) =>
        chart i a w.1 w.2) (univ ×ˢ K)
  /-- Smooth convergence of the splitting coordinates to `y∞`. -/
  coordinate_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (b : Link) (j : Fin (codimTwoSplitDim n)),
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => y (subsequence i) j ((X (subsequence i)).T - a) (chart i a b z))
      (fun z => z.2 j)
  /-- Smooth convergence of the potentials to `W∞ + (s² + |y|²)/(4a)`. -/
  potential_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ b : Link,
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (subsequence i)).potential ((X (subsequence i)).T - a) (chart i a b z))
      (fun z => entropy + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a))
  /-- The slice measures of chart images of compact sets converge to the Gaussian
  cone mass. -/
  mass_converges : ∀ a ∈ Ioo (1 : ℝ) 2,
    ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
    IsCompact K → K ⊆ {z | 0 < z.1} →
      Tendsto (fun i => (X (subsequence i)).sliceMeasure ((X (subsequence i)).T - a)
          (⋃ b, chart i a b '' K)) atTop
        (𝓝 ((Fintype.card Link : ℝ≥0∞) * codimTwoConeGaussian n entropy a K))
  /-- The controlled row points are eventually in the chart images of one compact
  subset of the half-space. -/
  exhausts : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ ρ : ℝ, 0 < ρ →
    ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (subsequence i)).coneGoodSet (y (subsequence i)) ((X (subsequence i)).T - a) ρ ⊆
          ⋃ b, chart i a b '' K

attribute [instance] CodimTwoConeFamily.fintype

/-! ## Children -/

/-- **Child (a), the almost-cone limit (`Thm_limit_from_almost_cone`, lines
5742–5776, with `k = n - 1`, `Δ = 1`; source use lines 5915–5935).** Bad rows
with tolerances tending to zero, chosen strong splitting maps, and almost
staticity and selfsimilarity at `δᵢ → 0` have a cone family. Source route: the
`𝔽`-limit `eq_F_convergence_codim_2`; the theorem gives the constant flow
`(M'∞ × ℝ^{n-1}) × ℝ₋`, with `{q∞ > 0}` a cone over a compact `0`-dimensional
link (`k = n - Δ`, working assumption `canonicalSplittingRegularity_one`) and
`(√q∞, y∞)` Euclidean coordinates on each copy; the charts are the `ψᵢ` composed
with smooth compressions of the half-space onto exhausting boxes; points of
curvature radius `≥ ρ`, potential `≤ ρ⁻¹` and `qᵢ ≥ ρ` converge to points of the
cone with `s ≥ √ρ` and bounded `(s, y)`. -/
def CodimTwoConeFamilyStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    Nonempty (CodimTwoConeFamily X y)

/-- **Child (c), tightness (`ν^∞_t(𝒮_t) = 0` for almost every `t`, line 5894;
used at line 5946).** Along any subsequence of such rows there are a further
subsequence and an age `a ∈ (1, 2)` at which the row points that are not
controlled (curvature radius `< ρ`, potential `> ρ⁻¹` or `qᵢ < ρ`) carry
arbitrarily little mass. Source route: pass to an `𝔽`-convergent subsequence,
choose `t = -a` with `ν^∞_t(𝒮_t) = 0`; on `ℛ_t` the curvature radius converges,
`{q∞ = 0}` is null (`∇²q∞` has rank one there), and the Gaussian tail of
`f∞` is small. -/
def CodimTwoConeTightnessStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ s : ℕ → ℕ, StrictMono s → ∃ a ∈ Ioo (1 : ℝ) 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
        (X (s (φ i))).sliceMeasure ((X (s (φ i))).T - a)
          ((X (s (φ i))).coneGoodSet (y (s (φ i))) ((X (s (φ i))).T - a) ρ)ᶜ ≤
            ENNReal.ofReal η

/-- **Child (b), `eq_vol_link` (lines 5762 and 5841–5856).** If, along a further
subsequence, the slice measures at an age `a ∈ (1, 2)` are tight on the chart
images of a cone family, then `#N = e^{W∞} vol S⁰ = 2 e^{W∞}`. Source route: the
slice measures are probability measures, so the masses `#N · γ(K)` of compact
`K ⊂ {s > 0}` are at most one and, by tightness, approach one; the Gaussian mass
of the half-space is `γ({s > 0}) = e^{-W∞}/2`. -/
def CodimTwoConeLinkVolumeStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (F : CodimTwoConeFamily X y), ∀ a ∈ Ioo (1 : ℝ) 2, ∀ φ : ℕ → ℕ, StrictMono φ →
    (∀ η : ℝ, 0 < η → ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (F.subsequence (φ i))).sliceMeasure ((X (F.subsequence (φ i))).T - a)
          (⋃ b, F.chart (φ i) a b '' K)ᶜ ≤ ENNReal.ofReal η) →
    (Fintype.card F.Link : ℝ) = 2 * Real.exp F.entropy

/-- **Child (d), the gradient bounds (lines 5950–5954).** For such rows there is
a uniform `C` with `∫ |∇yʲ|^{4n} dνᵢ_t ≤ C` and `∫ |∇qᵢ|² dνᵢ_t ≤ C` at every
`t = Tᵢ - a`, `a ∈ (1, 2)`, for all late rows. Source route:
`Prop_properties_splitting_map` (a) gives `∫ |∇yʲ·∇yˡ - δʲˡ|^p dν_t ≤ ε` and the
moments of `yʲ` at every such time; `τ ∫ (|∇f|² + R) dν_t ≤ n/2` and the lower
scalar bound on the long window bound `∫ |∇f|² dν_t`; then
`∇qᵢ = 4τ ∇fᵢ - 2 Σ yʲ ∇yʲ` and Cauchy–Schwarz. -/
def CodimTwoSliceGradientBoundStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ a ∈ Ioo (1 : ℝ) 2,
      (∀ j, ∫⁻ x, ENNReal.ofReal ((X i).gradSq ((X i).T - a) (y i j ((X i).T - a)) x ^ (2 * n))
          ∂(X i).sliceMeasure ((X i).T - a) ≤ ENNReal.ofReal C) ∧
      ∫⁻ x, ENNReal.ofReal ((X i).gradSq ((X i).T - a) ((X i).radial (y i) ((X i).T - a)) x)
          ∂(X i).sliceMeasure ((X i).T - a) ≤ ENNReal.ofReal C

/-! ## Glue -/

/-- Row tightness on the controlled points and the exhaustion of a cone family
give tightness on the chart images. -/
theorem CodimTwoConeFamily.chart_tight {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRow.{u} n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} (F : CodimTwoConeFamily X y)
    {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (htight : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
        (X (F.subsequence (φ i))).sliceMeasure ((X (F.subsequence (φ i))).T - a)
          ((X (F.subsequence (φ i))).coneGoodSet (y (F.subsequence (φ i)))
            ((X (F.subsequence (φ i))).T - a) ρ)ᶜ ≤ ENNReal.ofReal η)
    (η : ℝ) (hη : 0 < η) :
    ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (F.subsequence (φ i))).sliceMeasure ((X (F.subsequence (φ i))).T - a)
          (⋃ b, F.chart (φ i) a b '' K)ᶜ ≤ ENNReal.ofReal η := by
  obtain ⟨ρ, hρ, hev⟩ := htight η hη
  obtain ⟨K, hK, hKs, hexh⟩ := F.exhausts a ha ρ hρ
  refine ⟨K, hK, hKs, ?_⟩
  filter_upwards [hev, hφ.tendsto_atTop.eventually hexh] with i h1 h2
  exact (measure_mono (compl_subset_compl.mpr h2)).trans h1

/-- **The cone limit at a good slice (lines 5915–5935 and 5950–5954) over its
children.** The age and the further subsequence come from tightness; the cone
family is restricted to that age and subsequence. -/
theorem codimTwoConeSliceLimit_of_children {n : ℕ}
    (hFam : CodimTwoConeFamilyStatement.{u} n)
    (hTight : CodimTwoConeTightnessStatement.{u} n)
    (hVol : CodimTwoConeLinkVolumeStatement.{u} n)
    (hGrad : CodimTwoSliceGradientBoundStatement.{u} n) :
    CodimTwoConeSliceLimitStatement.{u} n := by
  intro Y X y δ htol hδ hsplit hst hss
  obtain ⟨F⟩ := hFam Y X y δ htol hδ hsplit hst hss
  obtain ⟨a, ha, φ, hφ, htight⟩ :=
    hTight Y X y δ htol hδ hsplit hst hss F.subsequence F.strictMono
  obtain ⟨C, hC⟩ := hGrad Y X y htol hsplit
  have hmass := F.chart_tight ha hφ htight
  have hcard := hVol Y X y htol F a ha φ hφ hmass
  have hsub : StrictMono fun i => F.subsequence (φ i) := F.strictMono.comp hφ
  exact ⟨{
    subsequence := fun i => F.subsequence (φ i)
    strictMono := hsub
    entropy := F.entropy
    entropy_converges := F.entropy_converges.comp hφ.tendsto_atTop
    age := a
    age_mem := ha
    Link := F.Link
    fintype := F.fintype
    link_nonempty := F.link_nonempty
    link_card := hcard
    chart := fun i => F.chart (φ i) a
    chart_smooth := fun i b => F.chart_smooth (φ i) a b
    chart_injOn := fun K hK hKs => hφ.tendsto_atTop.eventually (F.chart_injOn a ha K hK hKs)
    coordinate_converges := fun b j => (F.coordinate_converges a ha b j).comp_subseq hφ
    potential_converges := fun b => (F.potential_converges a ha b).comp_subseq hφ
    mass := hmass
    gradient_bound := ⟨C, (hsub.tendsto_atTop.eventually hC).mono fun _ h => h a ha⟩ }⟩

/-! ## `eq_vol_link` from the Gaussian half-space mass -/

/-- **Child (the Gaussian half-space mass).** For `n ≥ 1` and `a > 0`,
`∫_{s > 0} (4πa)^{-n/2} e^{-W - (s² + |y|²)/(4a)} ds dy = e^{-W}/2` on
`ℝ × ℝ^{n-1}`: the Gaussian integral `∫_{ℝ^n} (4πa)^{-n/2} e^{-|x|²/(4a)} dx = 1`
and the symmetry `s ↦ -s`. -/
def CodimTwoConeGaussianHalfSpaceStatement (n : ℕ) : Prop :=
  1 ≤ n → ∀ W a : ℝ, 0 < a →
    codimTwoConeGaussian n W a {z | 0 < z.1} = ENNReal.ofReal (Real.exp (-W) / 2)

/-- The compact boxes `[1/(m+1), m+1] × B̄(0, m+1)` exhausting the open half-space. -/
def codimTwoHalfSpaceBox (k m : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin k)) :=
  Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) ×ˢ Metric.closedBall 0 ((m : ℝ) + 1)

theorem isCompact_codimTwoHalfSpaceBox (k m : ℕ) : IsCompact (codimTwoHalfSpaceBox k m) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem codimTwoHalfSpaceBox_subset (k m : ℕ) :
    codimTwoHalfSpaceBox k m ⊆ {z | 0 < z.1} := fun z hz =>
  lt_of_lt_of_le (by positivity) hz.1.1

theorem monotone_codimTwoHalfSpaceBox (k : ℕ) : Monotone (codimTwoHalfSpaceBox k) := by
  intro m m' h z hz
  have h' : (m : ℝ) ≤ m' := by exact_mod_cast h
  refine ⟨⟨le_trans ?_ hz.1.1, hz.1.2.trans (by linarith)⟩, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact Metric.closedBall_subset_closedBall (by linarith) hz.2

theorem iUnion_codimTwoHalfSpaceBox (k : ℕ) :
    ⋃ m, codimTwoHalfSpaceBox k m = {z | 0 < z.1} := by
  refine Subset.antisymm (iUnion_subset (codimTwoHalfSpaceBox_subset k)) fun z hz => ?_
  have hz' : 0 < z.1 := hz
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / z.1) (max z.1 ‖z.2‖))
  have h1 : 1 / z.1 < m := lt_of_le_of_lt (le_max_left _ _) hm
  have h2 : z.1 < m := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm
  have h3 : ‖z.2‖ < m := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm
  refine mem_iUnion.mpr ⟨m, ⟨?_, ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hz'] at h1
    nlinarith
  · linarith
  · rw [Metric.mem_closedBall, dist_zero_right]
    linarith

/-- For `n ≤ 1` there are no bad rows. -/
theorem CodimTwoBadRow.not_finrank_le_one {n : ℕ} {Y : ℝ} (X : CodimTwoBadRow.{u} n Y)
    (hn : n ≤ 1) : False := by
  have hbad := X.bad
  rw [curvatureRadius_eq_top_of_finrank_le_one X.S
    (by rw [finrank_euclideanSpace_fin]; exact hn)] at hbad
  exact not_top_lt hbad

/-- Late slice measures at a fixed age `a > 0` are probability measures. -/
theorem CodimTwoBadRow.eventually_isProbabilityMeasure_slice {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRow.{u} n Y) (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, IsProbabilityMeasure ((X i).sliceMeasure ((X i).T - a)) := by
  have hpos : 0 < (a + 1)⁻¹ := by positivity
  filter_upwards [htol.eventually_lt_const hpos] with i hi
  set Z := X i
  have hε := Z.tolerance_mem
  have hstart : splittingStart Z.T Z.tolerance 1 ≤ Z.T - a := by
    have h1 : a + 1 < Z.tolerance⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hε.1]
      exact hi
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hlt : Z.T - a < Z.T := by linarith
  exact (Z.kernel (Z.T - a) Z.T hlt ((Icc_subset_Icc hstart le_rfl).trans Z.window)
    ).isProbabilityMeasure_conjugate le_rfl hlt.le le_rfl Z.p

/-- **`eq_vol_link` over the Gaussian half-space mass.** -/
theorem codimTwoConeLinkVolume_of_gaussian {n : ℕ}
    (hHalf : CodimTwoConeGaussianHalfSpaceStatement n) :
    CodimTwoConeLinkVolumeStatement.{u} n := by
  intro Y X y htol F a ha φ hφ htight
  have hn : 1 ≤ n := by
    by_contra h
    exact (X 0).not_finrank_le_one (by omega)
  set c : ℝ≥0∞ := (Fintype.card F.Link : ℝ≥0∞) with hc
  set G := codimTwoConeGaussian n F.entropy a
  have hprob := CodimTwoBadRow.eventually_isProbabilityMeasure_slice X htol
    (a := a) (by linarith [ha.1])
  have hprobF := F.strictMono.tendsto_atTop.eventually hprob
  -- every compact subset has cone mass at most one
  have hle (K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)))) (hK : IsCompact K)
      (hKs : K ⊆ {z | 0 < z.1}) : c * G K ≤ 1 :=
    le_of_tendsto (F.mass_converges a ha K hK hKs) (hprobF.mono fun _ h => prob_le_one)
  have hupper : c * G {z | 0 < z.1} ≤ 1 := by
    rw [← iUnion_codimTwoHalfSpaceBox, (monotone_codimTwoHalfSpaceBox _).measure_iUnion,
      ENNReal.mul_iSup]
    exact iSup_le fun m => hle _ (isCompact_codimTwoHalfSpaceBox _ m)
      (codimTwoHalfSpaceBox_subset _ m)
  have hlower : 1 ≤ c * G {z | 0 < z.1} := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨K, hK, hKs, hev⟩ := htight η hη
    have hlim := ((F.mass_converges a ha K hK hKs).comp hφ.tendsto_atTop).add
      (tendsto_const_nhds (x := ENNReal.ofReal η))
    have h1 : 1 ≤ c * G K + ENNReal.ofReal η := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hev, hφ.tendsto_atTop.eventually hprobF] with i hi hp
      calc (1 : ℝ≥0∞) = _ := measure_univ.symm
        _ ≤ _ := by
          rw [← union_compl_self (⋃ b, F.chart (φ i) a b '' K)]
          exact measure_union_le _ _
        _ ≤ _ := add_le_add le_rfl hi
    calc (1 : ℝ≥0∞) ≤ c * G K + ENNReal.ofReal η := h1
      _ ≤ c * G {z | 0 < z.1} + η := by
        rw [ENNReal.ofReal_coe_nnreal]
        gcongr
  have heq : c * G {z | 0 < z.1} = 1 := le_antisymm hupper hlower
  rw [hHalf hn F.entropy a (by linarith [ha.1]), hc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at heq
  rw [Real.exp_neg] at heq
  have hexp := Real.exp_pos F.entropy
  field_simp at heq
  linarith

/-- The Gaussian half-space mass (the child `CodimTwoConeGaussianHalfSpaceStatement`),
from `integral_gaussian_Ioi` and the Gaussian integral on `ℝ^{n-1}`. -/
theorem codimTwoConeGaussian_halfSpace (n : ℕ) : CodimTwoConeGaussianHalfSpaceStatement n := by
  intro hn W a ha
  set k := codimTwoSplitDim n with hk_def
  set b : ℝ := (4 * a)⁻¹ with hb_def
  have hb : 0 < b := by positivity
  set C : ℝ := (4 * Real.pi * a) ^ (-(n : ℝ) / 2) * Real.exp (-W) with hC_def
  have hset : {z : ℝ × EuclideanSpace ℝ (Fin k) | 0 < z.1} = Ioi 0 ×ˢ univ := by
    ext z
    simp
  have hdens (z : ℝ × EuclideanSpace ℝ (Fin k)) :
      ENNReal.ofReal ((4 * Real.pi * a) ^ (-(n : ℝ) / 2) *
          Real.exp (-W - (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a))) =
        ENNReal.ofReal (C * Real.exp (-b * z.1 ^ 2)) *
          ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) := by
    have hexp : Real.exp (-W - (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a)) =
        Real.exp (-W) * Real.exp (-b * z.1 ^ 2) * Real.exp (-b * ‖z.2‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, hb_def]
      congr 1
      field_simp
      ring
    rw [← ENNReal.ofReal_mul (by positivity), hexp, hC_def]
    congr 1
    ring
  have hi1 : IntegrableOn (fun s : ℝ => C * Real.exp (-b * s ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hb).const_mul C).integrableOn
  have hI2 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin k)) hb
  have hi2 : Integrable (fun v : EuclideanSpace ℝ (Fin k) => Real.exp (-b * ‖v‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (by rw [hI2]; positivity)
  unfold codimTwoConeGaussian
  rw [withDensity_apply _ (by rw [hset]; exact measurableSet_Ioi.prod MeasurableSet.univ), hset,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  simp_rw [hdens]
  rw [Measure.restrict_univ,
    lintegral_prod_mul (f := fun s : ℝ => ENNReal.ofReal (C * Real.exp (-b * s ^ 2)))
      (g := fun v : EuclideanSpace ℝ (Fin k) => ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)))
      (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
      (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal hi1 (Eventually.of_forall fun _ => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ => by positivity),
    ← ENNReal.ofReal_mul (integral_nonneg fun _ => by positivity)]
  congr 1
  rw [integral_const_mul, integral_gaussian_Ioi, hI2, finrank_euclideanSpace_fin]
  have hk : (k : ℝ) = n - 1 := by
    have : k = n - 1 := by simp only [hk_def, codimTwoSplitDim]; omega
    rw [this, Nat.cast_sub hn, Nat.cast_one]
  have hπb : Real.pi / b = 4 * Real.pi * a := by rw [hb_def]; field_simp
  have hpos : 0 < 4 * Real.pi * a := by positivity
  rw [hk, hπb, Real.sqrt_eq_rpow, hC_def]
  have hsum : (4 * Real.pi * a) ^ (-(n : ℝ) / 2) * (4 * Real.pi * a) ^ (1 / 2 : ℝ) *
      (4 * Real.pi * a) ^ (((n : ℝ) - 1) / 2) = 1 := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
    convert Real.rpow_zero (4 * Real.pi * a) using 2
    ring
  calc _ = (4 * Real.pi * a) ^ (-(n : ℝ) / 2) * (4 * Real.pi * a) ^ (1 / 2 : ℝ) *
      (4 * Real.pi * a) ^ (((n : ℝ) - 1) / 2) * (Real.exp (-W) / 2) := by ring
    _ = Real.exp (-W) / 2 := by rw [hsum, one_mul]

/-- **`eq_vol_link`**, proved (the Gaussian half-space mass is proved). -/
theorem codimTwoConeLinkVolume (n : ℕ) : CodimTwoConeLinkVolumeStatement.{u} n :=
  codimTwoConeLinkVolume_of_gaussian (codimTwoConeGaussian_halfSpace n)

/-- **The cone limit at a good slice over the three remaining children.** -/
theorem codimTwoConeSliceLimit_of_open_children {n : ℕ}
    (hFam : CodimTwoConeFamilyStatement.{u} n)
    (hTight : CodimTwoConeTightnessStatement.{u} n)
    (hGrad : CodimTwoSliceGradientBoundStatement.{u} n) :
    CodimTwoConeSliceLimitStatement.{u} n :=
  codimTwoConeSliceLimit_of_children hFam hTight (codimTwoConeLinkVolume n) hGrad

section Gen
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## Generic frame: controlled points -/

/-- The row points at time `t` of curvature radius at least `ρ`, potential at
most `ρ⁻¹` and `qᵢ ≥ ρ`. -/
def CodimTwoBadRowGen.coneGoodSet {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y)
    (y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ) (t ρ : ℝ) : Set X.M :=
  {x | ENNReal.ofReal ρ ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.S x t ∧
    X.potential t x ≤ ρ⁻¹ ∧ ρ ≤ X.radial y t x}

/-! ## The cone family -/

/-- The almost-cone limit of `Thm_limit_from_almost_cone` (`k = n - 1`, `Δ = 1`)
along a subsequence, at every age `a ∈ (1, 2)`: charts `chart i a b` of the copy
`ℝ₊ × ℝ^{n-1}` of each link point `b` into the slice `Tᵢ - a`, with the smooth
convergence of the coordinates and potentials, the convergence of the slice
measures of chart images of compact sets to the Gaussian cone mass, and the
exhaustion of the controlled row points by chart images of one compact set. -/
structure CodimTwoConeFamilyGen {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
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
  /-- The `0`-dimensional link. -/
  Link : Type
  /-- The link is finite. -/
  [fintype : Fintype Link]
  /-- The link is nonempty. -/
  link_nonempty : Nonempty Link
  /-- The charts at age `a`. -/
  chart : ∀ i, ℝ → Link → ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)) →
    (X (subsequence i)).M
  /-- The charts are smooth on the open half-space. -/
  chart_smooth : ∀ i (a : ℝ) (b : Link),
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)))
      𝓘(ℝ, E) ∞ (chart i a b) {z | 0 < z.1}
  /-- On compact sets the charts are eventually jointly injective. -/
  chart_injOn : ∀ a ∈ Ioo (1 : ℝ) 2,
    ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
    IsCompact K → K ⊆ {z | 0 < z.1} → ∀ᶠ i in atTop,
      InjOn (fun w : Link × (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))) =>
        chart i a w.1 w.2) (univ ×ˢ K)
  /-- Smooth convergence of the splitting coordinates to `y∞`. -/
  coordinate_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (b : Link) (j : Fin (codimTwoSplitDim n)),
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => y (subsequence i) j ((X (subsequence i)).T - a) (chart i a b z))
      (fun z => z.2 j)
  /-- Smooth convergence of the potentials to `W∞ + (s² + |y|²)/(4a)`. -/
  potential_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ b : Link,
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (subsequence i)).potential ((X (subsequence i)).T - a) (chart i a b z))
      (fun z => entropy + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a))
  /-- The slice measures of chart images of compact sets converge to the Gaussian
  cone mass. -/
  mass_converges : ∀ a ∈ Ioo (1 : ℝ) 2,
    ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
    IsCompact K → K ⊆ {z | 0 < z.1} →
      Tendsto (fun i => (X (subsequence i)).sliceMeasure ((X (subsequence i)).T - a)
          (⋃ b, chart i a b '' K)) atTop
        (𝓝 ((Fintype.card Link : ℝ≥0∞) * codimTwoConeGaussian n entropy a K))
  /-- The controlled row points are eventually in the chart images of one compact
  subset of the half-space. -/
  exhausts : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ ρ : ℝ, 0 < ρ →
    ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (subsequence i)).coneGoodSet (y (subsequence i)) ((X (subsequence i)).T - a) ρ ⊆
          ⋃ b, chart i a b '' K

attribute [instance] CodimTwoConeFamilyGen.fintype

/-! ## Children -/

variable (E) in
/-- **Child (a), the almost-cone limit (`Thm_limit_from_almost_cone`, lines
5742–5776, with `k = n - 1`, `Δ = 1`; source use lines 5915–5935).** Bad rows
with tolerances tending to zero, chosen strong splitting maps, and almost
staticity and selfsimilarity at `δᵢ → 0` have a cone family. Source route: the
`𝔽`-limit `eq_F_convergence_codim_2`; the theorem gives the constant flow
`(M'∞ × ℝ^{n-1}) × ℝ₋`, with `{q∞ > 0}` a cone over a compact `0`-dimensional
link (`k = n - Δ`, working assumption `canonicalSplittingRegularity_one`) and
`(√q∞, y∞)` Euclidean coordinates on each copy; the charts are the `ψᵢ` composed
with smooth compressions of the half-space onto exhausting boxes; points of
curvature radius `≥ ρ`, potential `≤ ρ⁻¹` and `qᵢ ≥ ρ` converge to points of the
cone with `s ≥ √ρ` and bounded `(s, y)`. -/
def CodimTwoConeFamilyStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    Nonempty (CodimTwoConeFamilyGen X y)

variable (E) in
/-- **Child (c), tightness (`ν^∞_t(𝒮_t) = 0` for almost every `t`, line 5894;
used at line 5946).** Along any subsequence of such rows there are a further
subsequence and an age `a ∈ (1, 2)` at which the row points that are not
controlled (curvature radius `< ρ`, potential `> ρ⁻¹` or `qᵢ < ρ`) carry
arbitrarily little mass. Source route: pass to an `𝔽`-convergent subsequence,
choose `t = -a` with `ν^∞_t(𝒮_t) = 0`; on `ℛ_t` the curvature radius converges,
`{q∞ = 0}` is null (`∇²q∞` has rank one there), and the Gaussian tail of
`f∞` is small. -/
def CodimTwoConeTightnessStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ s : ℕ → ℕ, StrictMono s → ∃ a ∈ Ioo (1 : ℝ) 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
        (X (s (φ i))).sliceMeasure ((X (s (φ i))).T - a)
          ((X (s (φ i))).coneGoodSet (y (s (φ i))) ((X (s (φ i))).T - a) ρ)ᶜ ≤
            ENNReal.ofReal η

variable (E) in
/-- **Child (b), `eq_vol_link` (lines 5762 and 5841–5856).** If, along a further
subsequence, the slice measures at an age `a ∈ (1, 2)` are tight on the chart
images of a cone family, then `#N = e^{W∞} vol S⁰ = 2 e^{W∞}`. Source route: the
slice measures are probability measures, so the masses `#N · γ(K)` of compact
`K ⊂ {s > 0}` are at most one and, by tightness, approach one; the Gaussian mass
of the half-space is `γ({s > 0}) = e^{-W∞}/2`. -/
def CodimTwoConeLinkVolumeStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (F : CodimTwoConeFamilyGen X y), ∀ a ∈ Ioo (1 : ℝ) 2, ∀ φ : ℕ → ℕ, StrictMono φ →
    (∀ η : ℝ, 0 < η → ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (F.subsequence (φ i))).sliceMeasure ((X (F.subsequence (φ i))).T - a)
          (⋃ b, F.chart (φ i) a b '' K)ᶜ ≤ ENNReal.ofReal η) →
    (Fintype.card F.Link : ℝ) = 2 * Real.exp F.entropy

variable (E) in
/-- **Child (d), the gradient bounds (lines 5950–5954).** For such rows there is
a uniform `C` with `∫ |∇yʲ|^{4n} dνᵢ_t ≤ C` and `∫ |∇qᵢ|² dνᵢ_t ≤ C` at every
`t = Tᵢ - a`, `a ∈ (1, 2)`, for all late rows. Source route:
`Prop_properties_splitting_map` (a) gives `∫ |∇yʲ·∇yˡ - δʲˡ|^p dν_t ≤ ε` and the
moments of `yʲ` at every such time; `τ ∫ (|∇f|² + R) dν_t ≤ n/2` and the lower
scalar bound on the long window bound `∫ |∇f|² dν_t`; then
`∇qᵢ = 4τ ∇fᵢ - 2 Σ yʲ ∇yʲ` and Cauchy–Schwarz. -/
def CodimTwoSliceGradientBoundStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ a ∈ Ioo (1 : ℝ) 2,
      (∀ j, ∫⁻ x, ENNReal.ofReal ((X i).gradSq ((X i).T - a) (y i j ((X i).T - a)) x ^ (2 * n))
          ∂(X i).sliceMeasure ((X i).T - a) ≤ ENNReal.ofReal C) ∧
      ∫⁻ x, ENNReal.ofReal ((X i).gradSq ((X i).T - a) ((X i).radial (y i) ((X i).T - a)) x)
          ∂(X i).sliceMeasure ((X i).T - a) ≤ ENNReal.ofReal C

/-! ## Glue -/

/-- Row tightness on the controlled points and the exhaustion of a cone family
give tightness on the chart images. -/
theorem CodimTwoConeFamilyGen.chart_tight {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} (F : CodimTwoConeFamilyGen X y)
    {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (htight : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
        (X (F.subsequence (φ i))).sliceMeasure ((X (F.subsequence (φ i))).T - a)
          ((X (F.subsequence (φ i))).coneGoodSet (y (F.subsequence (φ i)))
            ((X (F.subsequence (φ i))).T - a) ρ)ᶜ ≤ ENNReal.ofReal η)
    (η : ℝ) (hη : 0 < η) :
    ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (F.subsequence (φ i))).sliceMeasure ((X (F.subsequence (φ i))).T - a)
          (⋃ b, F.chart (φ i) a b '' K)ᶜ ≤ ENNReal.ofReal η := by
  obtain ⟨ρ, hρ, hev⟩ := htight η hη
  obtain ⟨K, hK, hKs, hexh⟩ := F.exhausts a ha ρ hρ
  refine ⟨K, hK, hKs, ?_⟩
  filter_upwards [hev, hφ.tendsto_atTop.eventually hexh] with i h1 h2
  exact (measure_mono (compl_subset_compl.mpr h2)).trans h1

/-- **The cone limit at a good slice (lines 5915–5935 and 5950–5954) over its
children.** The age and the further subsequence come from tightness; the cone
family is restricted to that age and subsequence. -/
theorem codimTwoConeSliceLimitGen_of_children {n : ℕ}
    (hFam : CodimTwoConeFamilyStatementGen.{u} E n)
    (hTight : CodimTwoConeTightnessStatementGen.{u} E n)
    (hVol : CodimTwoConeLinkVolumeStatementGen.{u} E n)
    (hGrad : CodimTwoSliceGradientBoundStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n := by
  intro hE Y X y δ htol hδ hsplit hst hss
  obtain ⟨F⟩ := hFam hE Y X y δ htol hδ hsplit hst hss
  obtain ⟨a, ha, φ, hφ, htight⟩ :=
    hTight hE Y X y δ htol hδ hsplit hst hss F.subsequence F.strictMono
  obtain ⟨C, hC⟩ := hGrad hE Y X y htol hsplit
  have hmass := F.chart_tight ha hφ htight
  have hcard := hVol hE Y X y htol F a ha φ hφ hmass
  have hsub : StrictMono fun i => F.subsequence (φ i) := F.strictMono.comp hφ
  exact ⟨{
    subsequence := fun i => F.subsequence (φ i)
    strictMono := hsub
    entropy := F.entropy
    entropy_converges := F.entropy_converges.comp hφ.tendsto_atTop
    age := a
    age_mem := ha
    Link := F.Link
    fintype := F.fintype
    link_nonempty := F.link_nonempty
    link_card := hcard
    chart := fun i => F.chart (φ i) a
    chart_smooth := fun i b => F.chart_smooth (φ i) a b
    chart_injOn := fun K hK hKs => hφ.tendsto_atTop.eventually (F.chart_injOn a ha K hK hKs)
    coordinate_converges := fun b j => (F.coordinate_converges a ha b j).comp_subseq hφ
    potential_converges := fun b => (F.potential_converges a ha b).comp_subseq hφ
    mass := hmass
    gradient_bound := ⟨C, (hsub.tendsto_atTop.eventually hC).mono fun _ h => h a ha⟩ }⟩

/-! ## Generic `eq_vol_link` -/

/-- For `n ≤ 1` there are no generic bad rows. -/
theorem CodimTwoBadRowGen.not_finrank_le_one {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y)
    (hE : Module.finrank ℝ E = n) (hn : n ≤ 1) : False := by
  have hbad := X.bad
  rw [curvatureRadius_eq_top_of_finrank_le_one X.S (by rw [hE]; exact hn)] at hbad
  exact not_top_lt hbad

/-- Late slice measures at a fixed age `a > 0` are probability measures. -/
theorem CodimTwoBadRowGen.eventually_isProbabilityMeasure_slice {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, IsProbabilityMeasure ((X i).sliceMeasure ((X i).T - a)) := by
  have hpos : 0 < (a + 1)⁻¹ := by positivity
  filter_upwards [htol.eventually_lt_const hpos] with i hi
  set Z := X i
  have hε := Z.tolerance_mem
  have hstart : splittingStart Z.T Z.tolerance 1 ≤ Z.T - a := by
    have h1 : a + 1 < Z.tolerance⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hε.1]
      exact hi
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hlt : Z.T - a < Z.T := by linarith
  exact (Z.kernel (Z.T - a) Z.T hlt ((Icc_subset_Icc hstart le_rfl).trans Z.window)
    ).isProbabilityMeasure_conjugate le_rfl hlt.le le_rfl Z.p

/-- **`eq_vol_link` over the Gaussian half-space mass.** -/
theorem codimTwoConeLinkVolumeGen_of_gaussian {n : ℕ}
    (hHalf : CodimTwoConeGaussianHalfSpaceStatement n) :
    CodimTwoConeLinkVolumeStatementGen.{u} E n := by
  intro hE Y X y htol F a ha φ hφ htight
  have hn : 1 ≤ n := by
    by_contra h
    exact (X 0).not_finrank_le_one hE (by omega)
  set c : ℝ≥0∞ := (Fintype.card F.Link : ℝ≥0∞) with hc
  set G := codimTwoConeGaussian n F.entropy a
  have hprob := CodimTwoBadRowGen.eventually_isProbabilityMeasure_slice X htol
    (a := a) (by linarith [ha.1])
  have hprobF := F.strictMono.tendsto_atTop.eventually hprob
  -- every compact subset has cone mass at most one
  have hle (K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)))) (hK : IsCompact K)
      (hKs : K ⊆ {z | 0 < z.1}) : c * G K ≤ 1 :=
    le_of_tendsto (F.mass_converges a ha K hK hKs) (hprobF.mono fun _ h => prob_le_one)
  have hupper : c * G {z | 0 < z.1} ≤ 1 := by
    rw [← iUnion_codimTwoHalfSpaceBox, (monotone_codimTwoHalfSpaceBox _).measure_iUnion,
      ENNReal.mul_iSup]
    exact iSup_le fun m => hle _ (isCompact_codimTwoHalfSpaceBox _ m)
      (codimTwoHalfSpaceBox_subset _ m)
  have hlower : 1 ≤ c * G {z | 0 < z.1} := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨K, hK, hKs, hev⟩ := htight η hη
    have hlim := ((F.mass_converges a ha K hK hKs).comp hφ.tendsto_atTop).add
      (tendsto_const_nhds (x := ENNReal.ofReal η))
    have h1 : 1 ≤ c * G K + ENNReal.ofReal η := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hev, hφ.tendsto_atTop.eventually hprobF] with i hi hp
      calc (1 : ℝ≥0∞) = _ := measure_univ.symm
        _ ≤ _ := by
          rw [← union_compl_self (⋃ b, F.chart (φ i) a b '' K)]
          exact measure_union_le _ _
        _ ≤ _ := add_le_add le_rfl hi
    calc (1 : ℝ≥0∞) ≤ c * G K + ENNReal.ofReal η := h1
      _ ≤ c * G {z | 0 < z.1} + η := by
        rw [ENNReal.ofReal_coe_nnreal]
        gcongr
  have heq : c * G {z | 0 < z.1} = 1 := le_antisymm hupper hlower
  rw [hHalf hn F.entropy a (by linarith [ha.1]), hc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at heq
  rw [Real.exp_neg] at heq
  have hexp := Real.exp_pos F.entropy
  field_simp at heq
  linarith

/-- **`eq_vol_link`**, generic form, proved. -/
theorem codimTwoConeLinkVolumeGen (n : ℕ) : CodimTwoConeLinkVolumeStatementGen.{u} E n :=
  codimTwoConeLinkVolumeGen_of_gaussian (codimTwoConeGaussian_halfSpace n)

/-- **The generic cone limit at a good slice over the three remaining children.** -/
theorem codimTwoConeSliceLimitGen_of_open_children {n : ℕ}
    (hFam : CodimTwoConeFamilyStatementGen.{u} E n)
    (hTight : CodimTwoConeTightnessStatementGen.{u} E n)
    (hGrad : CodimTwoSliceGradientBoundStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_children hFam hTight (codimTwoConeLinkVolumeGen n) hGrad

end Gen

end RicciFlow.Bamler.Structure
