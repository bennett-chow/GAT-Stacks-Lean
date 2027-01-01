/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550TimeInvariantProof

/-! # (L-c) `LimitRowThm1550SubseqCompactnessStatement k` split: bounds and extraction

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345), first paragraph of the proof (TeX 5346–5348:
"standard local derivative estimates and `Prop_properties_splitting_map`").

(L-c) asks, for glued maps `D` of a window and any subsequence `κ`, for a further subsequence
`κ ∘ ρ` and `y∞` with `Thm1550Converges D y (κ ∘ ρ) y∞`. The two steps of the source proof are
the two children, joined through the predicate `Thm1550ChartBounds D y` (uniform `C^r` bounds of
the chart reads of `yⁱ ∘ ψᵢ` on compacta of `ℛ_{(a,0)}`, in space-time and on chart slices):

* (Lc-1) `LimitRowThm1550ChartBoundsStatement k`: the bounds hold (interior parabolic estimates
  for `□ yⁱ = 0` transported through `D`);
* (Lc-2) `LimitRowThm1550ExtractionStatement k`: from the bounds, along any `κ`, a diagonal
  Arzelà–Ascoli extraction gives `ρ` and `y∞`.

Glue: `limitRowThm1550SubseqCompactness_of_children`; corollaries (b-lines-Gen)/(b-lines) over
(Lc-1), (Lc-2) and (L-t1) `Thm1550LimitHeatEquationStatement` (J257). No hypothesis here is
`hstar`, B1 or `NashRowOriginalRadius*`; the draft `LimitRowSplittingCoordBoundProof` is not
imported.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The bounds predicate -/

section Bounds

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

open scoped Classical in
/-- **Uniform `C^r` bounds of the chart reads of `yⁱ ∘ ψᵢ` on compacta of `ℛ_{(a,0)}`**, along
the whole sequence `φ` (hence along every subsequence):

* space-time: in every regular chart `c` and atlas chart `c'` of its carrier, on every compact
  set `K` of chart coordinates `(σ, z)` in `lrstChartRegion₀ c c' (thm1550Reg R.flow a)`, the
  read `(σ, z) ↦ yⁱ_l(T_i + σ, ψᵢ(c(c'⁻¹ z, σ)))` (the read of `Thm1550Converges`) is eventually
  `C^∞` at the points of `K` with `r`-th derivative bounded by one constant, for every `r`;
* slices: in every regular chart whose slice at `s` lies in `ℛ_{(a,0)}`, the slice read
  `z ↦ yⁱ_l(T_i + s, ψᵢ(c(c'⁻¹ z, s)))` has the same property on compacta of `c'.target`. -/
def Thm1550ChartBounds (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) : Prop :=
  (∀ (l : Fin k) (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact K →
      K ⊆ lrstChartRegion₀ c c' (thm1550Reg R.flow a) → ∀ r : ℕ, ∃ B : ℝ,
      ∀ᶠ i in atTop, ∀ q ∈ K,
        ContDiffAt ℝ ∞ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
          if h : q'.1 ∈ c.times then
            y (φ i) l ((Z (φ i)).T + q'.1) (lrstSliceRead (D.map i) c c' q'.1 h q'.2)
          else 0) q ∧
        ‖iteratedFDeriv ℝ r (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
          if h : q'.1 ∈ c.times then
            y (φ i) l ((Z (φ i)).T + q'.1) (lrstSliceRead (D.map i) c c' q'.1 h q'.2)
          else 0) q‖ ≤ B) ∧
  ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
    ∀ (l : Fin k), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K ⊆ c'.target, IsCompact K → ∀ r : ℕ, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ContDiffAt ℝ ∞ (fun z' => y (φ i) l ((Z (φ i)).T + s)
        (D.map i (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)))) z ∧
      ‖iteratedFDeriv ℝ r (fun z' => y (φ i) l ((Z (φ i)).T + s)
        (D.map i (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)))) z‖ ≤ B

end Bounds

/-! ## The children -/

variable (E) in
/-- **Child (Lc-1): uniform local derivative bounds of the splitting maps through `D`** (TeX
5346–5348, "standard local derivative estimates and `Prop_properties_splitting_map`").

*TeX.* For compact `K ⊂ ℛ_{(a,0)}` and every `r`, `‖∇^r (yⁱ ∘ ψᵢ)‖ ≤ C(K, r)` for large `i`, in
space-time and on slices.
*Why true.* (C⁰) the coordinates are locally bounded at regular points of negative time along
every subsequence (`limitRowSplittingCoordBound`, J226, proved for all `k`; equivalently the
moments 12.21 and the kernel floor `D.density_lower`). (C^r) the curvature-radius floor
`D.radius_lower` gives parabolic neighbourhoods of uniform size around `ψᵢ(K)` in the rows, on
which `□ yⁱ = 0` (`IsStrongSplittingMap.heat`, band `[T_i - εᵢ⁻¹, T_i]` eventually containing
`T_i + [t(K), 0)`) and `|Rm| ≤ r⁻²`; Shi's estimates and interior parabolic Schauder estimates
bound all space-time derivatives of `yⁱ` there by its `C⁰` norm; the `C^∞` convergence
`ψᵢ^* g_i → g` (`D.joint_metric`, `D.slice_metric`) and `ψᵢ^* ∂_t → ∂_t` (`D.time_vector`)
transfer the bounds to the chart reads. Smoothness: `D.joint_smooth`, `D.slice_smooth`,
`IsStrongSplittingMap.smooth`, and `D.exhausts` (the chart image of `K` is eventually in
`D.domain i`).
*Paper check.* Flat `ℝⁿ` rows, linear `yⁱ`, `D.map = id`: the reads are affine with fixed
coefficients, so bounded. Not vacuous: the hypotheses hold for flat rows.
*Size.* 300+ (split next: (C⁰) from J226, (C^r) row interior estimates on parabolic balls,
(T) transfer through `D` in one chart). No Bamler II input beyond the fields of `D`
(Theorem 9.31). -/
def LimitRowThm1550ChartBoundsStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      Thm1550ChartBounds D y

variable (E) in
/-- **Child (Lc-2): diagonal Arzelà–Ascoli extraction over `ℛ_{(a,0)}`** (TeX 5346–5348,
"after passing to a subsequence").

*TeX.* Uniform `C^r` bounds on compacta of `ℛ_{(a,0)}` give, along any subsequence, a further
subsequence with `yⁱ ∘ ψᵢ → y∞` in `C^∞_loc(ℛ_{(a,0)})`.
*Why true.* The slices of `R.flow` are separable (`MetricFlow.separable`) and regular charts are
open embeddings (`RegularChart.isOpenEmbedding`); every point of `ℛ_{(a,0)}` lies in a regular
chart whose times are a neighbourhood of its time (`I = (-∞, 0]`, times `< 0`). So a countable
set `Q ⊂ ℛ_{(a,0)}` (countable dense subsets of the slices at rational times, read in countably
many charts) is dense in every chart region. The `C¹` bounds make the reads equicontinuous; a
diagonal over `Q` (`exists_countable_indexed_finite_order_subsequence_of_eventual_regularity`)
gives `ρ` with pointwise convergence on `Q`, hence on `ℛ_{(a,0)}`; set `y∞` to the pointwise
limit (so the chart reads of `y∞` are automatically consistent across charts). Then chart by
chart, the subsequence principle of step 4 of `exists_coordinateLimit_of_bounds` (every further
subsequence has a `C^p`-convergent one, whose limit is `y∞` by uniqueness) gives the `C^∞`
convergence on compacta, jointly and on slices; the slice limits are `C^∞` as limits with all
derivatives converging. Generic analysis; no Bamler II input.
*Paper check.* Flat rows, linear `yⁱ`, `D.map = id`: `ρ = id`, `y∞ = yⁱ`. Not vacuous.
*Size.* 250–350 (port of `exists_coordinateLimit_of_bounds` from one σ-compact manifold to the
family of regular charts; split next: (Q) countable dense set, (P) pointwise diagonal, (S) the
subsequence principle in one chart, joint and slice). -/
def LimitRowThm1550ExtractionStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      Thm1550ChartBounds D y → ∀ κ : ℕ → ℕ, StrictMono κ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ yinf : Fin k → R.flow.SpaceTime → ℝ,
        Thm1550Converges D y (κ ∘ ρ) yinf

/-! ## The glue -/

/-- **(L-c) over (Lc-1) and (Lc-2)**, every `k`. -/
theorem limitRowThm1550SubseqCompactness_of_children {k : ℕ}
    (hB : LimitRowThm1550ChartBoundsStatement.{u} E k)
    (hX : LimitRowThm1550ExtractionStatement.{u} E k) :
    LimitRowThm1550SubseqCompactnessStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D κ hκ
  exact hX Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D
    (hB Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D) κ hκ

/-- **(b-lines-Gen) over (Lc-1), (Lc-2) and (L-t1)**, every `n` and `k` ((L-h1) is proved). -/
theorem limitRowTiedLinesOfTieGen_of_boundsExtraction_heatEquation {n k : ℕ}
    (hB : LimitRowThm1550ChartBoundsStatement.{u} E k)
    (hX : LimitRowThm1550ExtractionStatement.{u} E k)
    (hHeat : Thm1550LimitHeatEquationStatement.{u} E k) :
    LimitRowTiedLinesOfTieStatementGen.{u} E n k :=
  limitRowTiedLinesOfTieGen_of_compactness_heatEquation
    (limitRowThm1550SubseqCompactness_of_children hB hX) hHeat

/-- **(b-lines) at `n = 4` over (Lc-1), (Lc-2) and (L-t1)** at `k = 2`. -/
theorem limitRowTiedLinesOfTie_of_boundsExtraction_heatEquation
    (hB : LimitRowThm1550ChartBoundsStatement.{u} E 2)
    (hX : LimitRowThm1550ExtractionStatement.{u} E 2)
    (hHeat : Thm1550LimitHeatEquationStatement.{u} E 2) :
    LimitRowTiedLinesOfTieStatement.{u} E :=
  limitRowTiedLinesOfTie_of_compactness_heatEquation
    (limitRowThm1550SubseqCompactness_of_children hB hX) hHeat

end RicciFlow.Bamler.Structure
