/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowThm1550SubseqCompactnessSplit

/-! # (Lc-1) `LimitRowThm1550ChartBoundsStatement k` split: `C⁰`, interior estimates, transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345), first paragraph of the proof (TeX 5346–5348:
"standard local derivative estimates and `Prop_properties_splitting_map`").

(Lc-1) asks for `Thm1550ChartBounds D y`: uniform `C^r` bounds (and eventual smoothness) of the
chart reads of `yⁱ ∘ ψᵢ` on compacta of `ℛ_{(a,0)}`, in space-time charts and on chart slices.
The space-time part is assembled from three children; the slice part is a fourth:

* (Lc-1a) `LimitRowThm1550ChartC0BoundsStatement k`: the space-time reads are eventually bounded
  on compacta of the chart region of `ℛ_{(a,0)}` (`C⁰`; J226 `limitRowSplittingCoordBound`);
* (Lc-1b) `ChartParabolicInteriorEstimateStatement`: interior estimates for a sequence of linear
  parabolic equations `∂_σ u = Aʲˡ ∂_j ∂_l u + bʲ ∂_j u` on an open set of `ℝ × ℝᵐ` with
  coefficients bounded in every `C^r` and uniformly elliptic on compacta (Euclidean, generic);
* (Lc-1c) `LimitRowThm1550ChartParabolicStatement k`: the space-time reads solve such equations
  (`A = (ψᵢ^* gᵢ)⁻¹` in chart coordinates, `b` from its Christoffel symbols and `ψᵢ^* ∂_t - ∂_σ`),
  transferred through the fields of `D` (Bamler II Theorem 9.31);
* (Lc-1d) `LimitRowThm1550SliceBoundsStatement k`: the slice bounds, given the space-time bounds.

Glue: `limitRowThm1550ChartBounds_of_children`. No hypothesis here is `hstar`, B1 or
`NashRowOriginalRadius*`; the draft `LimitRowSplittingCoordBoundProof` is not imported.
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

/-! ## Uniformly parabolic families on an open set of `ℝ × ℝᵐ` -/

/-- **A sequence `uᵢ` of solutions of uniformly parabolic linear equations on `U`, locally**:
there are coefficients `Aᵢʲˡ, bᵢʲ` such that every compact `K ⊆ U` has an open neighbourhood
`V ⊆ U`, an ellipticity constant `λ > 0` and, for every `r`, a bound `B` with: eventually,
`uᵢ, Aᵢʲˡ, bᵢʲ` are `C^∞` on `V`, `∂_σ uᵢ = Σ Aᵢʲˡ ∂_j ∂_l uᵢ + Σ bᵢʲ ∂_j uᵢ` on `V`, the `r`-th
derivatives of the coefficients are `≤ B` on `V`, and `Σ Aᵢʲˡ vⱼ vₗ ≥ λ |v|²` on `V`. -/
def UniformParabolicFamilyOn {m : ℕ} (U : Set (ℝ × EuclideanSpace ℝ (Fin m)))
    (u : ℕ → ℝ × EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∃ (A : ℕ → Fin m → Fin m → ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (b : ℕ → Fin m → ℝ × EuclideanSpace ℝ (Fin m) → ℝ),
    ∀ K, IsCompact K → K ⊆ U → ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∃ lam : ℝ, 0 < lam ∧
      ∀ r : ℕ, ∃ B : ℝ, ∀ᶠ i in atTop,
        ContDiffOn ℝ ∞ (u i) V ∧ (∀ j l, ContDiffOn ℝ ∞ (A i j l) V) ∧
        (∀ j, ContDiffOn ℝ ∞ (b i j) V) ∧ ∀ q ∈ V,
          fderiv ℝ (u i) q (1, 0) =
            (∑ j, ∑ l, A i j l q * iteratedFDeriv ℝ 2 (u i) q
                ![(0, EuclideanSpace.single j 1), (0, EuclideanSpace.single l 1)]) +
              ∑ j, b i j q * fderiv ℝ (u i) q (0, EuclideanSpace.single j 1) ∧
          (∀ j l, ‖iteratedFDeriv ℝ r (A i j l) q‖ ≤ B) ∧
          (∀ j, ‖iteratedFDeriv ℝ r (b i j) q‖ ≤ B) ∧
          ∀ v : Fin m → ℝ, lam * ∑ j, v j ^ 2 ≤ ∑ j, ∑ l, A i j l q * v j * v l

/-- **Child (Lc-1b): interior estimates for uniformly parabolic families** (the "standard local
derivative estimates" of TeX 5346–5348, in Euclidean coordinates).

*TeX.* If `∂_σ uᵢ = Aᵢʲˡ ∂_j ∂_l uᵢ + bᵢʲ ∂_j uᵢ` on `U ⊆ ℝ × ℝᵐ` with `‖Aᵢ‖_{C^r}, ‖bᵢ‖_{C^r}`
bounded and `Aᵢ ≥ λ` on compacta, uniformly in `i`, and `uᵢ` is bounded on compacta, uniformly
in `i`, then every `∇^r uᵢ` (in space and time) is bounded on compacta, uniformly in `i`.
*Why true.* For `K ⊆ V` compact (`V` from the hypothesis) choose `δ > 0` with the closed
`δ`-neighbourhood `K_δ ⊆ V` (compact, `⊆ U`); `uᵢ` is bounded on `K_δ`. The interior Schauder
estimate on the parabolic cylinders `Q_δ(q) ⊆ K_δ`, `q ∈ K`, bounds `‖uᵢ‖_{C^{2,α}(Q_{δ/2})}` by
`C(λ, ‖A‖_{C^α}, ‖b‖_{C^α}, δ) sup |uᵢ|`; differentiating the equation in `z` and `σ`
(bootstrapping, `C^{r+2,α}` with `‖A‖_{C^{r,α}}, ‖b‖_{C^{r,α}}`, finitely many orders) bounds all
derivatives (Krylov, *Lectures on elliptic and parabolic equations in Hölder spaces*, Thm 8.11.1;
Lieberman, *Second order parabolic differential equations*, Thm 4.9). Time derivatives are
spatial ones through the equation.
*Paper check.* `m = 0`: the equation is `∂_σ uᵢ = 0`, so `uᵢ` is locally constant in `σ` and all
derivatives of order `≥ 1` vanish. Heat equation `A = δ`, `b = 0`, `uᵢ = u` a fixed caloric
function: bounded derivatives on compacta. Not vacuous.
*Size.* 300+ (analytic input: no Schauder theory in the library; a named input Prop). -/
def ChartParabolicInteriorEstimateStatement : Prop :=
  ∀ (m : ℕ) (U : Set (ℝ × EuclideanSpace ℝ (Fin m)))
    (u : ℕ → ℝ × EuclideanSpace ℝ (Fin m) → ℝ),
    UniformParabolicFamilyOn U u →
    (∀ K, IsCompact K → K ⊆ U → ∃ B : ℝ, ∀ᶠ i in atTop, ∀ q ∈ K, |u i q| ≤ B) →
    ∀ K, IsCompact K → K ⊆ U → ∀ r : ℕ, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ q ∈ K,
      ‖iteratedFDeriv ℝ r (u i) q‖ ≤ B

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The reads and the intermediate predicates -/

section Reads

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

open scoped Classical in
/-- The space-time read `(σ, z) ↦ yⁱ_l(T_i + σ, ψᵢ(c(c'⁻¹ z, σ)))` of `Thm1550ChartBounds`,
`0` off the chart times. -/
def thm1550ChartRead (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) (l : Fin k) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (i : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q' => if h : q'.1 ∈ c.times then
    y (φ i) l ((Z (φ i)).T + q'.1) (lrstSliceRead (D.map i) c c' q'.1 h q'.2) else 0

/-- **`C⁰` bounds of the space-time reads** on compacta of the chart region of `ℛ_{(a,0)}`. -/
def Thm1550ChartC0Bounds (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) : Prop :=
  ∀ (l : Fin k) (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact K →
      K ⊆ lrstChartRegion₀ c c' (thm1550Reg R.flow a) → ∃ B : ℝ,
      ∀ᶠ i in atTop, ∀ q ∈ K, |thm1550ChartRead D y l c c' i q| ≤ B

/-- **The space-time half of `Thm1550ChartBounds`**, through `thm1550ChartRead`. -/
def Thm1550ChartJointBounds (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) : Prop :=
  ∀ (l : Fin k) (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact K →
      K ⊆ lrstChartRegion₀ c c' (thm1550Reg R.flow a) → ∀ r : ℕ, ∃ B : ℝ,
      ∀ᶠ i in atTop, ∀ q ∈ K,
        ContDiffAt ℝ ∞ (thm1550ChartRead D y l c c' i) q ∧
        ‖iteratedFDeriv ℝ r (thm1550ChartRead D y l c c' i) q‖ ≤ B

/-- **The slice half of `Thm1550ChartBounds`** (verbatim). -/
def Thm1550ChartSliceBounds (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) : Prop :=
  ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
    ∀ (l : Fin k), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K ⊆ c'.target, IsCompact K → ∀ r : ℕ, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ContDiffAt ℝ ∞ (fun z' => y (φ i) l ((Z (φ i)).T + s)
        (D.map i (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)))) z ∧
      ‖iteratedFDeriv ℝ r (fun z' => y (φ i) l ((Z (φ i)).T + s)
        (D.map i (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)))) z‖ ≤ B

end Reads

/-! ## The children -/

variable (E) in
/-- **Child (Lc-1a): `C⁰` bounds of the space-time reads** (TeX 5346–5348,
`Prop_properties_splitting_map`).

*TeX.* For compact `K ⊂ ℛ_{(a,0)}`, `|yⁱ ∘ ψᵢ| ≤ C(K)` on `K` for large `i`.
*Why true.* The chart image `K̂` of a compact `K` of chart coordinates is a compact subset of
`ℛ_{(a,0)} ⊆ ℛ*` (`thm1550Reg_subset_limitRowStar (limitRowRegularStar E)`), eventually inside
`D.domain i` (`D.exhausts`). On `K̂`, `D.density_lower` gives a uniform floor of the conjugate
kernel `K(pᵢ, Tᵢ; ψᵢ x, Tᵢ + t(x))`, hence (Gaussian upper bound) a uniform bound on the
`P*`/`W₁`-distance of `(ψᵢ x, Tᵢ + t(x))` from the pole; `IsStrongSplittingMap.mean` and the Gram
bound give `|yⁱ| ≤ C(Y)(1 + d)` (the HE control of J226 `limitRowSplittingCoordBound`,
`LimitRowSplittingCoordBoundGenProof.lean`, all `k`). `t(x) ∈ (a, 0)` eventually lies in the
splitting band since `εᵢ → 0`.
*Paper check.* Flat `ℝⁿ` rows, linear `yⁱ`, `D.map = id`: the reads are affine with fixed
coefficients, bounded on compacta. Not vacuous.
*Size.* 80–150 (from J226 once `ψᵢ x` is shown to converge within `C` to `x`, or from
`D.density_lower` and the HE control directly). -/
def LimitRowThm1550ChartC0BoundsStatement (k : ℕ) : Prop :=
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
      Thm1550ChartC0Bounds D y

variable (E) in
/-- **Child (Lc-1c): the space-time reads solve uniformly parabolic equations** (transfer of
`□ yⁱ = 0` through `D`, Bamler II Theorem 9.31 fields only).

*TeX.* In chart coordinates `(σ, z)`, `uᵢ = yⁱ_l ∘ ψᵢ` solves `∂_σ uᵢ = Δ_{hᵢ} uᵢ + Wᵢ · ∇uᵢ` with
`hᵢ = ψᵢ^* gᵢ → g` and `Wᵢ → 0` in `C^∞_loc`.
*Why true.* Take `Aᵢ = hᵢ⁻¹` (matrix inverse of `lrstRowMetricCoord`, junk where singular) and
`bᵢʲ = -hᵢᵏˡ Γᵢʲ_kl + hᵢʲᵏ τᵢ,k` with `τᵢ = lrstTimeCoord`. For compact `K` of the region take an
open `V ⊇ K` with compact closure `K' ⊆` region; `K'` maps into `ℛ_{(a,0)} ⊆ ℛ*`
(`thm1550Reg_subset_limitRowStar (limitRowRegularStar E)`), eventually into `D.domain i`
(`D.exhausts`), so `uᵢ` is `C^∞` on `V` (`D.joint_smooth`, `IsStrongSplittingMap.smooth`). By
`D.joint_metric`, `hᵢ → ` the chart metric in `C^∞` on `K'`: eventually `hᵢ` is invertible
(so the slices of `ψᵢ` are local diffeomorphisms, `D.dim_eq`), `Aᵢ, bᵢ` have uniform `C^r`
bounds, and `Aᵢ ≥ λ` (`λ⁻¹` bounds the limit metric on `K'`); `D.time_vector` gives `τᵢ → 0`.
With `∂_t yⁱ = Δ_{gᵢ} yⁱ` (`IsStrongSplittingMap.heat`, the band eventually contains
`Tᵢ + (a, 0)`), the chain rule `∂_σ uᵢ = (∂_t yⁱ) ∘ ψᵢ + dyⁱ(∂_σ ψᵢ)` and
`Δ_{gᵢ} yⁱ ∘ ψᵢ = Δ_{hᵢ} uᵢ` give the equation on `V`.
*Paper check.* Flat rows, `D.map = id`: `Aᵢ = δ`, `bᵢ = 0`, the reads are caloric. Not vacuous.
*Size.* 250+ (coordinate Laplacian of a pull-back metric, matrix-inverse smoothness, the time
term); split next: (V) the neighbourhood and eventual smoothness, (E) the equation, (B) the
coefficient bounds and ellipticity. -/
def LimitRowThm1550ChartParabolicStatement (k : ℕ) : Prop :=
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
      ∀ (l : Fin k) (c : R.flow.RegularChart),
        ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        UniformParabolicFamilyOn (lrstChartRegion₀ c c' (thm1550Reg R.flow a))
          (thm1550ChartRead D y l c c')

variable (E) in
/-- **Child (Lc-1d): the slice bounds, given the space-time bounds** (TeX 5346–5348).

*TeX.* For a chart slice at `s` inside `ℛ_{(a,0)}` and compact `K` of its chart, the slice reads
`z ↦ yⁱ_l(Tᵢ + s, ψᵢ(c(c'⁻¹ z, s)))` are eventually `C^∞` on `K` with bounded `C^r` norms.
*Why true.* Smoothness: `{c(c'⁻¹ z, s) : z ∈ K}` is a compact subset of `ℛ_{(a,0)} ⊆ ℛ*`,
eventually in the open `D.domain i` (`D.exhausts`), so `D.slice_smooth` and
`IsStrongSplittingMap.smooth` apply near `K`. Bounds: if `s ∈ interior c.times`, `{s} × K` is
a compact subset of `lrstChartRegion₀ c c' (thm1550Reg R.flow a)` and the slice read is the
space-time read composed with `z ↦ (s, z)`, so the space-time bounds bound it. If `s` is an end
point of `c.times` (`s < 0`), cover `{c(c'⁻¹ z, s)}` by finitely many regular charts whose times
contain `s` in their interior (`ℛ` is open in space-time, `I = (-∞, 0]`) and compose with the
smooth, `i`-independent slice transition maps; alternatively bound `∇^r yⁱ` on the row by the
row interior estimates on the parabolic balls of `D.radius_lower` and transfer through
`D.slice_metric`.
*Paper check.* Flat rows, linear `yⁱ`, `D.map = id`: affine slice reads. Not vacuous.
*Size.* 120–200 (split next: interior times / end-point times). -/
def LimitRowThm1550SliceBoundsStatement (k : ℕ) : Prop :=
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
      Thm1550ChartJointBounds D y → Thm1550ChartSliceBounds D y

/-! ## The glue -/

/-- **(Lc-1) over (Lc-1a), (Lc-1b), (Lc-1c) and (Lc-1d)**, every `k`. -/
theorem limitRowThm1550ChartBounds_of_children {k : ℕ}
    (hA : LimitRowThm1550ChartC0BoundsStatement.{u} E k)
    (hB : ChartParabolicInteriorEstimateStatement)
    (hC : LimitRowThm1550ChartParabolicStatement.{u} E k)
    (hD : LimitRowThm1550SliceBoundsStatement.{u} E k) :
    LimitRowThm1550ChartBoundsStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D
  have hJ : Thm1550ChartJointBounds D y := by
    intro l c c' hc' K hK hKsub r
    have hfam := hC Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D l c c' hc'
    have hC0 := hA Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D l c c' hc'
    obtain ⟨B, hBK⟩ := hB c.dim _ _ hfam hC0 K hK hKsub r
    obtain ⟨A, b, hloc⟩ := hfam
    obtain ⟨V, hVo, hKV, -, lam, -, hV⟩ := hloc K hK hKsub
    obtain ⟨B', hB'⟩ := hV 0
    refine ⟨B, (hBK.and hB').mono fun i hi q hq => ⟨?_, hi.1 q hq⟩⟩
    exact hi.2.1.contDiffAt (hVo.mem_nhds (hKV hq))
  exact And.intro hJ (hD Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D hJ)

end RicciFlow.Bamler.Structure
