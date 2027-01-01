/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren

/-! # Child 4 of (3A): the final window, over pseudolocality and Shi

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294 (pseudolocality near the final time).

The frozen target is `WeakBckwdsDevForwardSlabFinalWindowStatement`
(`WeakBckwdsDevForwardSlabChildren.lean`). It is closed here over two children, both posed in
the context of the target (same binders, including the past smallness over every admissible
`V'`):

* **Child 4a** `WeakBckwdsDevFinalWindowCurvBoundStatement` (pseudolocality): some
  `τ₀ ∈ (0, 1)` and `C` with `|Rm| ≤ C` eventually on `[Tᵢ - τ₀, Tᵢ]` over the chart images of
  `closure V`.
* **Child 4b** `WeakBckwdsDevFinalWindowShiStatement` (Shi's local estimates): if every
  admissible `V'` has such a bound, then `|Rm|` is uniformly Lipschitz in time on a final
  window `[Tᵢ - τ₀, Tᵢ]` over the chart images of `closure V`.

`weakBckwdsDevForwardSlabFinalWindow_of_children` (proved here) chooses
`τ = min (τ₀ / 2) (η / (2 (C + 1)))`: the past smallness at the slice `Tᵢ - τ` (`t₂ = -τ`,
`η / 2`; `tᵢ ≤ Tᵢ - 1 < Tᵢ - τ`) plus the Lipschitz bound `C τ ≤ η / 2` give `|Rm| ≤ η` on
`[Tᵢ - τ, Tᵢ]`. The order of quantifiers is that of the target: `τ` after `V` and `η`, before
`j`.

Neither child is the endpoint radius floor of the limit (`CodimTwoWorldlineEndpointRadiusFloor`,
`WeakBckwdsDevSurvivalFloorExit`): both are curvature statements on the rows near their own
(regular) final times, not statements about worldlines of the limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child 4a: a curvature bound on a final window** (Bamler III, line 7294; Perelman's
pseudolocality, §10). In the context of child 4, there are `τ₀ ∈ (0, 1)` and `C` with
`|Rm| ≤ C` eventually on `[Tᵢ - τ₀, Tᵢ]` over the chart images of `closure V`.

*Why true (route).* `closure V` is compact in the open sector, so it keeps a distance `≥ 3r`
from the axis (`r ≤ 1` depending on `V`), and the cone metric is flat on the `3r`-neighbourhood
`V'` of `closure V`. At the slice `tᵢ` the charts are `(1 + o(1))`-bi-Lipschitz on `V'`
(`metric_converges`); the past smallness on `[tᵢ, Tᵢ + t₂]` over `V'` (Ricci small) keeps them
so up to `Tᵢ - (εr)²`, and the row balls `B(chart w, r)` stay inside the chart image of `V'`,
where `|Rm|` is small; so they are almost Euclidean (the argument of
`ChartsInitialGeometryStatementGen`). Pseudolocality at scale `r` from the time `Tᵢ - (εr)²`
(the rows are smooth up to `Tᵢ`, `WeakBckwdsRowHyps.regular`) bounds `|Rm| ≤ a / s + (εr)⁻²` at
the centres for `s ∈ (0, (εr)²]`; take `τ₀ = (εr)² / 2`, `C = 2a / (εr)² + (εr)⁻²`.

*Refute verdict.* Static flat rows: `|Rm| = 0`, holds with `C = 0`. `V` near the axis: `C`
and `τ₀` may depend on `V` (they come after `V`). Not trivial: a bound at the final time
`Tᵢ` itself is not given by the past smallness, which stops at `Tᵢ + t₂`, `t₂ < 0`; nor by
`hcurv`, which reaches only the time-`Tᵢ` ball of radius `10` about `x'ᵢ`. -/
def WeakBckwdsDevFinalWindowCurvBoundStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
  ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ →
  (∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' → IsCompact (closure V') →
    closure V' ⊆ L.sector θ₀ → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 → ∀ η : ℝ, 0 < η →
    ∀ᶠ j in atTop, ∀ w ∈ closure V', w ∈ L.domain (ξ j) ∧
      ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η) →
  ∃ τ₀ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ w ∈ closure V,
    ∀ s ∈ Icc ((X (L.subsequence (ξ j))).time - τ₀) (X (L.subsequence (ξ j))).time,
      weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ C

variable (E) in
/-- **Child 4b: Shi's local estimates on the final window** (Shi, JDG 30 (1989); Chow–Lu–Ni,
Theorem 14.16). In the context of child 4, if every admissible `V'` has a curvature bound on
some final window (the conclusion of child 4a for `V'`), then `|Rm|` is uniformly Lipschitz in
time, with a constant `C ≥ 0`, on some final window `[Tᵢ - τ₀, Tᵢ]`, `τ₀ ∈ (0, 1)`, over the
chart images of `closure V`.

*Why true (route).* Take an admissible `V' ⊇` the `2r`-neighbourhood of `closure V` in the
flat sector (`r` from the distance to the axis) and its bound `|Rm| ≤ C'` on `[Tᵢ - τ₁, Tᵢ]`.
The metrics on the chart image of `V'` are uniformly equivalent over `[tᵢ, Tᵢ]` (Ricci small on
the past slab, bounded on the final window), so the parabolic neighbourhoods
`B_{g(Tᵢ - τ₁)}(chart w, ρ) × [Tᵢ - τ₁, Tᵢ]`, `ρ > 0` uniform, lie where `|Rm| ≤ C'`. Shi's
local estimate bounds `|∇Rm|, |∇²Rm|` on `[Tᵢ - τ₁ / 2, Tᵢ]` at `chart w`; then
`|∂ₛ Rm| ≤ C(|∇²Rm| + |Rm|²)` and `|∂ₛ g| = 2|Ric|` make `s ↦ |Rm|_{g(s)}` Lipschitz there,
uniformly in `i` and `w`; `τ₀ = τ₁ / 2`.

*Refute verdict.* Static flat rows: `|Rm| = 0`, any `C ≥ 0`. The binder is not vacuous and
not the conclusion: it gives `C⁰` bounds, the conclusion a modulus in time. `τ₀` and `C` come
after `V`, before `j`. -/
def WeakBckwdsDevFinalWindowShiStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
  ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ →
  (∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' → IsCompact (closure V') →
    closure V' ⊆ L.sector θ₀ → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 → ∀ η : ℝ, 0 < η →
    ∀ᶠ j in atTop, ∀ w ∈ closure V', w ∈ L.domain (ξ j) ∧
      ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η) →
  (∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' → IsCompact (closure V') →
    closure V' ⊆ L.sector θ₀ →
    ∃ τ₀ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ w ∈ closure V',
      ∀ s ∈ Icc ((X (L.subsequence (ξ j))).time - τ₀) (X (L.subsequence (ξ j))).time,
        weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ C) →
  ∃ τ₀ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ w ∈ closure V,
    ∀ s ∈ Icc ((X (L.subsequence (ξ j))).time - τ₀) (X (L.subsequence (ξ j))).time,
    ∀ s' ∈ Icc ((X (L.subsequence (ξ j))).time - τ₀) (X (L.subsequence (ξ j))).time,
      weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤
        weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s' (L.chart (ξ j) w) + C * |s - s'|

/-! ## The closure -/

/-- **Child 4 (`WeakBckwdsDevForwardSlabFinalWindowStatement`) over children 4a and 4b.**
Child 4a for every admissible `V'` feeds child 4b; with its window `τ₀` and Lipschitz constant
`C`, take `τ = min (τ₀ / 2) (η / (2 (C + 1)))`. At the slice `Tᵢ - τ` the past smallness gives
`|Rm| ≤ η / 2`, and on `[Tᵢ - τ, Tᵢ]` the Lipschitz bound adds at most `C τ ≤ η / 2`. -/
theorem weakBckwdsDevForwardSlabFinalWindow_of_children
    (hA : WeakBckwdsDevFinalWindowCurvBoundStatement.{u} E)
    (hB : WeakBckwdsDevFinalWindowShiStatement.{u} E) :
    WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hpast η hη
  obtain ⟨τ₀, hτ₀, C, hC0, hosc⟩ := hB n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ θ₀
    x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub hpast
    (fun V' hV'o hV'c hx₀' hcl' hsub' => hA n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ
      θ₀ x₀ z hsec hz hch hcurv V' hV'o hV'c hx₀' hcl' hsub' hpast)
  have hC1 : 0 < C + 1 := by linarith
  have hC1' : C + 1 ≠ 0 := hC1.ne'
  have hq : 0 < η / (2 * (C + 1)) := by positivity
  set τ := min (τ₀ / 2) (η / (2 * (C + 1)))
  have hτpos : 0 < τ := lt_min (by linarith [hτ₀.1]) hq
  have hττ₀ : τ ≤ τ₀ / 2 := min_le_left _ _
  have hCτ : C * τ ≤ η / 2 := by
    have h1 : (C + 1) * τ ≤ (C + 1) * (η / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC1.le
    have h2 : (C + 1) * (η / (2 * (C + 1))) = η / 2 := by field_simp
    nlinarith
  refine ⟨τ, ⟨hτpos, by linarith [hτ₀.2]⟩, ?_⟩
  filter_upwards [hosc, hpast V hVo hVc hx₀ hcl hsub (-τ)
    ⟨by linarith [hτ₀.2], by linarith⟩ (η / 2) (by positivity)] with j hj1 hj2 w hw s hs
  have hT := ht (L.subsequence (ξ j))
  have hsm := (hj2 w hw).2 ((X (L.subsequence (ξ j))).time + -τ)
    ⟨by linarith [hT.1, hτ₀.2], le_rfl⟩
  have hl := hj1 w hw s ⟨by linarith [hs.1], hs.2⟩ ((X (L.subsequence (ξ j))).time + -τ)
    ⟨by linarith, by linarith⟩
  have habs : |s - ((X (L.subsequence (ξ j))).time + -τ)| ≤ τ :=
    abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hCa : C * |s - ((X (L.subsequence (ξ j))).time + -τ)| ≤ C * τ :=
    mul_le_mul_of_nonneg_left habs hC0
  linarith

end RicciFlow.Bamler.Structure
