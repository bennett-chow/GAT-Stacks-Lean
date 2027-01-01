/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransition
import RicciFlow.Analysis.Manifold.CenterOfMassParamGram
import RicciFlow.Analysis.Manifold.CenterOfMassParamConvProved

/-! # The centre-of-mass construction over five children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps; Hamilton 1995, *A compactness property for
solutions of the Ricci flow*, §4 (centre of mass of nearby maps).

`limitRowGlueCenter_of_children` proves `LimitRowGlueCenterStatement E`
(`LimitRowGlueCenter.lean`) from five named children:

1. `LimitRowGlueTransitionStatement E` (existing; the transitions `τ^{αβ}_k → id` and the Gram
   matrices `(ψ^α_k)^* g_k → g^∞` in every chart);
2. `LimitRowGlueChartGramSymmPosStatement`: the chart Gram matrices `lrstChartGram` are
   symmetric and positive definite on the chart target;
3. `LimitRowGlueCenterChartConsistencyStatement E`: the centres of mass of two charts (of two
   members) give the same point of `M_k`, eventually on compacta;
4. `LimitRowGlueCenterPerChartStatement E`: a partition of unity on `ℛ*` subordinate to the
   atlas whose chart reads satisfy the weight hypotheses of G2 in every chart (`LrgccWeights`);
5. `LimitRowGlueCenterFieldsStatement E`: from chartwise centre families that are eventually
   smooth, tend to `Prod.snd` in `C^∞` and agree across charts, the data
   `LimitRowGlueCenterData`.

The assembly applies the proved G2 (`paramCenterOfMassConvergence`, through
`paramCenterOfMassConvergence_of_gram`) in every chart `(α, c, c')`, with
`Ω = lrstChartRegion₀ c c' W_α`, the metrics `gramToBilin (lrstGram ψ^α_k)`, the limit
`gramToBilin (lrstChartGram)` (a coordinate metric by children 1 and 2), the point maps
`τ_β = lrgcRead τ^{αβ}_k` on `W_β = lrstChartRegion₀ c c' (W_α ∩ W_β)` (child 1), and the
weights of child 4. The centre families are chosen once (`choose`), and the same families are
passed to children 3 and 5.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Chart reads and the chartwise predicates -/

section Reads

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The chart read `(σ, z) ↦ w(c(c'⁻¹ z, σ))` of a space-time function `w` (`0` off the chart
times). -/
def lrgccWeightRead (w : F.SpaceTime → ℝ) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => lrstChartFun c w q.1 (c'.symm q.2)

/-- The chart region is monotone in the space-time set. -/
private theorem lrgcc_region_mono (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S S' : Set F.SpaceTime} (h : S ⊆ S') :
    lrstChartRegion₀ c c' S ⊆ lrstChartRegion₀ c c' S' :=
  fun _ hq => ⟨hq.1, hq.2.1, fun hs => h (hq.2.2 hs)⟩

/-- The chart region over an open set of space-time is open. -/
private theorem lrgcc_isOpen_region (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

end Reads

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Predicates

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- **Chartwise weights.** The chart reads of a family `lam β` of space-time functions satisfy,
in every chart `(c, c')` and over every member `α`, the weight hypotheses of G2
(`ParamCenterOfMassConvergenceStatement`) on `Ω = lrstChartRegion₀ c c' W_α`, with
`W_β = lrstChartRegion₀ c c' (W_α ∩ W_β)` and `S = Ω`: smooth and nonnegative on `Ω`, relative
support in `W_β`, locally finite supports, and sum `1`. A predicate, not a hypothesis. -/
def LrgccWeights (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (lam : A.ι → R.flow.SpaceTime → ℝ) : Prop :=
  ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ α,
    (∀ β, ContDiffOn ℝ ∞ (lrgccWeightRead (lam β) c c') (lrstChartRegion₀ c c' (A.dom α))) ∧
    (∀ β, ∀ q ∈ lrstChartRegion₀ c c' (A.dom α), 0 ≤ lrgccWeightRead (lam β) c c' q) ∧
    (∀ β, lrstChartRegion₀ c c' (A.dom α) ∩ closure (lrstChartRegion₀ c c' (A.dom α) ∩
        Function.support (lrgccWeightRead (lam β) c c')) ⊆
      lrstChartRegion₀ c c' (A.dom α ∩ A.dom β)) ∧
    (∀ q ∈ lrstChartRegion₀ c c' (A.dom α), ∃ N ∈ 𝓝 q,
      {β | (N ∩ Function.support (lrgccWeightRead (lam β) c c')).Nonempty}.Finite) ∧
    ∀ q ∈ lrstChartRegion₀ c c' (A.dom α), ∑ᶠ β, lrgccWeightRead (lam β) c c' q = 1

/-- **Chartwise centre of mass.** `Θ` is, on compacta of `Ω = lrstChartRegion₀ c c' W_α` and
for large `k`, the unique minimiser on a ball `B(z, r)` of the energy
`y ↦ ½ ∑ᶠ β, λ_β(σ, z) d_k(y, τ^{αβ}_k(σ, z))²`, where `d_k` is the length distance in the
slice `Ω_σ` of the metric `(ψ^α_k)^* g_k(T_k + σ)` (`gramToBilin` of `lrstGram`) and `τ^{αβ}_k`
is read through the chart (`lrgcRead`). This is the first conclusion of G2 for the chart data.
A predicate, not a hypothesis. -/
def LrgccIsCentre (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (T : LimitRowGlueTransition A) (lam : A.ι → R.flow.SpaceTime → ℝ) (α : A.ι)
    (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (Θ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)) : Prop :=
  ∀ K ⊆ lrstChartRegion₀ c c' (A.dom α), IsCompact K → ∃ r : ℝ, 0 < r ∧
    ∀ᶠ k in atTop, ∀ q ∈ K, Θ k q ∈ Metric.ball q.2 r ∧ ∀ y ∈ Metric.ball q.2 r,
      (IsMinOn (coordCenterEnergy {x | (q.1, x) ∈ lrstChartRegion₀ c c' (A.dom α)}
          (fun x => gramToBilin (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)))
            (lrstGram (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c' (q.1, x)))
          (fun β => lrgccWeightRead (lam β) c c' q)
          (fun β => lrgcRead ((T.trans α β).map k) c c' q)) (Metric.ball q.2 r) y ↔
        y = Θ k q)

/-- **Two chartwise centre families agree in `M_k`.** For every compact set `Q` of pairs of
chart coordinates `(q₁, q₂)`, `q₁` over `W_α` in `(c, c')` and `q₂` over `W_{α₂}` in
`(c₂, c₂')`, naming the same space-time point, for large `k` the points
`ψ^α_k(c(c'⁻¹ Θ₁_k q₁, σ))` and `ψ^{α₂}_k(c₂(c₂'⁻¹ Θ₂_k q₂, σ))` of `M_k` coincide. A predicate,
not a hypothesis. -/
def LrgccCentresAgree (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (Θ₁ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim))
    (α₂ : A.ι) (c₂ : R.flow.RegularChart)
    (c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim)))
    (Θ₂ : ℕ → ℝ × EuclideanSpace ℝ (Fin c₂.dim) → EuclideanSpace ℝ (Fin c₂.dim)) : Prop :=
  ∀ Q : Set ((ℝ × EuclideanSpace ℝ (Fin c.dim)) × (ℝ × EuclideanSpace ℝ (Fin c₂.dim))),
    IsCompact Q →
    (∀ p ∈ Q, p.1 ∈ lrstChartRegion₀ c c' (A.dom α) ∧
      p.2 ∈ lrstChartRegion₀ c₂ c₂' (A.dom α₂) ∧
      ∀ (h₁ : p.1.1 ∈ c.times) (h₂ : p.2.1 ∈ c₂.times),
        c.toSpaceTime (c'.symm p.1.2, ⟨p.1.1, h₁⟩) =
          c₂.toSpaceTime (c₂'.symm p.2.2, ⟨p.2.1, h₂⟩)) →
    ∀ᶠ k in atTop, ∀ p ∈ Q, ∀ (h₁ : p.1.1 ∈ c.times) (h₂ : p.2.1 ∈ c₂.times),
      A.map α k (c.toSpaceTime (c'.symm (Θ₁ k p.1), ⟨p.1.1, h₁⟩)) =
        A.map α₂ k (c₂.toSpaceTime (c₂'.symm (Θ₂ k p.2), ⟨p.2.1, h₂⟩))

end Predicates

/-! ## The children -/

/-- **Child 2 (chart Gram matrices are metrics).** For a regular chart `c` of a metric flow and
a chart `c'` of its carrier, at every `q` with `q.2 ∈ c'.target` the Gram matrix
`lrstChartGram c c' q = (g'_σ(dc'⁻¹ eᵢ, dc'⁻¹ eⱼ)(c'⁻¹ z))` is symmetric and positive definite.

*Why true.* `c.metric σ` is a Riemannian metric (symmetric, positive definite) for every `σ`,
and for `c'` in the atlas, `mfderiv c'.symm z` is injective at `z ∈ c'.target` (its composite
with `mfderiv c'` is the identity), so `∑ xᵢ Gᵢⱼ xⱼ = g'_σ(dc'⁻¹ v, dc'⁻¹ v) > 0` for
`v = ∑ xᵢ eᵢ ≠ 0`. Estimated 80-200 lines. -/
def LimitRowGlueChartGramSymmPosStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (c : F.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ q : ℝ × EuclideanSpace ℝ (Fin c.dim), q.2 ∈ c'.target →
      (∀ i j, lrstChartGram c c' q i j = lrstChartGram c c' q j i) ∧
      ∀ x : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ, x ≠ 0 →
        0 < ∑ i, ∑ j, x i * lrstChartGram c c' q i j * x j

variable (E) in
/-- **Child 4 (chartwise weights; the per-chart input of G2).** In the situation of the core,
over every local atlas there is a family of weights `lam β` whose chart reads satisfy the weight
hypotheses of G2 in every chart (`LrgccWeights`).

*Why true.* `R.flow` is `H`-concentrated (`(hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated`), so
its regular charts are smoothly compatible (`IsHConcentrated.transitionsTimeIndependent`) and
`ℛ*` is an open set of the regular part spacetime `IsHConcentrated.regularPartSpacetime`, second
countable and Hausdorff; `regularPartPartitionOfUnity` (proved) gives a smooth locally finite
partition of unity on `ℛ*` subordinate to the `W_β` (closure in `ℛ*`). Read through `(c, c')`
over `Ω = lrstChartRegion₀ c c' W_α` (interior chart times, so the read is smooth by
compatibility), the weights stay smooth and nonnegative, the relative support lands in
`W_α ∩ W_β` (`Ω ⊆` the region over `W_α`, and the chart point map is continuous), local
finiteness pulls back by continuity, and the sum is `1` since `W_α ⊆ ℛ*`. Estimated 400-600
lines. -/
def LimitRowGlueCenterPerChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∃ lam : A.ι → R.flow.SpaceTime → ℝ, LrgccWeights A lam

variable (E) in
/-- **Child 3 (chart consistency of the centres of mass).** In the situation of the core, over
every local atlas, for every transition datum `T` and chartwise weights `lam`: if `Θ₁` is a
chartwise centre family for `(α, c, c')` (`LrgccIsCentre`) tending to `Prod.snd` in `C^∞` on
compacta, and likewise `Θ₂` for `(α₂, c₂, c₂')`, then the two families agree in `M_k`
(`LrgccCentresAgree`), eventually on compacta of matched coordinate pairs.

*Why true.* Let `χ_k = c₂' ∘ c₂⁻¹ ∘ τ^{α₂α}_k ∘ c ∘ c'⁻¹` on the slice. By `map_eq` of `T`,
`ψ^{α₂}_k ∘ τ^{α₂α}_k = ψ^α_k` near the compact set, so `χ_k` is a local isometry between the
two pulled-back metrics, and `χ_k(τ^{αβ}_k q₁) = τ^{α₂β}_k q₂` for the finitely many active `β`
(`ψ^{α₂}_k` is injective on compacta, `eventually_injOn`). For points of a small ball the
confined slice distances are local (`coordEDistLocal`, uniform metric bounds from `T.gram`),
so the distance bridge `coordEDist_eq_of_isometricOn` /
`coordCenterEnergy_eq_of_isometricOn` gives `E₁(y) = E₂(χ_k y)` near the cluster. Both centres
tend to the cluster (`Prod.snd`), so `χ_k Θ₁` lies in the `r₂`-ball and `χ_k⁻¹ Θ₂` in the
`r₁`-ball; then `E₁(χ_k⁻¹ Θ₂) = E₂(Θ₂) ≤ E₂(χ_k Θ₁) = E₁(Θ₁)`, and uniqueness gives
`Θ₂ = χ_k Θ₁`, hence the equality in `M_k` by `map_eq`. Estimated 600-900 lines.

*Refute pass (checked by hand, not by machine).*
1. Quantifiers: the equality is asserted eventually in `k`, uniformly on a compact `Q` of
   matched pairs; the inputs (`LrgccIsCentre`, `C^∞` convergence, `map_eq`, `eventually_injOn`,
   local finiteness) are all uniform on compacta, and only finitely many `β` are active near
   the compact image of `Q`. A pointwise choice of chart per space-time point would not be
   uniform; that choice is left to child 5, which receives agreement only for fixed pairs of
   charts.
2. `=` is literal in `M_k`, not modulo a reparametrization: both sides are points of `M_k`, and
   the two coordinate centres differ exactly by `χ_k`, which `ψ^{α₂}_k ∘ τ^{α₂α}_k = ψ^α_k`
   absorbs. Equality of the coordinate centres would be false (different charts).
3. Empty overlap: then `Q` must be empty and the claim is vacuous. Vanishing weights: terms of
   weight `0` drop out of `coordCenterEnergy`, so junk values of `τ^{αβ}_k` where `λ_β = 0` do
   not matter; the active `β` at a point of `Ω` lie in `W_α ∩ W_β` (relative support).
4. Domains: `Θ₁` lives on `lrstChartRegion₀ c c' W_α ⊆ ℝ × ℝ^{c.dim}` and `Θ₂` on the region of
   the other chart; they are never compared in coordinates, only through matched pairs `Q`.
5. The convergence hypotheses are needed: the characterisation alone fixes `Θ` only as the
   minimiser on a ball of a possibly large radius `r`, and the energy transport is valid only
   near the cluster. -/
def LimitRowGlueCenterChartConsistencyStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ T : LimitRowGlueTransition A, ∀ lam : A.ι → R.flow.SpaceTime → ℝ,
        LrgccWeights A lam →
        ∀ (α : A.ι) (c : R.flow.RegularChart),
        ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ∀ Θ₁ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
        LrgccIsCentre A T lam α c c' Θ₁ →
        MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α)) Θ₁ Prod.snd →
        ∀ (α₂ : A.ι) (c₂ : R.flow.RegularChart),
        ∀ c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier,
        ∀ Θ₂ : ℕ → ℝ × EuclideanSpace ℝ (Fin c₂.dim) → EuclideanSpace ℝ (Fin c₂.dim),
        LrgccIsCentre A T lam α₂ c₂ c₂' Θ₂ →
        MapCInfConvergenceOnCompacts (lrstChartRegion₀ c₂ c₂' (A.dom α₂)) Θ₂ Prod.snd →
        LrgccCentresAgree A α c c' Θ₁ α₂ c₂ c₂' Θ₂

variable (E) in
/-- **Child 5 (the structure fields from consistent chartwise centres).** In the situation of
the core, over every local atlas: chartwise families `Θ α c c'` (for `c'` in the atlas), each
eventually smooth on compacta of `Ω = lrstChartRegion₀ c c' W_α` and tending to `Prod.snd` in
`C^∞` on compacta of `Ω`, which agree in `M_k` across any two charts (`LrgccCentresAgree`),
give centre-of-mass data (`LimitRowGlueCenterData`).

*Why true.* Choose a countable family of charts whose regions cover `ℛ*` (every point of `ℛ*`
is at an interior time of some regular chart: `ℛ* ⊆ Ioo a 0`, and an endpoint time of one
chart is interior to another, by `IsHConcentrated.transitionsTimeIndependent`), a locally
finite shrinking with compact closures in the regions, and set
`ψ_k(x) = ψ^α_k(c(c'⁻¹ Θ_k(σ, c' x), σ))` for the first chart of the shrinking containing `x`
(`ψ_k = ψ^{α₀}_k` off `ℛ*`); on a compact set only finitely many charts are used, so agreement
makes the choice irrelevant for large `k`. `reparam α k x` is the space-time point
`c(c'⁻¹ Θ^{α,c,c'}_k, σ)` (chart independent for large `k` on compacta by agreement and
`eventually_injOn`), hence `reparam_eq`; its reads through any chart are chart changes of the
`Θ` (smooth, time-preserving slice maps), so `reparam_joint`, `reparam_slice` and their
smoothness fields follow from the hypotheses, endpoint chart times through another chart.
`near`, `eventually_injOn`, the smoothness of `ψ_k` and `reparam_tendsto` follow from
`Θ → Prod.snd` and the atlas fields of `ψ^α_k`. Estimated about 800 lines. -/
def LimitRowGlueCenterFieldsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ Θ : A.ι → ∀ (c : R.flow.RegularChart)
            (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
            ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
        (∀ (α : A.ι) (c : R.flow.RegularChart)
          (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
          (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier),
          ∀ K ⊆ lrstChartRegion₀ c c' (A.dom α), IsCompact K →
            ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (Θ α c c' hc' k) q) →
        (∀ (α : A.ι) (c : R.flow.RegularChart)
          (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
          (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier),
          MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α)) (Θ α c c' hc')
            Prod.snd) →
        (∀ (α : A.ι) (c : R.flow.RegularChart)
          (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
          (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier),
          ∀ (α₂ : A.ι) (c₂ : R.flow.RegularChart)
            (c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim)))
            (hc₂' : c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier),
            LrgccCentresAgree A α c c' (Θ α c c' hc') α₂ c₂ c₂' (Θ α₂ c₂ c₂' hc₂')) →
        Nonempty (LimitRowGlueCenterData A)

/-! ## G2 in one chart -/

section Chart

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- **G2 in one chart.** With the transition data, symmetric positive chart Gram matrices and
chartwise weights, the proved G2 gives in each chart `(α, c, c')` a centre family which is a
chartwise centre of mass, eventually smooth on compacta and `C^∞`-convergent to `Prod.snd`. -/
private theorem lrgcc_exists_centre
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (T : LimitRowGlueTransition A) (lam : A.ι → R.flow.SpaceTime → ℝ)
    (hlam : LrgccWeights A lam) (hgram : LimitRowGlueChartGramSymmPosStatement.{u})
    (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) :
    ∃ Θ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
      LrgccIsCentre A T lam α c c' Θ ∧
      (∀ K ⊆ lrstChartRegion₀ c c' (A.dom α), IsCompact K →
        ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (Θ k) q) ∧
      MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α)) Θ Prod.snd := by
  have := A.countable
  obtain ⟨hsm, hnn, hsupp, hlf, hsum⟩ := hlam c c' hc' α
  have hΩ : IsOpen (lrstChartRegion₀ c c' (A.dom α)) := lrgcc_isOpen_region c c' (A.dom_open α)
  exact paramCenterOfMassConvergence_of_gram paramCenterOfMassConvergence
    (EuclideanSpace ℝ (Fin c.dim)) (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)))
    (lrstChartRegion₀ c c' (A.dom α)) hΩ
    (fun k => lrstGram (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c')
    (lrstChartGram c c') (T.gram_limit_smooth α c c' hc')
    (fun q hq => (hgram R.flow c c' hc' q hq.2.1).1)
    (fun q hq => (hgram R.flow c c' hc' q hq.2.1).2)
    (fun K hK hKc => T.gram_smooth α c c' hc' K hKc hK)
    (T.gram α c c' hc') A.ι
    (fun β => lrstChartRegion₀ c c' (A.dom α ∩ A.dom β))
    (fun β k => lrgcRead ((T.trans α β).map k) c c')
    (fun β => lrgccWeightRead (lam β) c c')
    (fun β => ⟨lrgcc_isOpen_region c c' ((A.dom_open α).inter (A.dom_open β)),
      lrgcc_region_mono c c' inter_subset_left⟩)
    (fun β K hK hKc => (T.trans α β).joint_smooth c c' hc' K hKc hK)
    (fun β => (T.trans α β).joint c c' hc')
    hsm hnn hsupp hlf (lrstChartRegion₀ c c' (A.dom α)) subset_rfl hΩ hsum

end Chart

/-! ## The assembly -/

/-- **The centre-of-mass construction over its five children** (transitions, chart Gram
matrices, chart consistency, chartwise weights, structure fields). The proved G2 is applied in
every chart; the centre families are chosen once and passed to children 3 and 5. -/
theorem limitRowGlueCenter_of_children (htr : LimitRowGlueTransitionStatement.{u} E)
    (hgram : LimitRowGlueChartGramSymmPosStatement.{u})
    (hcons : LimitRowGlueCenterChartConsistencyStatement.{u} E)
    (hper : LimitRowGlueCenterPerChartStatement.{u} E)
    (hfields : LimitRowGlueCenterFieldsStatement.{u} E) :
    LimitRowGlueCenterStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A
  obtain ⟨T⟩ := htr Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A
  obtain ⟨lam, hlam⟩ := hper Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A
  choose Θ hΘ using lrgcc_exists_centre A T lam hlam hgram
  exact hfields Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A Θ
    (fun α c c' hc' => (hΘ α c c' hc').2.1) (fun α c c' hc' => (hΘ α c c' hc').2.2)
    fun α c c' hc' α₂ c₂ c₂' hc₂' =>
      hcons Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A T lam hlam α c c' hc' _
        (hΘ α c c' hc').1 (hΘ α c c' hc').2.2 α₂ c₂ c₂' hc₂' _ (hΘ α₂ c₂ c₂' hc₂').1
        (hΘ α₂ c₂ c₂' hc₂').2.2

end RicciFlow.Bamler.Structure
