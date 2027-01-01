/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceTdrrmInputs
import RicciFlow.Bamler.Structure.CodimTwoBadRowPointSource

/-! # The row radius bound at every slice time, for `q∞ ≤ Λ s` (RowRadiusRatio′)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (lines 5803–5836), with `k = n - 1`, `Δ = 1`, and
`Prop_extending_splitting_maps_almost_radial` (line 4198).

`CodimTwoTdrrmRowRadiusRatioStatementGen'` is an add-only sibling of the frozen
`CodimTwoTdrrmRowRadiusStatementGen` (slice times `-a`, `a ∈ (1, 2)`, `c₀` chosen after the
data). Here the slice time `-s` is any negative time, and the constants are uniform: `Λ` and
`c₀` are chosen after `Y` only, and the bound `r_Rm ≥ c₀ √q∞(z)` is claimed at the points with
`0 < q∞(z) ≤ Λ s`. The ratio condition is what the source's argument needs:
`Prop_extending_splitting_maps_almost_radial` at the pole `(xᵢ, Tᵢ)` and the comparison time
`Tᵢ - s` requires `Tᵢ - s ≤ Tᵢ - ε r²`, so the pole scale is `r ≤ √(s / ε)`, and the scales it
produces, `β λ r` with `λ < 1`, reach `β √q∞(z) / 2` exactly when `q∞(z) < 4 s / ε`; so
`Λ = 1 / ε` with `ε = ε(Y)` from the working assumption.

Entropy floor parameter: the pole's anchor is `𝒩_{xᵢ,Tᵢ}(r²) ≥ -(Y + 1)` (almost
selfsimilarity at the large scale `r`, as in the source, line 5811: the Proposition is applied
with `Y + 1`); the working assumption is applied with the chart-point floor `Y'`, which depends
on `Y` only (the child `CodimTwoTdrrmRatioEntropyFloorStatementGen`).

`codimTwoTdrrmRowRadiusRatio'_of_children` closes the statement over three children at the
slice time `-s`: the entropy floor, the propagation of staticity, and the splitting from the
almost radial function (for `q∞ ≤ Λ s`). None of them is, or uses, the frozen row radius,
row splitting or `q`-bound statements.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statement -/

variable (E) in
/-- **RowRadiusRatio′: the curvature bound of the Claim `eq_tdrrm_q_bound` at every slice time
`-s`, with uniform constants, for `0 < q∞(z) ≤ Λ s`.** Under the working assumption at `Δ = 1`,
for every `Y` there are `Λ > 0` and `c₀ > 0` such that along every `𝔽`-limit of bad rows (as in
`CodimTwoTdrrmRowRadiusStatementGen`), for every `s > 0`, every slice convergence at time `-s`
with coordinate and radial-function limits `y∞`, `q∞`, and every `z` with
`0 < q∞(z) ≤ Λ s`, eventually `r_Rm(ψ_{χ i}(z), Tᵢ - s) ≥ c₀ √q∞(z)`. -/
def CodimTwoTdrrmRowRadiusRatioStatementGen' (n : ℕ) : Prop :=
  WorkingAssumptionStatement.{u} E 1 →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ Y : ℝ, ∃ Λ : ℝ, 0 < Λ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
  ∀ (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
        (MetricFlow.SliceManifold.metric R.flow (-s) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -s)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-s) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-s) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-s) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -s)) χ q →
        ∀ z, 0 < q z → q z ≤ Λ * s → ∀ᶠ i in atTop,
          ENNReal.ofReal (c₀ * Real.sqrt (q z)) ≤
            curvatureRadius (X (φ (σ (χ i)))).S (L.chart (χ i) z)
              ((X (φ (σ (χ i)))).T + -s)

/-! ## The children -/

variable (E) in
/-- **Child (entropy floor at the chart points, at the slice time `-s`, uniform in `Y`).** For
every `Y` there is `Y'` such that in the situation of `CodimTwoTdrrmRowRadiusRatioStatementGen'`,
for every `s > 0` and `z` with `q∞(z) > 0`, on late rows, `𝒩_{x'ᵢ, Tᵢ - s}(ρ²) ≥ -Y'` for all
`ρ ∈ (0, √q∞(z)]`.

Why true (the source, lines 5810–5812). `Lem_nu_Pstar_bound` gives `A = A(z)` with
`d_{W₁}(ν_{xᵢ,Tᵢ; Tᵢ - s}, δ_{x'ᵢ}) ≤ A` on late rows. With `D = max 1 (max q∞(z) (max A² s))`,
almost selfsimilarity (`δᵢ → 0`) gives `𝒩_{xᵢ,Tᵢ}(D) ≥ -(Y + 1)` on late rows, and Bamler I,
Corollary 5.11 with Proposition 5.2 (transport constant `A / √D ≤ 1`, waiting ratio
`s / D ≤ 1`) gives `𝒩_{x'ᵢ, Tᵢ - s}(ρ²) ≥ -Y'` for `ρ² ≤ D`, with
`Y' = waitingTransportNashBudget n (Y + 1) 1 2` independent of `s`, `z` and the rows. -/
def CodimTwoTdrrmRatioEntropyFloorStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ Y : ℝ, ∃ Y' : ℝ,
  ∀ (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
        (MetricFlow.SliceManifold.metric R.flow (-s) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -s)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-s) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-s) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-s) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -s)) χ q →
        ∀ z, 0 < q z → ∀ᶠ i in atTop, ∀ ρ ∈ Ioc (0 : ℝ) (Real.sqrt (q z)),
          -Y' ≤ pointedNashEntropy (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
            ((X (φ (σ (χ i)))).T + -s - ρ ^ 2) ((X (φ (σ (χ i)))).T + -s)
            (L.chart (χ i) z)

variable (E) in
/-- **Child (propagation of staticity to the chart points, at the slice time `-s`).** For every
`Y` and `ε ∈ (0, 1)` there is `β > 0` such that in the situation of
`CodimTwoTdrrmRowRadiusRatioStatementGen'`, for every `s > 0`, `z` with `q∞(z) > 0` and
`ρ ∈ (0, β √q∞(z)]`, the chart points `(x'ᵢ, Tᵢ - s)` are scale-normalized `(ε, ρ)`-static on
late rows.

Why true (the source, line 5818). The poles are `(δᵢ, 1)`-static with `δᵢ → 0`; the point
`(x'ᵢ, Tᵢ - s)` lies in a fixed `P*`-neighbourhood of the pole (`Lem_nu_Pstar_bound`), so at the
fixed scale `ρ` the normalized Ricci energy and mean scalar curvature over `ν_{x'ᵢ}` tend to
zero (`Ric = 0` on `ℛ`); the floor `R ≥ -ε ρ⁻²` holds on late rows by the minimum principle, the
row domains reaching back to `Tᵢ - tolerance⁻¹ → -∞`. Any `β` works; `β = 1`. -/
def CodimTwoTdrrmRatioStaticStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ Y : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ β : ℝ, 0 < β ∧
  ∀ (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
        (MetricFlow.SliceManifold.metric R.flow (-s) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -s)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-s) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-s) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-s) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -s)) χ q →
        ∀ z, 0 < q z → ∀ ρ ∈ Ioc (0 : ℝ) (β * Real.sqrt (q z)), ∀ᶠ i in atTop,
          IsScaleNormalizedAlmostStatic (X (φ (σ (χ i)))).S (X (φ (σ (χ i)))).K
            ((X (φ (σ (χ i)))).T + -s) ε ρ (L.chart (χ i) z)

variable (E) in
/-- **Child (splitting from the almost radial function at the slice time `-s`, for
`q∞ ≤ Λ s`).** For every `Y` and `ε ∈ (0, 1)` there are `Λ > 0` and `β > 0` such that in the
situation of `CodimTwoTdrrmRowRadiusRatioStatementGen'`, for every `s > 0`, `z` with
`0 < q∞(z) ≤ Λ s` and `ρ ∈ (0, β √q∞(z)]`, the chart points `(x'ᵢ, Tᵢ - s)` are strongly
`(n, ε, ρ)`-split on late rows.

Why true (the source, lines 5812–5829, a direct small-scale argument). Take `Λ = 1 / ε` and
`β = β₀ / 2`, `β₀ = splittingExtensionScaleFactor n (splittingExtensionWeakTolerance ε)`. For
fixed `s`, `z`, `ρ`, let `r = √(s / ε)` (so `Tᵢ - s ≤ Tᵢ - ε r²`) and `ℓ = ρ / (β₀ r)`; then
`ℓ r ≤ √q∞(z) / 2 < r`, so `ℓ ∈ (0, 1)` and `(ℓ r)² ≤ q∞(z) / 4`. At the fixed scale `r` the
poles are `(δ', r)`-split, -static and -selfsimilar for any `δ' > 0` on late rows (from scale `1`
with tolerances `→ 0`), with anchor `𝒩_{xᵢ,Tᵢ}(r²) ≥ -(Y + 1)`; `Lem_nu_Pstar_bound` gives the
transport ball `P*(xᵢ, Tᵢ; A r)`; the radial mass bound `≥ q∞(z) / 2 ≥ (ℓ r)²` for small `τ'`
follows from the smooth convergence `qᵢ ∘ ψᵢ → q∞` near `z`, the local `H_n`-concentration of
`ν_{x'ᵢ}`, and `|𝒩_{xᵢ}(r²) - 𝒩_{xᵢ}(1)| → 0`. Then
`IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial` gives `n` strong splitting
maps at `(x'ᵢ, Tᵢ - s)` and scale `β₀ ℓ r = ρ`. -/
def CodimTwoTdrrmRatioExtensionStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ Y : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ Λ : ℝ, 0 < Λ ∧ ∃ β : ℝ, 0 < β ∧
  ∀ (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
        (MetricFlow.SliceManifold.metric R.flow (-s) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -s)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-s) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-s) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-s) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -s)) χ q →
        ∀ z, 0 < q z → q z ≤ Λ * s → ∀ ρ ∈ Ioc (0 : ℝ) (β * Real.sqrt (q z)),
          ∀ᶠ i in atTop,
            IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -s) ε ρ (L.chart (χ i) z) (n : ℤ)

/-! ## The time windows -/

/-- On late rows of a subsequence, the working-assumption window at the slice time `T - s`
starts after the row's slab start. -/
theorem CodimTwoBadRowGen.eventually_splittingStart_le_ratio {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) (s ε r : ℝ) :
    ∀ᶠ i in atTop, splittingStart (X (ψ i)).T (X (ψ i)).tolerance 1 ≤
      splittingStart ((X (ψ i)).T + -s) ε r := by
  have hpos : ∀ i, 0 < (X i).tolerance := fun i => (X i).tolerance_mem.1
  have hw : Tendsto (fun i => (X i).tolerance) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htol, Eventually.of_forall hpos⟩
  have hinv : Tendsto (fun i => ((X (ψ i)).tolerance)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hw).comp hψ
  filter_upwards [hinv.eventually_ge_atTop (s + ε⁻¹ * r ^ 2)] with i hi
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-! ## The assembly -/

/-- **RowRadiusRatio′ over the entropy floor, staticity and extension children at `-s`.**
`c₀ = ε β` with `ε = min ε₀(Y') (1/2)`, `Y' = Y'(Y)`; `Λ` is the extension child's. -/
theorem codimTwoTdrrmRowRadiusRatio'_of_children {n : ℕ}
    (hent : CodimTwoTdrrmRatioEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRatioStaticStatementGen.{u} E n)
    (hext : CodimTwoTdrrmRatioExtensionStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n := by
  intro hWA _ hdim Y
  obtain ⟨Y', hY'⟩ := hent hdim Y
  obtain ⟨ε₀, hε₀, hW⟩ := CodimTwoBadRowGen.workingAssumption (n := n) (Y := Y) hWA Y'
  set ε : ℝ := min ε₀ (1 / 2) with hεdef
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨β₁, hβ₁, hS⟩ := hstatic hdim Y ε hε
  obtain ⟨Λ, hΛ, β₂, hβ₂, hP⟩ := hext hdim Y ε hε
  set β : ℝ := min (min β₁ β₂) 1 with hβdef
  have hβ : 0 < β := lt_min (lt_min hβ₁ hβ₂) one_pos
  refine ⟨Λ, hΛ, ε * β, mul_pos hε.1 hβ, ?_⟩
  intro X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq z hz hzΛ
  have hsq : 0 < Real.sqrt (q z) := Real.sqrt_pos.2 hz
  set ρ : ℝ := β * Real.sqrt (q z) with hρdef
  have hρ : 0 < ρ := mul_pos hβ hsq
  have hρ1 : ρ ≤ β₁ * Real.sqrt (q z) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hsq.le
  have hρ2 : ρ ≤ β₂ * Real.sqrt (q z) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hsq.le
  have hρ3 : ρ ≤ Real.sqrt (q z) := by
    have := mul_le_mul_of_nonneg_right (min_le_right (min β₁ β₂) 1) hsq.le
    rwa [one_mul] at this
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hidx : ((Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ)) = (n : ℤ) := by
    rw [hdim]
    push_cast
    ring
  filter_upwards [hY' X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq
      z hz,
    hS X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq z hz ρ
      ⟨hρ, hρ1⟩,
    hP X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq z hz hzΛ ρ
      ⟨hρ, hρ2⟩,
    CodimTwoBadRowGen.eventually_splittingStart_le_ratio htol hψ s ε ρ] with i h1 h2 h3 h4
  have hsT : (X (φ (σ (χ i)))).T + -s ≤ (X (φ (σ (χ i)))).T := by linarith
  have h3' : IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
      ((X (φ (σ (χ i)))).T + -s) ε ρ (L.chart (χ i) z)
      ((Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ)) := by
    rw [hidx]
    exact h3
  have hbound := hW ε ⟨hε.1, min_le_left _ _⟩ (X (φ (σ (χ i)))) (L.chart (χ i) z)
    ((X (φ (σ (χ i)))).T + -s) ρ hρ hsT h4 (h1 ρ ⟨hρ, hρ3⟩) (Or.inr ⟨h2, h3'⟩)
  have heq : ε * β * Real.sqrt (q z) = ε * ρ := by rw [hρdef]; ring
  rw [heq]
  exact hbound

end RicciFlow.Bamler.Structure
