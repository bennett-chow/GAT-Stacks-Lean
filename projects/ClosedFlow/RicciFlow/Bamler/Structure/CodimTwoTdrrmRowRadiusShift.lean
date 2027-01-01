/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusProof

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** `CodimTwoTdrrmRowSplitLargeStatementGen`,
`StaticSplitTransfer`, the interim shift sibling (C1–C4, incl. the l.5826 source-gap leaf C4)
and the shift leaves are not on the Prop 16.1 route: the Claim `eq_tdrrm_q_bound` is proved by
the local radius floor (`codimTwoTdrrmQBound_of_local`, `CodimTwoTdrrmQBoundLocalProof.lean`).
Kept for reference; not deleted. -/

/-! # The curvature bound of the Claim `eq_tdrrm_q_bound` by a time shift, over four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (lines 5803–5834), with
`Prop_extending_splitting_maps_almost_radial` (line 4198) and `Lem_tdrrm` (line 4741).

`codimTwoTdrrmRowRadius_of_shift` is an add-only sibling of `codimTwoTdrrmRowRadius_of_children`
(`CodimTwoTdrrmRowRadiusProof.lean`). It proves the frozen
`CodimTwoTdrrmRowRadiusStatementGen E n` over four children, all read in the RowRadius context
(slice convergence at `-a`, chart points `x'ᵢ = ψ_{χ i}(z)`):

* `CodimTwoTdrrmRowShiftSplitStatementGen` (C1, splitting at the earlier time `Tᵢ - s`,
  `s = max a (ε q∞(z))`);
* `CodimTwoTdrrmRowShiftEntropyFloorStatementGen` (C2, entropy floor at `Tᵢ - s`, `s ≥ a`);
* `CodimTwoTdrrmRowShiftStaticStatementGen` (C3, scale-normalized staticity at `Tᵢ - s`);
* `CodimTwoTdrrmRowStaticRadiusTransferStatementGen` (C4, **interim source-gap leaf**: the
  forward transfer of a curvature-radius floor from `Tᵢ - s` to `Tᵢ - a`).

The working assumption at `Δ = 1`, alternative (ii), is applied through
`CodimTwoBadRowGen.workingAssumption` at the time `Tᵢ - s` and scale `ρ = β √q∞(z)`, with
`ε = min ε₀(Y') (1/2)`, giving `r_Rm(x'ᵢ, Tᵢ - s) ≥ ε ρ`; C4 moves it to `Tᵢ - a` with the
loss `1/2`, so `c₀ = ε β / 2`. Only `WorkingAssumptionStatement E 1` is used.

INTERIM: C4 is not accepted by the coordinator, so nothing proved over it here is a final
result.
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

/-! ## The children -/

variable (E) in
/-- **Child C1 (splitting at the earlier time `Tᵢ - s`, `s = max a (ε q∞(z))`).** In the
situation of `CodimTwoTdrrmRowRadiusStatementGen`, for every `ε ∈ (0, 1)` there is `β > 0`
such that for every `z` with `q∞(z) > 0` and every `ρ ∈ (0, β √q∞(z)]`, the chart points
`x'ᵢ = ψ_{χ i}(z)`, taken at the time `Tᵢ - max a (ε q∞(z))`, are strongly `(n, ε, ρ)`-split
on late rows.

Why true (lines 5812–5824). `Prop_extending_splitting_maps_almost_radial` at the pole
`(xᵢ, Tᵢ)`, comparison time `t' = Tᵢ - s` and pole scale `r = √(s / ε)` (so
`t' ≤ Tᵢ - ε r²`, the constraint of line 4205, and `√q∞(z) ≤ r`), with the transport bound
and the radial mass bound at `(x'ᵢ, Tᵢ - s)`. This is the body of
`codimTwoTdrrmRowSplitLarge_of_children` without its final static-transfer step. -/
def CodimTwoTdrrmRowShiftSplitStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ β : ℝ, 0 < β ∧ ∀ z, 0 < q z →
          ∀ ρ ∈ Ioc (0 : ℝ) (β * Real.sqrt (q z)), ∀ᶠ i in atTop,
            IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -max a (ε * q z)) ε ρ (L.chart (χ i) z) (n : ℤ)

variable (E) in
/-- **Child C2 (entropy floor at the earlier time `Tᵢ - s`).** In the situation of
`CodimTwoTdrrmRowRadiusStatementGen`, there is one `Y'` such that for every `z` with
`q∞(z) > 0` and every `s ≥ a`, on late rows, `𝒩_{x'ᵢ, Tᵢ - s}(ρ²) ≥ -Y'` for all
`ρ ∈ (0, √q∞(z)]`.

Why true (lines 5810–5812). As `codimTwoTdrrmRatioEntropyFloor`, with the shifted transport
bound (`CodimTwoTdrrmRowShiftTransportStatementGen`) in place of the ratio transport bound:
the pole entropy `𝒩_{xᵢ,Tᵢ}(D) ≥ -(Y + 1)` at a large scale `D`, and Bamler I,
Corollary 5.11 with Proposition 5.2; `Y' = waitingTransportNashBudget n (Y + 1) 1 2` depends
on `Y` only. -/
def CodimTwoTdrrmRowShiftEntropyFloorStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∃ Y' : ℝ, ∀ z, 0 < q z → ∀ s : ℝ, a ≤ s → ∀ᶠ i in atTop,
          ∀ ρ ∈ Ioc (0 : ℝ) (Real.sqrt (q z)),
            -Y' ≤ pointedNashEntropy (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -s - ρ ^ 2) ((X (φ (σ (χ i)))).T + -s) (L.chart (χ i) z)

variable (E) in
/-- **Child C3 (propagation of staticity to the earlier time `Tᵢ - s`).** In the situation of
`CodimTwoTdrrmRowRadiusStatementGen`, for every `ε ∈ (0, 1)` there is `β > 0` such that for
every `z` with `q∞(z) > 0`, every `s ≥ a` and every `ρ ∈ (0, β √q∞(z)]`, the chart points
`x'ᵢ`, taken at the time `Tᵢ - s`, are scale-normalized `(ε, ρ)`-static on late rows.

Why true (line 5818, "static at that scale"). The poles are `(δᵢ, 1)`-static with `δᵢ → 0`;
`(x'ᵢ, Tᵢ - s)` lies in a fixed `P*`-neighbourhood of the pole (shifted transport), so the
scale-normalized Ricci energy at the fixed scale `ρ` tends to zero (`R → 0` on `ℛ`, Gaussian
tails); the floor `R ≥ -ε ρ⁻²` holds on late rows by the minimum principle, the row domains
reaching back to `Tᵢ - tolerance⁻¹ → -∞`. -/
def CodimTwoTdrrmRowShiftStaticStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ β : ℝ, 0 < β ∧ ∀ z, 0 < q z → ∀ s : ℝ, a ≤ s →
          ∀ ρ ∈ Ioc (0 : ℝ) (β * Real.sqrt (q z)), ∀ᶠ i in atTop,
            IsScaleNormalizedAlmostStatic (X (φ (σ (χ i)))).S (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -s) ε ρ (L.chart (χ i) z)

variable (E) in
/-- **Child C4 (forward transfer of a curvature-radius floor).** SOURCE-GAP LEAF
(RF-30-arxiv-2.tex l.5826; not on paper), pending coordinator acceptance. INTERIM: the
coordinator has not accepted this leaf as final, and nothing proved over it may be reported
as proved.

In the situation of `CodimTwoTdrrmRowRadiusStatementGen`, for every `z`, every `s ≥ a` and
every `ρ > 0`: if `r_Rm(x'ᵢ, Tᵢ - s) ≥ ρ` on late rows, then `r_Rm(x'ᵢ, Tᵢ - a) ≥ ρ / 2` on
late rows.

Why believed true. The limit is static on `ℛ`; the trajectory of `∂_t` through `(z, -a)` is
backward complete (`Lem_tdrrm`), so `x'ᵢ` at `Tᵢ - s` converges to its point at `-s`; the
row floor passes to a limit floor there (`Cl_rrm_RRstar_conv`), staticity moves it to
`(z, -a)` provided the `∂_t`-worldlines of the ball survive forward (lines 5831–5834, which in
the source use the Claim itself), and it passes back to the rows with the loss `1/2`. When
`ρ² / 4 > a` the conclusion also bounds the rows after `Tᵢ`, as the frozen parent does. -/
def CodimTwoTdrrmRowStaticRadiusTransferStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ z, ∀ s : ℝ, a ≤ s → ∀ ρ : ℝ, 0 < ρ →
          (∀ᶠ i in atTop,
            ENNReal.ofReal ρ ≤
              curvatureRadius (X (φ (σ (χ i)))).S (L.chart (χ i) z) ((X (φ (σ (χ i)))).T + -s)) →
          ∀ᶠ i in atTop,
            ENNReal.ofReal (ρ / 2) ≤
              curvatureRadius (X (φ (σ (χ i)))).S (L.chart (χ i) z) ((X (φ (σ (χ i)))).T + -a)

/-! ## The assembly -/

/-- **The curvature bound of the Claim `eq_tdrrm_q_bound` by a time shift, over C1–C4.**
Over the interim source-gap leaf C4; not a final result. -/
theorem codimTwoTdrrmRowRadius_of_shift {n : ℕ}
    (hsplit : CodimTwoTdrrmRowShiftSplitStatementGen.{u} E n)
    (hent : CodimTwoTdrrmRowShiftEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRowShiftStaticStatementGen.{u} E n)
    (htransfer : CodimTwoTdrrmRowStaticRadiusTransferStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusStatementGen.{u} E n := by
  intro hWA _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
  obtain ⟨Y', hY'⟩ := hent hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ
    yinf q hy hq
  obtain ⟨ε₀, hε₀, hW⟩ := CodimTwoBadRowGen.workingAssumption (n := n) (Y := Y) hWA Y'
  set ε : ℝ := min ε₀ (1 / 2) with hεdef
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨β₁, hβ₁, hP⟩ := hsplit hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq ε hε
  obtain ⟨β₃, hβ₃, hS⟩ := hstatic hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq ε hε
  set β : ℝ := min (min β₁ β₃) 1 with hβdef
  have hβ : 0 < β := lt_min (lt_min hβ₁ hβ₃) one_pos
  refine ⟨ε * β / 2, by have := hε.1; positivity, fun z hz => ?_⟩
  have hsq : 0 < Real.sqrt (q z) := Real.sqrt_pos.2 hz
  set ρ : ℝ := β * Real.sqrt (q z) with hρdef
  have hρ : 0 < ρ := mul_pos hβ hsq
  have hρ1 : ρ ≤ β₁ * Real.sqrt (q z) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hsq.le
  have hρ3 : ρ ≤ β₃ * Real.sqrt (q z) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hsq.le
  have hρq : ρ ≤ Real.sqrt (q z) := by
    have := mul_le_mul_of_nonneg_right (min_le_right (min β₁ β₃) 1) hsq.le
    rwa [one_mul] at this
  set s : ℝ := max a (ε * q z) with hsdef
  have has : a ≤ s := le_max_left _ _
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hidx : ((Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ)) = (n : ℤ) := by
    rw [hdim]
    push_cast
    ring
  have hshift : ∀ᶠ i in atTop, ENNReal.ofReal (ε * ρ) ≤
      curvatureRadius (X (φ (σ (χ i)))).S (L.chart (χ i) z) ((X (φ (σ (χ i)))).T + -s) := by
    filter_upwards [hY' z hz s has, hS z hz s has ρ ⟨hρ, hρ3⟩, hP z hz ρ ⟨hρ, hρ1⟩,
      CodimTwoBadRowGen.eventually_splittingStart_le htol hψ s ε ρ] with i h1 h2 h3 h4
    have hsT : (X (φ (σ (χ i)))).T + -s ≤ (X (φ (σ (χ i)))).T := by linarith [ha.1]
    have h3' : IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
        ((X (φ (σ (χ i)))).T + -s) ε ρ
        (L.chart (χ i) z) ((Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ)) := by
      rw [hidx]
      exact h3
    exact hW ε ⟨hε.1, min_le_left _ _⟩ (X (φ (σ (χ i)))) (L.chart (χ i) z)
      ((X (φ (σ (χ i)))).T + -s) ρ hρ hsT h4
      (h1 ρ ⟨hρ, hρq⟩) (Or.inr ⟨h2, h3'⟩)
  have hfin := htransfer hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ
    yinf q hy hq z s has (ε * ρ) (mul_pos hε.1 hρ) hshift
  have heq : ε * β / 2 * Real.sqrt (q z) = ε * ρ / 2 := by rw [hρdef]; ring
  rw [heq]
  exact hfin

end RicciFlow.Bamler.Structure
