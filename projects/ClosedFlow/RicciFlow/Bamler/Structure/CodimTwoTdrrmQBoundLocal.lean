/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRatioAdapters
import RicciFlow.Bamler.Structure.CodimTwoTdrrmBallCompactProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceLimitUniqueProof
import RicciFlow.Bamler.Structure.WorkingAssumptionOne

/-! # The Claim `eq_tdrrm_q_bound` on `ℛ_{-a}` from a local curvature floor

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (lines 5803–5836), with `k = n - 1`, `Δ = 1`.

Add-only sibling route to `CodimTwoTdrrmQBoundStatementGen E n` that avoids the open
large-scale child `CodimTwoTdrrmRowSplitLargeStatementGen`. It follows Route 1 of
the project notes
`the project notes`, §1.

**Deviation from the source.** The source's curvature bound is the uniform linear floor
`r̃_Rm ≥ c(Y) √q∞` (lines 5803–5834). Here it is replaced by the local floor
`r_Rm ≥ c₀ · min(1, √q∞(z))`, reached at bounded scales only: at the fixed slice time `-a`
`Prop_extending_splitting_maps_almost_radial` is applied at the pole scale `r = 1`, where its
time condition `t₁ ≤ t₀ - ε r²` does not bind. The uniform linear clause `r̃ ≥ c(Y) √q∞` for
large `q∞` is **not** recovered. The conclusion of the Claim,
`CodimTwoTdrrmQBoundConclusionGen` (relative compactness of `B(z, c √q∞(z))` with the
uniform `c = 1/2`), is unchanged: `BallCompact` needs one floor `ρ > 0` per ball, and on
`B(z, √q∞(z)/2)` one has `√q∞ > √q∞(z)/2`, so `ρ = c₀ · min(1, √q∞(z)/2)` serves.

Two children are named here:

* `CodimTwoTdrrmRowSplitSmallStatementGen` (the small-scale branch of
  `codimTwoTdrrmRowSplit_of_children`): strong `(n, ε, ρ)`-splitting at the chart points for
  `ρ ≤ β · min(1, √q∞(z))`;
* `CodimTwoTdrrmRowRadiusLocalStatementGen` (the local curvature floor).

Proved here: the local floor over `RowSplitSmall` (`codimTwoTdrrmRowRadiusLocal_of_splitSmall`,
with the proved entropy floor, staticity and `workingAssumptionOne`) and the Claim over the
local floor (`codimTwoTdrrmQBound_of_rowRadiusLocal`, with the proved `BallCompact`).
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
/-- **Child (splitting at the chart points at bounded scales).** In the situation of
`CodimTwoTdrrmRowRadiusStatementGen`, for every `ε ∈ (0, 1)` there is `β > 0` such that for
every `z ∈ ℛ_{-a}` with `q∞(z) > 0` and every `ρ ∈ (0, β · min(1, √q∞(z))]`, the chart points
`(x'ᵢ, Tᵢ - a)` are strongly `(n, ε, ρ)`-split on late rows.

Why true. This is the small-scale branch of `codimTwoTdrrmRowSplit_of_children`:
`Prop_extending_splitting_maps_almost_radial` at the pole scale `r = 1`, with
`β = β₀ / 2`, `β₀ = splittingExtensionScaleFactor n (splittingExtensionWeakTolerance ε)`, fed
by `Lem_nu_Pstar_bound` and the radial mass bound (both proved). Deviation: the source's
scales up to `β √q∞(z)` for large `q∞(z)` are not claimed (see the module docstring). -/
def CodimTwoTdrrmRowSplitSmallStatementGen (n : ℕ) : Prop :=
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
          ∀ ρ ∈ Ioc (0 : ℝ) (β * min 1 (Real.sqrt (q z))), ∀ᶠ i in atTop,
            IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -a) ε ρ
              (L.chart (χ i) z) (n : ℤ)

variable (E) in
/-- **Child (the local curvature floor).** In the situation of
`CodimTwoTdrrmQBoundConclusionGen`, there is `c₀ > 0` such that for every `z ∈ ℛ_{-a}` with
`q∞(z) > 0`, eventually `r_Rm(ψ_{χ i}(z), Tᵢ - a) ≥ c₀ · min(1, √q∞(z))` on the rows
`φ (σ (χ i))`.

This is `CodimTwoTdrrmRowRadiusStatementGen` with `√q∞(z)` replaced by `min(1, √q∞(z))`,
and without the working-assumption premise (it is discharged by the proved
`workingAssumptionOne`). Deviation: the source's uniform floor `r̃_Rm ≥ c(Y) √q∞`
(lines 5803–5834) is not recovered for large `q∞`; see the module docstring and
`the project notes`, §1.

Why true. The entropy floor and staticity at the chart points (proved), `RowSplitSmall`, and
`Aspt_working_ass` at `Δ = 1`, alternative (ii), at the scale `ρ = β · min(1, √q∞(z))`. -/
def CodimTwoTdrrmRowRadiusLocalStatementGen (n : ℕ) : Prop :=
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
        ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z, 0 < q z → ∀ᶠ i in atTop,
          ENNReal.ofReal (c₀ * min 1 (Real.sqrt (q z))) ≤
            curvatureRadius (X (φ (σ (χ i)))).S (L.chart (χ i) z)
              ((X (φ (σ (χ i)))).T + -a)

/-! ## The local floor over `RowSplitSmall` -/

/-- **The local curvature floor over `RowSplitSmall`**, with the proved entropy floor and
staticity at the chart points and the working assumption at `Δ = 1` from the proved
`workingAssumptionOne` (adapted from `codimTwoTdrrmRowRadius_of_children`). -/
theorem codimTwoTdrrmRowRadiusLocal_of_splitSmall {n : ℕ}
    (hsplit : CodimTwoTdrrmRowSplitSmallStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusLocalStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
  obtain ⟨Y', hY'⟩ := codimTwoTdrrmRowEntropyFloor_ofRatio hdim Y X y δ htol hδ hsplitY hst
    hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
  obtain ⟨ε₀, hε₀, hW⟩ := CodimTwoBadRowGen.workingAssumption (n := n) (Y := Y)
    (workingAssumptionOne (E := E)) Y'
  set ε : ℝ := min ε₀ (1 / 2) with hεdef
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨β₁, hβ₁, hS⟩ := codimTwoTdrrmRowStatic_ofRatio hdim Y X y δ htol hδ hsplitY hst hss
    φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq ε hε
  obtain ⟨β₂, hβ₂, hP⟩ := hsplit hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq ε hε
  set β : ℝ := min (min β₁ β₂) 1 with hβdef
  have hβ : 0 < β := lt_min (lt_min hβ₁ hβ₂) one_pos
  refine ⟨ε * β, mul_pos hε.1 hβ, fun z hz => ?_⟩
  have hsq : 0 < Real.sqrt (q z) := Real.sqrt_pos.2 hz
  set m : ℝ := min 1 (Real.sqrt (q z)) with hmdef
  have hm : 0 < m := lt_min one_pos hsq
  have hm1 : m ≤ Real.sqrt (q z) := min_le_right _ _
  set ρ : ℝ := β * m with hρdef
  have hρ : 0 < ρ := mul_pos hβ hm
  have hρ1 : ρ ≤ β₁ * Real.sqrt (q z) :=
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hm.le).trans
      (mul_le_mul_of_nonneg_left hm1 hβ₁.le)
  have hρ2 : ρ ≤ β₂ * m :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hm.le
  have hρ3 : ρ ≤ Real.sqrt (q z) := by
    have := mul_le_mul_of_nonneg_right (min_le_right (min β₁ β₂) 1) hm.le
    rw [one_mul] at this
    exact this.trans hm1
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hidx : ((Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ)) = (n : ℤ) := by
    rw [hdim]
    push_cast
    ring
  filter_upwards [hY' z hz, hS z hz ρ ⟨hρ, hρ1⟩, hP z hz ρ ⟨hρ, hρ2⟩,
    CodimTwoBadRowGen.eventually_splittingStart_le htol hψ a ε ρ] with i h1 h2 h3 h4
  have hsT : (X (φ (σ (χ i)))).T + -a ≤ (X (φ (σ (χ i)))).T := by linarith [ha.1]
  have h3' : IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
      ((X (φ (σ (χ i)))).T + -a) ε ρ
      (L.chart (χ i) z)
      ((Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ)) := by
    rw [hidx]
    exact h3
  have hbound := hW ε ⟨hε.1, min_le_left _ _⟩ (X (φ (σ (χ i)))) (L.chart (χ i) z)
    ((X (φ (σ (χ i)))).T + -a) ρ hρ hsT h4
    (h1 ρ ⟨hρ, hρ3⟩) (Or.inr ⟨h2, h3'⟩)
  have heq : ε * β * m = ε * ρ := by rw [hρdef]; ring
  rw [heq]
  exact hbound

/-! ## The Claim over the local floor -/

/-- **The Claim `eq_tdrrm_q_bound` over the local curvature floor**, with `c = 1/2` and the
proved `BallCompact` (adapted from `codimTwoTdrrmQBoundGen_of_children`): on
`B(z, √q∞(z)/2)`, `√q∞ > √q∞(z)/2`, so the local floor gives the common floor
`ρ = c₀ · min(1, √q∞(z)/2)`. The working assumption premise of the frozen statement is not
used (the local floor discharges it by `workingAssumptionOne`). -/
theorem codimTwoTdrrmQBound_of_rowRadiusLocal {n : ℕ}
    (hA : CodimTwoTdrrmRowRadiusLocalStatementGen.{u} E n) :
    CodimTwoTdrrmQBoundStatementGen.{u} E n := by
  intro _hTd _hWA _hAR _ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha σ hσ L hpt χ hχ
    yinf q hy hq
  have hσc := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  have hB : CodimTwoTdrrmBallCompactStatementGen.{u} E n :=
    codimTwoTdrrmBallCompact_of_children
      (codimTwoBadRowRegularScaleCompactness_of_children codimTwoBadRowRegularScaleSubconverge
        codimTwoBadRowRegularScaleLimitCompact)
      codimTwoBadRowSliceLimitUnique
  obtain ⟨c₀, hc₀, hrad⟩ := hA hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq
  have hE := codimTwoTdrrm_energy_identity hdim htol hδ hsplit hst hss (hRC.1.comp hσ) ha L hχ hq
  have hlip := ofReal_sqrt_le_add_riemannianEDistOf
    (MetricFlow.SliceManifold.metric R.flow (-a) n) hq.1 hE
  refine ⟨1 / 2, by norm_num, fun z hz => ?_⟩
  set s := Real.sqrt (q z)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hz
  have hm0 : 0 < min 1 (s / 2) := lt_min one_pos (by positivity)
  refine hB hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    z (1 / 2 * s) (c₀ * min 1 (s / 2)) (mul_pos hc₀ hm0) fun w hw => ?_
  -- on the ball, `√q w > s / 2`
  have hw' : s / 2 < Real.sqrt (q w) := by
    have h1 := hlip z w
    have h2 : ENNReal.ofReal s < ENNReal.ofReal (Real.sqrt (q w)) + ENNReal.ofReal (1 / 2 * s) :=
      h1.trans_lt (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hw)
    rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le] at h2
    linarith
  have hqw : 0 < q w := Real.sqrt_pos.mp (lt_trans (by positivity) hw')
  filter_upwards [hrad w hqw] with i hi
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hi
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl hw'.le) hc₀.le

end RicciFlow.Bamler.Structure
