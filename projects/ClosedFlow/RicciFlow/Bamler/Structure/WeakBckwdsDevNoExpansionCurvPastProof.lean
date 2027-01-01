/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevFlatLimitChartsProof
import RicciFlow.Bamler.Structure.LimitRowSliceChartCaptureAtRegular
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved

/-! # Child (a1) of `Cl_x_pp_no_expansion`: the past slab through floors and the `𝔽`-limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7258–7290, and lines 7292–7294 (the limit is static and flat on `ℛ`); Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, Definition 9.30 and `Thm_smooth_convergence` (Theorem 9.31).

The target is `WeakBckwdsDevNoExpansionCurvPastStatement`
(`WeakBckwdsDevNoExpansionCurvSplit.lean`): `|Rm| → 0` on
`B(x'ᵢ, Tᵢ, 10) × [Tᵢ - 100, Tᵢ - σ]` along `L`'s indices, for `A ≥ A₀`.

**Route (capture by glued images, one bad point at a time).** If the target failed, some
subsequence carries bad points `(zᵢ, sᵢ)` of the region with `|Rm| > η`. Their ages
`Tᵢ - sᵢ ∈ [σ, 100]` carry the row-side floors `r_Rm ≥ ρ`, `f ≤ ρ⁻¹` of the two children. Along an
`𝔽`-limit of the rows (`limitRowSubseqSlabLimit`) and a convergent subsequence of the ages
`→ a ∈ [σ, 100]`, Lane C's `limitRowRegularScaleSubconverge'` and
`limitRowRegularScaleLimitCompact'` give a within-`C` limit `p ∈ ℛ_{-a}`. On the window
`(-101, 0)` the glued maps `limitRowSpacetimeWholeSequence'` capture the bad points in a compact
chart piece about `p` (`limitRowSliceChartCaptureAtRegular`), where the limit is flat
(`weakBckwdsDevFlatLimitCharts`) and so `|Rm| → 0` (`limitRowFlatImageCurvatureSmall`), a
contradiction. The generic step is `limitRowFloorPoints_exists_curvature_le_of_flat`.

* **(a1-R)** `WeakBckwdsDevNoExpansionCurvPastRadiusStatement`: the curvature-radius floor on the
  region (row side; pseudolocality from an early slice).
* **(a1-P)** `WeakBckwdsDevNoExpansionCurvPastPotentialStatement`: the pole-potential bound on the
  region (row side; the region form of the anchor density floor 3a-D).
* `weakBckwdsDevNoExpansionCurvPast_of_children`: the target over (a1-R) and (a1-P).

**Why the floors are children, not the capture.** Every limit-side step (subconvergence,
regularity of the limit, glued maps, capture at regular points, flatness, curvature smallness)
is proved; what the source adds is that the region points are *good* points of the rows: their
curvature scale and their pole density are bounded below. Both are statements about the rows
alone. Neither follows from `L`, whose metric convergence is only near the slices `tᵢ`, nor from
(a2): the region reaches back to `Tᵢ - 100`, and the potential bound needs curvature control on
the whole of `[Tᵢ - 100, Tᵢ]` near `x'ᵢ`, which is the source's pseudolocality at an early slice.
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

/-- **Child (a1-R): a curvature-radius floor on the past region** (Bamler III, lines 7270–7290).
For a row-maximal cone limit `L` there is `A₀` such that for `A ≥ A₀`, far points `x'ᵢ`,
`σ ∈ (0, 1)` and windows `D > 1` along `L.subsequence ∘ ξ`, some `ρ > 0` has: eventually in `j`,
`r_Rm(z, Tᵢ - a) ≥ ρ` for the limit row (`weakBckwdsDevSlabRows`) at every `a ∈ [σ, 100]` and
every `z` with `d_{Tᵢ}(x'ᵢ, z) < 10` (`i = L.subsequence (ξ j)`).

*Why true (route).* The source's flat ball, at an early slice: the far points' kernels have a
limit `μ` at `W₁`-distance `≥ A` from `ν_{x∞}` with `Var ≤ Hₙ|t|` and `∫ y∞² dμ ≤ 2|t|`, so
there is `z'∞` at distance `≳ A` from the axis of the static flat cone; for `A ≥ A₀(A')` its
ball of radius `A'` is Euclidean and relatively compact in `ℛ`, at every negative time by
staticity, in particular at a slice `t₀ ∈ [-103, -102]`. The rows' balls about approximations
`z'ᵢ` at `Tᵢ + t₀` are then `δ`-almost Euclidean for every `δ > 0` eventually, and
pseudolocality (`closed_pseudolocality`) gives `|Rm| ≤ α/(t - t₀) + (ε A'/2)⁻²` on
`P(z'ᵢ, Tᵢ + t₀; ε A'/2, (ε A'/2)²)`, which contains `B_{Tᵢ}(x'ᵢ, 20) × [Tᵢ - 101, Tᵢ]` by the
`P*`-containment of the source (lines 7284–7288). So `|Rm| ≤ 1` there for large `i`, and the
time transfer of `weakBckwdsDevAnchorRadiusFloor` gives `r_Rm ≥ 1/2` at `(z, Tᵢ - a)`.

*Refute note.* Not vacuous: static flat rows have `r_Rm = ∞`. The carrier of the limit row is
`[kernelStart, Tᵢ]`, so the parabolic windows of `r_Rm` at ages `a ∈ [σ, 100]` are read inside
the regular slab once `Dᵢ > 101`; ages `≥ σ > 0` keep the base time below `Tᵢ`, but the window
reaches `Tᵢ`, so the curvature control is needed up to the final time. `ρ` comes after `ξ` and
`σ`, before `j`. *Estimate.* The source's argument at one early slice plus pseudolocality and a
time transfer, about 300 lines; it shares the initial geometry with (a2-IG). -/
def WeakBckwdsDevNoExpansionCurvPastRadiusStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 →
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < 10 →
        ENNReal.ofReal ρ ≤ curvatureRadius (weakBckwdsDevSlabRows h L hξ hD j).S z
          ((weakBckwdsDevSlabRows h L hξ hD j).T - a)

/-- **Child (a1-P): a pole-potential bound on the past region** (Bamler III, lines 7186–7190 and
7258–7294; Bamler II, Section 6 and Theorem 9.31). For a row-maximal cone limit `L` there is
`A₀` such that for `A ≥ A₀`, far points `x'ᵢ`, `σ ∈ (0, 1)` and windows `D > 1` along
`L.subsequence ∘ ξ`, some `ρ > 0` has: eventually in `j`, the potential of the pole kernel
`K(pᵢ, Tᵢ; ·, Tᵢ - a)` of the limit row is `≤ ρ⁻¹` at every `a ∈ [σ, 100]` and every `z` with
`d_{Tᵢ}(x'ᵢ, z) < 10` (`i = L.subsequence (ξ j)`).

*Why true (route).* The region form of the anchor density floor 3a-D
(`WeakBckwdsDevAnchorDensityFloorStatement`), by contradiction along bad points `(zᵢ, Tᵢ - aᵢ)`
of the region with `K → 0`. `d_{W₁}(ν_{zᵢ,Tᵢ; t}, ν_{pᵢ,Tᵢ; t}) ≤ d_{Tᵢ}(zᵢ, pᵢ) ≤ R + 10`, and
the curvature bound on `B_{Tᵢ}(x'ᵢ, 20) × [Tᵢ - 101, Tᵢ]` of (a1-R)'s route keeps
`ν_{zᵢ,Tᵢ; Tᵢ - aᵢ}` within `C(n)√aᵢ` of `δ_{zᵢ}`; so the bad points have a radius floor and a
`W₁` bound against the pole kernel, subconverge within an `𝔽`-limit to a point of `ℛ` at time
`-a ∈ [-100, -σ]` (point compactness, Bamler II Theorem 6.20, and Definition 9.30), and the pole
densities converge to `v^∞ > 0` there (`density_lower`, smooth convergence on `ℛ`), a
contradiction. Equivalently, `f∞ = (r² + |y∞|²)/(4τ) + W∞` is bounded on the compact set of
`ℛ` that the region approximates.

*Refute note.* Not vacuous: on static flat rows `f(z, Tᵢ - a) = |z - pᵢ|²/(4a)`, at most
`(R + 10)²/(4σ)` on the region; on the static cone model `f∞ = (r² + |y∞|²)/(4τ) + W∞` is bounded
on bounded sets. The kernel is read at `Tᵢ - a ∈ [Tᵢ - 100, Tᵢ - σ]`, inside the regular kernel
slab once `Dᵢ > 100`. The bound is read at the single time `Tᵢ - a`, but its proof needs curvature
control on `[Tᵢ - a, Tᵢ]` near `zᵢ`: without it the point can drift away from its kernel.
*Estimate.* About 250 lines over the 3a-D children ((W), (P), (U)) at a varying point and age. -/
def WeakBckwdsDevNoExpansionCurvPastPotentialStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 →
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < 10 →
        kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
          (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T - a)
          (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p z ≤ ρ⁻¹

/-! ## The generic step: floor points of a flat limit have small curvature -/

/-- **Floor points of a flat `𝔽`-limit have small curvature along a subsequence.** Along an
`𝔽`-limit `(φ, R, C)` of limit rows whose regular charts are flat at negative interior times,
row points `xₖ` with the floors `ρ` at ages `αₖ ∈ [σ, b]`, `σ > 0`, have `|Rm|(xₖ, Tₖ - αₖ) ≤ η`
at some index, for every `η > 0`.

*Proof.* A subsequence of the ages converges to `a ∈ [σ, b]`; Lane C's varying-age
subconvergence and compact capture give a within-`C` limit `p ∈ ℛ_{-a}`. On the window
`(-(b + 1), 0)`, glued maps along the whole sequence capture the points in a compact chart piece
about `p` (`limitRowSliceChartCaptureAtRegular`), on which `|Rm ∘ ψ| → 0`
(`limitRowFlatImageCurvatureSmall`). -/
theorem limitRowFloorPoints_exists_curvature_le_of_flat [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C)
    (hflat : ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ interior c.times → s < 0 →
      ∀ q' : c.Carrier, metricRm04At (c.metric s) q' = 0)
    {σ b ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Icc σ b)
    {x : ∀ k, (Z (φ k)).M} (hx : ∀ k, (Z (φ k)).RegularScaleFloor' (α k) ρ (x k))
    {η : ℝ} (hη : 0 < η) :
    ∃ k, Real.sqrt (normSq0S ((Z (φ k)).S.base.metric ((Z (φ k)).T - α k)) (x k) 4
      ((Z (φ k)).S.base.rm04 ((Z (φ k)).T - α k) (x k))) ≤ η := by
  -- the ages converge along a subsequence, and the points subconverge to `p ∈ ℛ_{-a}`
  obtain ⟨a, haI, κ, hκ, hαa⟩ := isCompact_Icc.tendsto_subseq hα
  have ha0 : 0 < a := lt_of_lt_of_le hσ haI.1
  obtain ⟨κ', hκ', p, hp⟩ := limitRowRegularScaleSubconverge' (E := E) Y Z htol φ R C hZ a ha0
    ρ hρ κ hκ (α ∘ κ) hαa (fun k => x (κ k)) (fun k => hx (κ k))
  have hκ2 : StrictMono (κ ∘ κ') := hκ.comp hκ'
  have hα2 : Tendsto (fun k => α (κ (κ' k))) atTop (𝓝 a) := hαa.comp hκ'.tendsto_atTop
  obtain ⟨K, -, hKcap⟩ := limitRowRegularScaleLimitCompact' (E := E) Y Z htol φ R C hZ a ha0
    ρ hρ
  obtain ⟨w, -, hwp⟩ := hKcap (κ ∘ κ') hκ2 (fun k => α (κ (κ' k))) hα2
    (fun k => x (κ (κ' k))) (fun k => hx (κ (κ' k))) p hp
  have hpreg : p ∈ R.flow.regularPart := by
    rw [← hwp]
    exact (w : R.flow.regularPart).2
  have hpt : (p.time : ℝ) = -a := by
    rw [← hwp]
    exact MetricFlow.SliceManifold.time_val w
  -- the window `(-(b + 1), 0)` and glued maps along the whole sequence
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ (-(b + 1))
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith [haI.2]) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y Z htol φ R C hZ (-(b + 1)) M hlt hS
    hI hIn hcompat fun σ' hσ' => by
      obtain ⟨ns, hns, D', -, hpt'⟩ := hglue Y Z htol φ R C hZ (-(b + 1)) M hlt hS hI hIn
        hcompat σ' hσ'
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt' x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- capture at the regular point `p`
  have hzw : (p.time : ℝ) ∈ Ioo (-(b + 1)) 0 := by
    rw [hpt]
    exact ⟨by linarith [haI.2], by linarith⟩
  obtain ⟨c, q₀, ht₀, -, V', hV', ε', hε', Q, -, hQs, -, hVQ, hcap⟩ :=
    limitRowSliceChartCaptureAtRegular htol hZ hS hI hIn hcompat Dg hpreg hzw hκ2
      (s := fun k => -(α ∘ κ) (κ' k)) (p := fun k => x (κ (κ' k))) hp
  -- a compact chart piece about `(q₀, -a)` inside the capture set
  have : LocallyCompactSpace c.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨K₀, hK₀n, hK₀V, hK₀c⟩ := local_compact_nhds hV'
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ht₀)
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδ₃⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ δ ≤ ε' ∧ δ ≤ a / 2 :=
    ⟨min (δ₀ / 2) (min ε' (a / 2)), lt_min (half_pos hδ₀) (lt_min hε' (half_pos ha0)),
      (min_le_left _ _).trans_lt (half_lt_self hδ₀), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hJint : Icc ((p.time : ℝ) - δ) ((p.time : ℝ) + δ) ⊆ interior c.times := fun τ hτ =>
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2])
  have hJc : IsCompact ((↑) ⁻¹' Icc ((p.time : ℝ) - δ) ((p.time : ℝ) + δ) : Set c.times) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun τ hτ => interior_subset (hJint hτ)]
    exact isCompact_Icc
  set Lp : Set R.flow.SpaceTime :=
    c.toSpaceTime '' (K₀ ×ˢ ((↑) ⁻¹' Icc ((p.time : ℝ) - δ) ((p.time : ℝ) + δ) : Set c.times))
    with hLp
  have hLc : IsCompact Lp := (hK₀c.prod hJc).image c.isOpenEmbedding_toSpaceTime.continuous
  have hLs : Lp ⊆ limitRowStar Z φ R C M (-(b + 1)) hI hIn hcompat := by
    rintro _ ⟨⟨q', τ⟩, ⟨hq', hτ⟩, rfl⟩
    refine hQs (hVQ q' (hK₀V hq') τ τ.2 ?_)
    rw [abs_le]
    constructor <;> linarith [hτ.1, hτ.2]
  have hLchart : ∀ y ∈ Lp, ∃ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times),
      s ∈ Icc ((p.time : ℝ) - δ) ((p.time : ℝ) + δ) ∧ y = c.toSpaceTime (q', ⟨s, hs⟩) := by
    rintro _ ⟨⟨q', τ⟩, ⟨-, hτ⟩, rfl⟩
    exact ⟨q', τ, τ.2, hτ, rfl⟩
  have hflat' : ∀ s ∈ Icc ((p.time : ℝ) - δ) ((p.time : ℝ) + δ), ∀ q',
      metricRm04At (c.metric s) q' = 0 := fun s hs q' =>
    hflat c s (hJint hs) (by rw [hpt] at hs; linarith [hs.2]) q'
  have hsmall := limitRowFlatImageCurvatureSmall (E := E) Y Z htol φ R C hZ (-(b + 1)) M hlt hS
    hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c _ _ hJint hflat' Lp hLc hLs hLchart η hη
  -- a captured point late enough
  have hev1 := hcap (interior K₀) (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hK₀n))
  have hev2 := hκ2.tendsto_atTop.eventually hsmall
  have hev3 : ∀ᶠ m in atTop, |-α (κ (κ' m)) - (p.time : ℝ)| < δ := by
    rw [hpt]
    have h := (hα2.neg.sub_const (-a)).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually (gt_mem_nhds hδ)
  obtain ⟨m, ⟨q', hq'K, hτ, hxm⟩, hm2, hm3⟩ := (hev1.and (hev2.and hev3)).exists
  have hτ' : -α (κ (κ' m)) ∈ c.times := hτ
  have hyL : c.toSpaceTime (q', ⟨-α (κ (κ' m)), hτ'⟩) ∈ Lp := by
    refine ⟨(q', ⟨-α (κ (κ' m)), hτ'⟩), ⟨interior_subset hq'K, ?_⟩, rfl⟩
    rw [abs_lt] at hm3
    exact ⟨by linarith [hm3.1], by linarith [hm3.2]⟩
  have hb := hm2 _ hyL
  have hxm' : x (κ (κ' m)) = Dg.map ((κ ∘ κ') m) (c.toSpaceTime (q', ⟨-α (κ (κ' m)), hτ'⟩)) :=
    hxm
  have e1 : (Z (φ (κ (κ' m)))).T - α (κ (κ' m)) =
      (Z (φ (κ (κ' m)))).T + ((c.toSpaceTime (q', ⟨-α (κ (κ' m)), hτ'⟩)).time : ℝ) := by
    rw [RegularChart.toSpaceTime_time]
    ring
  refine ⟨κ (κ' m), ?_⟩
  rw [e1, hxm']
  exact hb

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionCurvPastStatement` over (a1-R) and (a1-P).** Take `A₀` the larger
threshold. If the target failed, a subsequence `ξ` (with windows `D > 1`) carries bad points
`(zⱼ, sⱼ)` of the region with `|Rm| > η`; eventually they carry the floors `min ρ_R ρ_P` at the
ages `Tⱼ - sⱼ ∈ [σ, 100]`. Along an `𝔽`-limit of the rows on the tail where the floors hold, the
generic step with the proved flatness `weakBckwdsDevFlatLimitCharts` gives a bad point with
`|Rm| ≤ η / 2`. -/
theorem weakBckwdsDevNoExpansionCurvPast_of_children
    (hrad : WeakBckwdsDevNoExpansionCurvPastRadiusStatement.{u} E)
    (hpot : WeakBckwdsDevNoExpansionCurvPastPotentialStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₁, h₁⟩ := hrad n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hpot n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨max A₁ A₂, fun A hA R x' hx' σ hσ η hη => ?_⟩
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨κ₀, hκ₀, hbad⟩ := Filter.extraction_of_frequently_atTop hne
  -- a tail on which the windows exceed `1`
  have hσ0 : Tendsto (fun k => L.subsequence (κ₀ k)) atTop atTop :=
    (L.strictMono.comp hκ₀).tendsto_atTop
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hσ0.eventually (hrows.window_tendsto.eventually_gt_atTop 1))
  set ξ : ℕ → ℕ := fun k => κ₀ (k + N₀) with hξdef
  have hξ : StrictMono ξ := fun a b hab => hκ₀ (by omega)
  have hD : ∀ j, 1 < D (L.subsequence (ξ j)) := fun j => hN₀ (j + N₀) (by omega)
  -- the bad points
  have hbad' : ∀ j, ∃ s ∈ Icc ((X (L.subsequence (ξ j))).time - 100)
      ((X (L.subsequence (ξ j))).time - σ), ∃ z : (X (L.subsequence (ξ j))).data.M,
      weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
        (x' (L.subsequence (ξ j))) z < 10 ∧
      η < weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s z := by
    intro j
    have h := hbad (j + N₀)
    push Not at h
    exact h
  choose s hs z hz hzbad using hbad'
  -- the floors (a1-R), (a1-P) at the bad points
  obtain ⟨ρ₁, hρ₁, hfl₁⟩ := h₁ A ((le_max_left _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  obtain ⟨ρ₂, hρ₂, hfl₂⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hfl₁.and hfl₂)
  have hage : ∀ j, (X (L.subsequence (ξ j))).time - s j ∈ Icc σ 100 := fun j =>
    ⟨by linarith [(hs j).2], by linarith [(hs j).1]⟩
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  have hfloor : ∀ j, N₁ ≤ j → (weakBckwdsDevSlabRows hrows L hξ hD j).RegularScaleFloor'
      ((X (L.subsequence (ξ j))).time - s j) (min ρ₁ ρ₂) (z j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hN₁ j hj
    exact ⟨(ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h1 _ (hage j) (z j) (hz j)),
      (h2 _ (hage j) (z j) (hz j)).trans (inv_anti₀ hρ (min_le_right _ _))⟩
  -- an `𝔽`-limit of the rows on the tail `j ≥ N₁`, and the generic step
  have htol := (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨φ₁, -, Rf, C, hlim⟩ := limitRowSubseqSlabLimit (E := E) Y
    (weakBckwdsDevSlabRows hrows L hξ hD) htol (fun k => k + N₁)
    (fun _ _ hab => Nat.add_lt_add_right hab N₁)
  obtain ⟨k, hk⟩ := limitRowFloorPoints_exists_curvature_le_of_flat htol hlim
    (fun c s' hs' hs0 q' => weakBckwdsDevFlatLimitCharts (E := E) n hdim h2n Y _ _ _ _ _ _
      (hrows.comp (L.strictMono.comp hξ).tendsto_atTop) hD _ Rf C hlim c s' hs' hs0 q')
    hσ.1 hρ (b := 100)
    (α := fun k => (X (L.subsequence (ξ (φ₁ k + N₁)))).time - s (φ₁ k + N₁))
    (fun k => hage _) (x := fun k => z (φ₁ k + N₁))
    (fun k => hfloor (φ₁ k + N₁) (Nat.le_add_left _ _)) (half_pos hη)
  have e : (X (L.subsequence (ξ (φ₁ k + N₁)))).time -
      ((X (L.subsequence (ξ (φ₁ k + N₁)))).time - s (φ₁ k + N₁)) = s (φ₁ k + N₁) := by ring
  have hk' : weakBckwdsDevRmNorm (X (L.subsequence (ξ (φ₁ k + N₁)))) (s (φ₁ k + N₁))
      (z (φ₁ k + N₁)) ≤ η / 2 := by
    unfold weakBckwdsDevRmNorm
    rw [← e]
    exact hk
  linarith [hzbad (φ₁ k + N₁)]

end RicciFlow.Bamler.Structure
