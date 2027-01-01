/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioClosure

/-! # RowRadiusRatio′ on route: staticity over slice scalar flatness at `-s`

Add-only sibling of `CodimTwoTdrrmRowRadiusRatioStatic.lean` and
`CodimTwoTdrrmRowRadiusRatioClosure.lean`. Their staticity child is closed over
`CodimTwoLimitRegularFlatGen`, which is OFF-ROUTE (it quantifies over all limits, and its
repository proofs go through NashTransfer; coordination log 2026-11-30T10:44Z). Here the same
argument is closed over the on-route child `CodimTwoTdrrmRatioSliceScalarFlatStatementGen`: the
slice `ℛ_{-s}` of the given limit is scalar flat for every `s > 0`. This is the `-s` form of
`CodimTwoTdrrmSliceScalarFlatStatementGen` (`CodimTwoTdrrmRowChartScalarProof.lean`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (the slice `ℛ_{-s}` is scalar flat, for every `s > 0`).** OFF-ROUTE (coordinator
ruling): `codimTwoTdrrmRatioStatic` proves the staticity child directly for the given
coordinate limit, so this child is no longer needed. Along an `𝔽`-limit of
bad rows with tolerances tending to zero, the slice metric of the regular part at time `-s`
has vanishing scalar curvature.

Why true. The regular part of the limit is Ricci flat below the top
(`Thm_limit_from_strong_splitting`, lines 5896–5897), and the slice metric is locally the
pull back of a regular chart metric at time `-s` by an isometric chart. -/
def CodimTwoTdrrmRatioSliceScalarFlatStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ z : MetricFlow.SliceManifold R.flow (-s) n,
        metricScalarAt (MetricFlow.SliceManifold.metric R.flow (-s) n) z = 0

/-- The off-route closure, recorded only to check the child is implied by the flatness
statement (OFF-ROUTE; do not use on the main route). -/
theorem codimTwoTdrrmRatioSliceScalarFlat_of_limitRegularFlat {n : ℕ}
    (hF : CodimTwoLimitRegularFlatGen.{u} E n) :
    CodimTwoTdrrmRatioSliceScalarFlatStatementGen.{u} E n :=
  fun hdim _ X htol φ R C hRC _ hs z =>
    ratioSliceScalarFlat_of_limitRegularFlat hF hdim X htol φ R C hRC hs z

/-- **The staticity child of RowRadiusRatio′, over slice scalar flatness at `-s`.** -/
theorem codimTwoTdrrmRatioStatic_of_sliceFlat {n : ℕ}
    (hflat : CodimTwoTdrrmRatioSliceScalarFlatStatementGen.{u} E n) :
    CodimTwoTdrrmRatioStaticStatementGen.{u} E n := by
  intro _ hdim Y ε hε
  refine ⟨1, one_pos, ?_⟩
  intro X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq z _ ρ hρ
  have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hρ0 : 0 < ρ := hρ.1
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
  have hscal := L.tendsto_metricScalarAt_ratio hdim.symm z
  rw [hflat hdim Y X htol φ R C hRC s hs z] at hscal
  have hconv := hscal.comp hχ.tendsto_atTop
  have hR_ev := hconv.eventually (gt_mem_nhds (div_pos hε.1 hρ2))
  filter_upwards [hR_ev, CodimTwoBadRowGen.eventually_splittingStart_add_le_ratio htol hψ s ε ρ
    ((Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε)] with i hRi hstart
  set Z := X (φ (σ (χ i))) with hZ
  have hsT : Z.T + -s ≤ Z.T := by linarith
  have hc0 : 0 ≤ (Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε := by
    have := hε.1
    positivity
  have has : splittingStart Z.T Z.tolerance 1 ≤ splittingStart (Z.T + -s) ε ρ := by
    linarith
  have hcarrier : Icc (splittingStart (Z.T + -s) ε ρ) (Z.T + -s) ⊆ Z.D.carrier :=
    (Icc_subset_Icc has hsT).trans Z.toLimitRow.window
  have hflow : Ioo (splittingStart Z.T Z.tolerance 1) (Z.T + -s) ⊆ Z.D.regular :=
    fun w hw => Z.toLimitRow.regularSlab ⟨hw.1, hw.2.trans_le hsT⟩
  have hfloor := Z.scalar_floor_on_band_ratio hpos hε.1 hρ0 hsT hstart
  refine isScaleNormalizedAlmostStatic_of_pole_scalar Z.S Z.toLimitRow.isSolutionOn
    Z.toLimitRow.heatKernel Z.toLimitRow.locallySmooth hflow has hsT hcarrier hε hρ0
    (L.chart (χ i) z) ?_ ?_
  · intro t ht x
    have hle : splittingEnd (Z.T + -s) ε ρ ≤ Z.T + -s := by
      simp only [splittingEnd]
      have := hε.1
      have : 0 ≤ ε * ρ ^ 2 := by positivity
      linarith
    exact hfloor t ⟨ht.1, ht.2.trans hle⟩ x
  · have h := (lt_div_iff₀ hρ2).mp hRi
    have h' : metricScalarAt (Z.S.base.metric (Z.T + -s)) (L.chart (χ i) z) * ρ ^ 2 < ε := h
    linarith

/-- **RowRadiusRatio′ on route**, over the radial mass child and slice scalar flatness at
`-s`. -/
theorem codimTwoTdrrmRowRadiusRatio'_of_radialMass_sliceFlat {n : ℕ}
    (hmass : CodimTwoTdrrmRatioRadialMassStatementGen.{u} E n)
    (hflat : CodimTwoTdrrmRatioSliceScalarFlatStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n :=
  codimTwoTdrrmRowRadiusRatio'_of_leaves codimTwoTdrrmRatioEntropyFloor
    (codimTwoTdrrmRatioStatic_of_sliceFlat hflat) codimTwoTdrrmRatioTransport hmass
    codimTwoTdrrmRatioPoleSelfsimilarScale

end RicciFlow.Bamler.Structure
