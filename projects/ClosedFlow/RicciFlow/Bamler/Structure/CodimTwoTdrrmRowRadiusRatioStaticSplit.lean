/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioOnRoute
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFrontier
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFlat

/-! # The staticity child of RowRadiusRatio′ without a flatness input

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_strong_splitting`
(lines 5896–5897) and the Claim `eq_tdrrm_q_bound` (line 5818).

In the situation of `CodimTwoTdrrmRatioStaticStatementGen` the slice convergence `L` at `-s`
and the coordinate limit `y∞` (`L.CoordinateLimit y χ y∞`) are given. The `n - 1` limit
coordinates have orthonormal gradients (`strongSplittingSliceGram`, proved) and vanishing
Hessians (`strongSplittingSliceHessian_of_two_le`, proved, `n ≥ 2`), so `splitFlatness`
(proved) gives `R = 0` at every point of `ℛ_{-s}`
(`ratioSliceScalarZero_of_coordinateLimit`). No statement about all limits is used, and the
compactness part of `Thm_limit_from_strong_splitting` is not needed (the coordinate limit is a
hypothesis). Hence `codimTwoTdrrmRatioStatic` proves `CodimTwoTdrrmRatioStaticStatementGen`
outright (the argument of `codimTwoTdrrmRatioStatic_of_sliceFlat` with this flatness), and
`codimTwoTdrrmRowRadiusRatio'_of_radialMass` closes RowRadiusRatio′ over the radial mass child
alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slice `ℛ_{-s}` is scalar flat wherever a coordinate limit of the rows' splitting maps
exists**, from the Gram and Hessian identities of the limit coordinates and `splitFlatness`. -/
theorem ratioSliceScalarZero_of_coordinateLimit [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hsplitY : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) {s : ℝ} (hs : 0 < s) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
      (MetricFlow.SliceManifold.metric R.flow (-s) n))
    (χ : ℕ → ℕ) (hχ : StrictMono χ)
    (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-s) n → ℝ)
    (hy : L.CoordinateLimit y χ yinf) (z : MetricFlow.SliceManifold R.flow (-s) n) :
    metricScalarAt (MetricFlow.SliceManifold.metric R.flow (-s) n) z = 0 := by
  have hσc : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-s) n) := by
    refine MetricFlow.SliceManifold.sigmaCompactSpace ?_ ?_
    · rw [hRC.2.1]
      exact ordConnected_Iic
    · rw [hRC.2.1]
      exact ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hk : codimTwoSplitDim n + 1 = n := by
    simp only [codimTwoSplitDim]
    omega
  have hst : -s < 0 := by linarith
  have hφσ : StrictMono (fun i => φ (σ i)) := hRC.1.comp hσ
  have hG := strongSplittingSliceGram (E := E) (codimTwoSplitDim n) Y
    (fun i => (X i).toLimitRow) y htol hsplitY (fun i => φ (σ i)) hφσ (-s) hst n
    (MetricFlow.SliceManifold R.flow (-s) n) (MetricFlow.SliceManifold.metric R.flow (-s) n)
    hdim.symm L χ hχ yinf hy
  have hne : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hH : ∀ a w, hessTensorAt (MetricFlow.SliceManifold.metric R.flow (-s) n) (yinf a) w = 0 := by
    rcases Nat.lt_or_ge (Module.finrank ℝ E) 2 with h1 | h2
    · intro a
      exfalso
      have : codimTwoSplitDim n = 0 := by
        simp only [codimTwoSplitDim]
        omega
      exact (Fin.cast this a).elim0
    · exact strongSplittingSliceHessian_of_two_le (E := E) (k := codimTwoSplitDim n) h2 Y
        (fun i => (X i).toLimitRow) y htol hsplitY (fun i => φ (σ i)) hφσ (-s) hst n
        (MetricFlow.SliceManifold R.flow (-s) n)
        (MetricFlow.SliceManifold.metric R.flow (-s) n) hdim.symm L χ hχ yinf hy
  exact (splitFlatness n (MetricFlow.SliceManifold R.flow (-s) n)
    (MetricFlow.SliceManifold.metric R.flow (-s) n) (codimTwoSplitDim n) hk yinf hy.1 hG hH
    z).2

/-- **The staticity child of RowRadiusRatio′, proved** (the slice scalar flatness at `z` comes
from the given coordinate limit, `ratioSliceScalarZero_of_coordinateLimit`). -/
theorem codimTwoTdrrmRatioStatic {n : ℕ} :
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
  rw [ratioSliceScalarZero_of_coordinateLimit hdim X y htol hsplitY φ R C hRC hs σ hσ L χ hχ
    yinf hy z] at hscal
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

/-- **RowRadiusRatio′ over the radial mass child alone.** -/
theorem codimTwoTdrrmRowRadiusRatio'_of_radialMass {n : ℕ}
    (hmass : CodimTwoTdrrmRatioRadialMassStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n :=
  codimTwoTdrrmRowRadiusRatio'_of_leaves codimTwoTdrrmRatioEntropyFloor
    codimTwoTdrrmRatioStatic codimTwoTdrrmRatioTransport hmass
    codimTwoTdrrmRatioPoleSelfsimilarScale

end RicciFlow.Bamler.Structure
