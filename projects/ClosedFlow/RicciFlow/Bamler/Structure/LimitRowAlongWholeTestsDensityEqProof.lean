/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsChildren
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsDensity
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift
import RicciFlow.Analysis.Calculus.Compactness.SliceLimitHelpers

/-! # The density-limit child of the whole-sequence tests, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455).

`limitRowAlongWholeTestsDensityEq` proves `LimitRowAlongWholeTestsDensityEqStatement E`
(`LimitRowAlongWholeTestsChildren.lean`): the density limit of glued maps along any `κ` is
`v^∞ = limitRowStarDensity` on `ℛ*`.

*Proof.* Let `x = c(p₀, τ) ∈ ℛ*` with `c` a regular chart and `τ ∈ (a, 0)` interior to the
chart times (`limitRowStar_subset_regularPart`), `c'` the chart of `c.Carrier` at `p₀`, and `N`
with `x ∈ U_N` (`exhausts`). On the open chart region `O` of `U_N` at times `|σ - τ| < ε`:

* the joint kernel reads `(σ, y) ↦ K_k(p_k, T_k; ψ_k(c(c'⁻¹ y, σ)), T_k + σ)` are continuous
  for `k ≥ N, M` (`joint_smooth` and `KernelSmoothOn.contMDiffOn_earlier`; the row slab starts
  before `T_k + a`), so the chart function of `D.densityLimit` is continuous on `O` as their
  locally uniform limit (`density_joint`, `continuousOn_of_mapCInfConvergenceOnCompacts`);
* `v^∞` is continuous at the points of `ℛ*` (`continuousAt_limitRowStarDensity`).

On the slice `σ = τ` both are densities of `ν^∞_τ` against `dg^∞_τ` (`density_eq`,
`limitRowStarDensity_density_eq`), so their positive parts agree on an open neighbourhood of
`p₀` (`ofReal_eqOn_of_withDensity_eq`), and `v^∞(x) > 0` (`limitRowStarDensityPos`) gives
`D.densityLimit x = v^∞(x)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart region over an open set of space-time is open. -/
private theorem lrwtDensityEq_isOpen_region₀ {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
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

open scoped Classical in
/-- **The density limit of every glued map along `κ` is `v^∞` on `ℛ*`**
(`LimitRowAlongWholeTestsDensityEqStatement`). See the module docstring. -/
theorem limitRowAlongWholeTestsDensityEq :
    LimitRowAlongWholeTestsDensityEqStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D x hx
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  -- the chart through `x`
  obtain ⟨c, hct, ⟨p₀, τs⟩, hpτ⟩ := limitRowStar_subset_regularPart hR hS hI hIn hcompat hx
  set τ : ℝ := (τs : ℝ) with hτdef
  have hxa : (x.time : ℝ) ∈ Ioo a 0 := hx.1
  have hτx : τ = x.time := by rw [hτdef, ← hpτ, RegularChart.toSpaceTime_time]
  have hIic : R.times ∈ 𝓝 (x.time : ℝ) :=
    Filter.mem_of_superset (Iic_mem_nhds hxa.2) fun r hr => hmem r hr
  rw [nhdsWithin_eq_nhds.2 hIic] at hct
  have hτi : τ ∈ interior c.times ∩ Ioo a 0 := by
    rw [hτx]
    exact ⟨mem_interior_iff_mem_nhds.2 hct, hxa⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo) _ hτi
  have hin : ∀ r : ℝ, |r - τ| < ε → r ∈ interior c.times ∩ Ioo a 0 := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
  have hτo : τ ∈ c.openTimes :=
    ⟨interior_subset hτi.1, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hτi.1)⟩
  -- the index `N`
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (D.exhausts {x} isCompact_singleton (singleton_subset_iff.2 hx))
  have hxN : x ∈ D.domain (max N₀ M) := hN₀ (max N₀ M) (le_max_left _ _) rfl
  -- the chart `c'` and the open region `O`
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p₀ with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ _
  have hOopen : IsOpen (lrstChartRegion₀ c c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin c.dim) | |q.1 - τ| < ε}) :=
    (lrwtDensityEq_isOpen_region₀ c c' (D.domain_open _)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  set O := lrstChartRegion₀ c c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin c.dim) | |q.1 - τ| < ε}
  have hOreg : ∀ j, max N₀ M ≤ j → O ⊆ lrstChartRegion₀ c c' (D.domain j) :=
    fun j hj q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_mono hj (hq.1.2.2 h)⟩
  have hOS : O ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    fun q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_subset _ (hq.1.2.2 h)⟩
  -- continuity of the joint kernel reads on `O`
  have hFc : ∀ j, max N₀ M ≤ j → ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => if h : q.1 ∈ c.times then
        (Z (φ (κ j))).K (Z (φ (κ j))).p (Z (φ (κ j))).T
          (lrstSliceRead (D.map j) c c' q.1 h q.2) ((Z (φ (κ j))).T + q.1)
      else 0) O := by
    intro j hj
    have hMj : M ≤ κ j := (le_max_right N₀ M).trans (hj.trans (hκ.id_le j))
    have hks : splittingStart (Z (φ (κ j))).T (Z (φ (κ j))).tolerance 1 - (Z (φ (κ j))).T
        < a := by
      have h1 := hlt (κ j - M)
      rw [Nat.sub_add_cancel hMj, LimitRow.shiftStart_eq] at h1
      exact h1
    have hJ := (D.joint_smooth c j c' hc').mono (hOreg j hj)
    have hT : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (Z (φ (κ j))).T + q.1) O :=
      (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn
    have hG := (Z (φ (κ j))).heatKernel.smooth.contMDiffOn_earlier le_rfl (Z (φ (κ j))).p
    have hcomp := hG.comp (hT.prodMk hJ) fun q hq => by
      have h2 := (hin q.1 hq.2).2
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · change splittingStart (Z (φ (κ j))).T (Z (φ (κ j))).tolerance 1 <
          (Z (φ (κ j))).T + q.1
        linarith [h2.1]
      · change (Z (φ (κ j))).T + q.1 < (Z (φ (κ j))).T
        linarith [h2.2]
    refine hcomp.continuousOn.congr fun q hq => ?_
    have h1 : q.1 ∈ c.times := interior_subset hq.1.1
    simp only [Function.comp_apply, lrstRead, dite_eq_left h1]
  have hF₀c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      lrstChartFun c D.densityLimit q.1 (c'.symm q.2)) O :=
    continuousOn_of_mapCInfConvergenceOnCompacts hOopen hOS (D.density_joint c c' hc')
      (eventually_atTop.2 ⟨max N₀ M, hFc⟩)
  -- the slice `σ = τ`
  have hτc : τ ∈ c.times := hτo.1
  have hcont : Continuous fun z : c.Carrier => c.toSpaceTime (z, ⟨τ, hτc⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  have : BorelSpace c.Carrier := borelSpace_borelOf _
  have := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 c.dim) (c.metric τ)
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 c.dim) (c.metric τ)
  have hV : IsOpen {y : EuclideanSpace ℝ (Fin c.dim) | (τ, y) ∈ O} :=
    hOopen.preimage (Continuous.prodMk_right τ)
  have hU : IsOpen (c'.source ∩ c' ⁻¹' {y | (τ, y) ∈ O}) :=
    c'.continuousOn.isOpen_inter_preimage c'.open_source hV
  have hmaps : MapsTo (fun z => (τ, c' z)) (c'.source ∩ c' ⁻¹' {y | (τ, y) ∈ O}) O :=
    fun z hz => hz.2
  have hpc : ContinuousOn (fun z => (τ, c' z)) (c'.source ∩ c' ⁻¹' {y | (τ, y) ∈ O}) :=
    continuousOn_const.prodMk (c'.continuousOn.mono inter_subset_left)
  have hc1 : ContinuousOn (fun z => D.densityLimit (c.toSpaceTime (z, ⟨τ, hτc⟩)))
      (c'.source ∩ c' ⁻¹' {y | (τ, y) ∈ O}) := by
    refine (hF₀c.comp hpc hmaps).congr fun z hz => ?_
    simp only [Function.comp_apply, lrstChartFun, dite_eq_left hτc, c'.left_inv hz.1]
  have hc2 : ContinuousOn
      (fun z => limitRowStarDensity R hR (c.toSpaceTime (z, ⟨τ, hτc⟩)))
      (c'.source ∩ c' ⁻¹' {y | (τ, y) ∈ O}) := by
    intro z hz
    have hzO : (τ, c' z) ∈ O := hz.2
    have hzS : c.toSpaceTime (z, ⟨τ, hτc⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat := by
      have h := (hOS hzO).2.2 hτc
      simp only [c'.left_inv hz.1] at h
      exact h
    exact (ContinuousAt.comp (f := fun z : c.Carrier => c.toSpaceTime (z, ⟨τ, hτc⟩))
      (continuousAt_limitRowStarDensity hR hS hI hIn hcompat hzS)
      hcont.continuousAt).continuousWithinAt
  have hEq := ofReal_eqOn_of_withDensity_eq hU hc1 hc2
    ((D.density_eq c τ hτo hτi.2).symm.trans
      (limitRowStarDensity_density_eq R hR a c τ hτo hτi.2))
  have hpτ' : c.toSpaceTime (p₀, ⟨τ, hτc⟩) = x := hpτ
  have hz : p₀ ∈ c'.source ∩ c' ⁻¹' {y | (τ, y) ∈ O} := by
    refine ⟨mem_chart_source _ _, ?_⟩
    refine ⟨⟨hτi.1, c'.map_source (mem_chart_source _ _), fun h => ?_⟩, ?_⟩
    · have hx' : c.toSpaceTime (p₀, ⟨τ, h⟩) = x := hpτ
      rw [c'.left_inv (mem_chart_source _ _), hx']
      exact hxN
    · change |τ - τ| < ε
      rw [sub_self, abs_zero]
      exact hε
  have hp : 0 < limitRowStarDensity R hR x :=
    limitRowStarDensityPos Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat x hx
  have h4 := hEq hz
  simp only [hpτ'] at h4
  exact eq_of_ofReal_eq_of_pos h4 hp

end RicciFlow.Bamler.Structure
