/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171StepThreeChildren
import RicciFlow.Bamler.Structure.Prop173EntropyGapGen
import RicciFlow.Bamler.Structure.Prop173StagedChartsGen
import RicciFlow.Bamler.Structure.UnitSurfaceAreaBoundNative

/-! # The `Δ = 3` cone contradiction in dimension `n` (`Prop171StepThreeAssemblyStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_reg_codim_4`,
lines 6029–6043. For `n ≥ 3` and `k = n - 3`: if the unit selfsimilar radius bound fails,
the oriented normalized counterexample rows (`OrientedNormalizedRowsThreeStatement`) are
split static rows with `n - 3` coordinates whose pole radii tend to zero, so their entropy is
eventually at most `-ε < 0` (`NormalizedSplitRowsGen.exists_entropy_gap`,
`negativeEntropyGapGen`). At the slices `t = -1` the diagonal cone premise `(n - 3, 2, 3)`
gives a cone limit with a compact oriented two-dimensional unit-curvature link of area at most
`4π e^{W∞}` (`ConeLinkThreeAreaBoundStatement`), with `W∞ ≤ -ε < 0`. This contradicts the area
lower bound `4π` for closed orientable unit-curvature surfaces
(`not_negative_entropy_area_le_of_orientable_unit_link`).

The proof follows the four-dimensional template
`unitOneSplitStaticRadiusBound_of_splitConeLimit` (`Prop17ConeEngineAssembly.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **The `Δ = 3` cone contradiction** (`Prop171StepThreeAssemblyStatement`), every
`n ≥ 3`, `k = n - 3`. `RF-30-arxiv-2.tex` lines 6029–6043. -/
theorem prop171StepThreeAssembly : Prop171StepThreeAssemblyStatement.{u} := by
  intro hNorm hArea n h3 hWA hCone A
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  by_contra hfail
  obtain ⟨Z, -, htol⟩ := exists_splitStaticSelfsimilar_counterexample_sequenceGen hfail
  obtain ⟨X, δ, y, hrows, hbad, horient⟩ := hNorm n h3 A Z htol
  have hrad : Tendsto (fun i => (X i).radius) atTop (𝓝 0) := by
    have hδ : Tendsto (fun i => ENNReal.ofReal (δ i)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal hrows.tolerance_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun _ => zero_le) (fun i => (hbad i).le)
  obtain ⟨ε, hε, hgap⟩ :=
    hrows.exists_entropy_gap (negativeEntropyGapGen n) hdim (by omega) hrad
  let t : ℕ → ℝ := fun _ => -1
  have hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2 := fun i => by
    simp only [t, hrows.time_eq i]
    norm_num
  have hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint := fun i => by
    rw [hrows.time_eq i]
    exact hrows.selfsimilar i
  obtain ⟨S⟩ := hCone (by omega) hdim (by omega) hWA (A + 1) X δ y
    hrows.toSplitStaticRows hself t hage
  have hslice : ∀ i, (X i).kernelStart ≤ t i ∧ t i < (X i).time := by
    intro i
    have hδ := hrows.tolerance_pos i
    have hδ4 := hrows.tolerance_le i
    have hinv : (4 : ℝ) ≤ (δ i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ]
      linarith only [hδ4]
    have hks := hrows.kernel_start i
    simp only [splittingStart, one_pow, mul_one] at hks
    rw [hrows.time_eq i]
    exact ⟨by simp only [t]; linarith only [hks, hinv], by simp only [t]; norm_num⟩
  have harea := hArea n h3 X y t S hslice
  let L : ClosedOrientedManifold.{u} 2 :=
    { Carrier := S.Link
      orientation := S.link_orientation fun i => Classical.choice (horient i) }
  have hne : Nonempty L.Carrier := S.link_nonempty
  have hcurv : RicciFlow.Geometry.UnitSurfaceCurvature L S.linkMetric :=
    fun x V W => S.link_curvature x V W
  have hlate : ∀ᶠ i in atTop, (X (S.subsequence i)).entropy ≤ -ε :=
    (S.strictMono.tendsto_atTop.eventually hgap).mono fun _ hi => hi.le
  have hW : S.entropy ≤ -ε := le_of_tendsto S.entropy_converges hlate
  exact not_negative_entropy_area_le_of_orientable_unit_link L S.linkMetric hne hcurv
    (by linarith only [hW, hε]) harea

end RicciFlow.Bamler.Structure
