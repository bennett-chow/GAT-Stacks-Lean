/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineMass
import RicciFlow.Bamler.Structure.Prop17SplitConeAreaOne
import RicciFlow.Bamler.Structure.UnitSurfaceAreaBoundNative
import RicciFlow.Bamler.Structure.ParabolicCoverRegularSlab

/-! # The unit radius theorem from the cone layer of the engine

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof that
`Prop_eps_reg_codim_4_weaker` implies `Prop_reg_codim_4` (lines 6011–6043). If the
uniform one-coordinate static radius bound fails, the normalized oriented
counterexample rows (pole time zero, regular kernel slabs, selfsimilar,
tolerances tending to zero, entropy at most `-ε` eventually) are split static
rows with one coordinate. The cone layer of the shared engine with `k = 1`
(`Thm_limit_from_almost_cone` under `Aspt_working_ass` at `Δ = 3`, line 6034)
gives a compact oriented unit-curvature link whose Gaussian cone mass is at most
one, so its area is at most `4π e^W < 4π`, contradicting the area lower bound of
unit-curvature closed orientable surfaces.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The native one-coordinate static unit radius bound from the `k = 1` cone layer
of the shared engine and the working assumption at `Δ = 3`. -/
theorem unitOneSplitStaticRadiusBound_of_splitConeLimit
    (hdim : Module.finrank ℝ E = 4)
    (hWA : WorkingAssumptionStatement.{max u uE} E 3)
    (hcone : SplitConeLimitStatement.{max u uE} E 1 2 3) (A : ℝ) :
    UnitOneSplitStaticRadiusBound.{u} E A := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  by_contra hfail
  obtain ⟨X, _, hlim, _, hregular, _⟩ :=
      exists_regular_counterexample_sequence_of_unit_bound_failure hfail
  let Y (i : ℕ) := Classical.choice (exists_oriented_regular_covered_counterexample hdim (X i)
      (hregular i))
  have htol : Tendsto (fun i => (Y i).row.tolerance) atTop (𝓝 0) := by
    have heq : (fun i => (Y i).row.tolerance) = (fun i => (X i).tolerance) :=
      funext (fun i => (Y i).tolerance_eq)
    rw [heq]
    exact hlim
  obtain ⟨Z⟩ := exists_normalized_oriented_counterexamples_on_regular_slabs
    (fun i => (Y i).row) (fun i => (Y i).orientation) (fun i => (Y i).regular_slab) htol
  obtain ⟨ε, hε, hgap⟩ := exists_negative_entropy_gap_of_actual_oneSplitStatic_counterexamples
    hdim Z.rows Z.tolerance_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Z.tolerance_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let R : ℕ → ClosedUnitRicciSource.{max u uE} E := fun i => (Z.rows (i + N)).source
  let δ : ℕ → ℝ := fun i => (Z.rows (i + N)).tolerance
  let yR : ∀ i, Fin 1 → ℝ → (R i).data.M → ℝ := fun i => Classical.choose (Z.rows (i + N)).split
  have hrows : SplitStaticRows 1 Z.budget R δ yR :=
    { tolerance_pos := fun i => (Z.rows (i + N)).positive
      tolerance_tendsto := Z.tolerance_tendsto.comp (tendsto_add_atTop_nat N)
      tolerance_le := fun i => hN (i + N) (Nat.le_add_left N i)
      kernel_start := fun i => (Z.rows (i + N)).kernel_start_before
      regular := fun i => (Z.comparison (i + N)).regular_kernel_slab
        ((Y (Z.subsequence (i + N))).regular_slab)
      entropy := fun i => (Z.rows (i + N)).entropy_lower
      split := fun i => Classical.choose_spec (Z.rows (i + N)).split
      static := fun i => (Z.rows (i + N)).static }
  let t : ℕ → ℝ := fun i => (R i).time - 1
  have hage : ∀ i, (R i).time - t i ∈ Icc (1 : ℝ) 2 := fun i => by
    simp only [t, sub_sub_cancel]
    norm_num
  obtain ⟨C⟩ := hcone hdim rfl hWA Z.budget R δ yR hrows (fun i => Z.selfsimilar (i + N)) t hage
  have hslice : ∀ i, (R i).kernelStart ≤ t i ∧ t i ≤ (R i).time := by
    intro i
    have hδ := hrows.tolerance_pos i
    have hδ4 := hrows.tolerance_le i
    have hinv : (4 : ℝ) ≤ (δ i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ]
      linarith only [hδ4]
    have hks := hrows.kernel_start i
    simp only [splittingStart, one_pow, mul_one] at hks
    exact ⟨by simp only [t]; linarith only [hks, hinv], by simp only [t]; linarith only⟩
  have hmass := C.coneMass_le_one hslice
  let S : ClosedOrientedManifold.{max u uE} 2 :=
    { Carrier := C.Link
      orientation := C.link_orientation (fun i => Z.orientation (i + N)) }
  let g : SmoothRiemannianMetric (𝓡 2) S.Carrier := C.linkMetric
  have : Nonempty S.Carrier := C.link_nonempty
  have hcurv : RicciFlow.Geometry.UnitSurfaceCurvature S g := fun x V W => C.link_curvature x V W
  let _ : MeasurableSpace S.Carrier := borel S.Carrier
  have hfin := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := 𝓡 2) (M := S.Carrier) g
  have harea : riemannianVolumeMeasure (𝓡 2) S.Carrier g Set.univ ≤
      ENNReal.ofReal (Real.exp C.entropy * (4 * Real.pi)) :=
    area_le_of_split_cone_mass_one _ C.age_pos hmass
  have hlate : ∀ᶠ i in atTop, (R (C.subsequence i)).entropy ≤ -ε := by
    have h1 : Tendsto (fun i => C.subsequence i + N) atTop atTop :=
      tendsto_add_atTop_nat N |>.comp C.strictMono.tendsto_atTop
    exact (h1.eventually hgap).mono fun _ hi => hi.le
  have hW : C.entropy ≤ -ε := le_of_tendsto C.entropy_converges hlate
  exact not_negative_entropy_area_le_of_orientable_unit_link S g this hcurv
    (by linarith only [hW, hε]) harea

end RicciFlow.Bamler.Structure
