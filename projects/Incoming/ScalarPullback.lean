/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar equation.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets

/-! # Pulling the background and initial potential into one fixed chart

The same chart is used at every point of the compact set. In particular
the vector in the alternating form is the inverse chart derivative,
which need not be the identity away from the center.
-/

open Set Bundle Manifold MeasureTheory ComplexManifold
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof
open scoped ContDiff Manifold

noncomputable section
namespace MMPCheck

open private clock_form_square from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := M)

def scalarChartDiagonal (A : DifferentialForm II M 2) (x : M) (v z : E) : ℝ :=
  let c := chartAt E x
  let u := mfderiv II II c.symm z v
  A (c.symm z) ![u, J (c.symm z) u]

omit [FiniteDimensional ℂ E] in
theorem scalar_chart_diagonal_continuous (A : DifferentialForm II M 2) (x : M) (v : E) :
    ContinuousOn (scalarChartDiagonal A x v) (chartAt E x).target := by
  let c := chartAt E x
  have hr := ComplexManifold.maximalAtlas_real
    (IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x)
  have hd : c.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hr).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hr).mdifferentiableOn (by simp)⟩
  have hp := (clock_form_square A x v).continuousOn.comp c.continuousOn_symm
    (fun _ hz => c.map_target hz)
  refine hp.congr ?_
  intro z hz
  let L := (trivializationAt E (TangentSpace II) x).symmL ℝ (c.symm z)
  have h := DFunLike.congr_fun (hd.symm_comp_deriv (c.map_target hz)) (L v)
  have h' : mfderiv II II c.symm z v = L v := by
    rw [ContinuousLinearMap.comp_apply, show mfderiv II II c (c.symm z) (L v) = v from
      mfderiv_chartAt_symmL x (c.map_target hz) v, c.right_inv hz] at h
    exact h
  change A (c.symm z) ![mfderiv II II c.symm z v, J (c.symm z) (mfderiv II II c.symm z v)] =
    A (c.symm z) ![L v, J (c.symm z) (L v)]
  rw [h']

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem scalar_usc_on_chart [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] (x : M) {K : Set E}
    (hK : IsCompact K) (hs : K ⊆ (chartAt E x).target)
    {u : M → ℝ} (hu : UpperSemicontinuous u) {B : ℝ} (hb : ∀ y, |u y| ≤ B) :
    IntegrableOn (u ∘ (chartAt E x).symm) K μ := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hm : AEMeasurable (chartAt E x).symm (μ.restrict K) :=
    ((chartAt E x).continuousOn_symm.mono hs).aemeasurable hK.measurableSet
  apply Integrable.of_bound (hu.measurable.comp_aemeasurable hm).aestronglyMeasurable B
  exact ae_of_all _ fun z => by
    simpa only [Function.comp_apply, Real.norm_eq_abs] using hb ((chartAt E x).symm z)

end MMPCheck
end
