/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Bamler.Volume.TransportSliceVolume
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-! # Uniform volume bounds for actual original P-star slices

A positive past buffer and the actual Ricci equation give one bound for every
slice of an original P-star rectangle. The coefficient is the existing Paper-I
transport-volume constant, independent of the particular compact manifold.
The oldest target slice and zero past duration are included. This is a source
producer for Bamler III `Lem_tdrrm_h`, not a limit-volume transfer theorem.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Volume
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original P-star slice has a uniform finite-volume bound from the actual
Ricci flow and a positive past buffer, including the oldest target slice. -/
theorem volume_parabolicNeighborhood_slice_le_of_ricciFlowOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (A Tminus Tplus : ℝ≥0) {α : ℝ} (hα : 0 < α) :
    let F := metricFlowOfRicciFlowOn hinterval hflow hK
    ∀ (q : SpaceTime F) (hq : (q.time : ℝ) ≤ b)
      (hpast : a ≤ (q.time : ℝ) - ((Tminus : ℝ) + α)),
      let hb : (q.time : ℝ) - Tminus ∈ D.carrier :=
        hslab ⟨by linarith only [hpast, hα], (sub_le_self _ Tminus.coe_nonneg).trans hq⟩
      ∀ (t : D.carrier), (t : ℝ) ∈ Icc a b →
        sliceVolume S.base.metric t
          {y | (⟨t, y⟩ : SpaceTime F) ∈
            F.parabolicNeighborhood q A Tminus Tplus hb} ≤
          ENNReal.ofReal
            (transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α) := by
  intro F q hq hpast hb t ht
  let hKs := hK a b hab hslab
  have hS := hflow.isSolutionOn_of_ordConnected hinterval hab hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo a b ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  have hqa : a ≤ (q.time : ℝ) := by linarith only [hpast, hα, Tminus.coe_nonneg]
  have hpast' : a ≤ (q.time : ℝ) - Tminus := by linarith only [hpast, hα]
  let q' : SlabPoint M a b := (q.point, ⟨q.time, hqa, hq⟩)
  let t' : Icc a b := ⟨t, ht⟩
  let N := (Function.update
    (fun τ => pointedNashEntropy S.base.metric K ((q.time : ℝ) - τ) q.time q.point) 0 0)
      (Tminus : ℝ)
  have hN : N ≤ 0 := by
    by_cases hz : (Tminus : ℝ) = 0
    · simp only [N, hz, Function.update_self, le_refl]
    · have hTm : (0 : ℝ) < Tminus := lt_of_le_of_ne Tminus.coe_nonneg (Ne.symm hz)
      dsimp only [N]
      rw [Function.update_of_ne hz]
      exact pointedNashEntropy_nonpos S hS hKs hg hq
        (fun s hs => hreg ⟨hs.1, hs.2.trans_le hq⟩)
        (fun s hs => hslab ⟨hs.1, hs.2.trans hq⟩)
        ⟨hTm, by linarith only [hpast']⟩ q.point
  have hvol := volume_transportNeighborhood_slice_le_entropy S hS hKs hg hreg hslab q'
    (r := 1) (A := A) (Tminus := Tminus) (Tplus := Tplus)
    zero_lt_one A.coe_nonneg Tminus.coe_nonneg hα
    (by simpa only [one_pow, mul_one] using hpast) (NeZero.pos _) t'
  simp only [one_pow, mul_one] at hvol
  have he : Real.exp N ≤ 1 := Real.exp_le_one_iff.mpr hN
  have hC := one_lt_transportSliceVolumeConstant (Module.finrank ℝ E)
    (A : ℝ) Tminus Tplus hα
  have hbound : (sliceVolume S.base.metric t).real
      {y : M | (y, t') ∈ transportNeighborhood S.base.metric K hKs q'
        A Tminus Tplus} ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α := by
    refine hvol.trans ?_
    exact (mul_le_mul_of_nonneg_left he (zero_lt_one.trans hC).le).trans_eq (mul_one _)
  have hset : {y : M | (⟨t, y⟩ : SpaceTime F) ∈
      F.parabolicNeighborhood q A Tminus Tplus hb} =
      {y : M | (y, t') ∈ transportNeighborhood S.base.metric K hKs q'
        A Tminus Tplus} := by
    ext y
    exact mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
      hinterval _ _ _ hab.le (hslab ⟨le_rfl, hab.le⟩) (hslab ⟨hab.le, le_rfl⟩)
      q' (y, t') A Tminus Tplus hpast'
  let : IsFiniteMeasure (sliceVolume S.base.metric t) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  rw [hset]
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hbound)

end RicciFlow.Bamler.Structure
