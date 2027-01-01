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

/-! # Scaled volume bounds for original P-star slices -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Volume
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure
universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual source P-star slice has the dimensionally scaled uniform volume bound. -/
theorem volume_parabolicNeighborhood_scaled_slice_le_of_ricciFlowOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    {r : ℝ≥0} (hr : 0 < (r : ℝ)) (A Tminus Tplus : ℝ≥0) {α : ℝ} (hα : 0 < α) :
    let F := metricFlowOfRicciFlowOn hinterval hflow hK
    ∀ (q : SpaceTime F) (hq : (q.time : ℝ) ≤ b)
      (hpast : a ≤ (q.time : ℝ) - ((Tminus : ℝ) + α) * (r : ℝ) ^ 2),
      let hb : (q.time : ℝ) - (Tminus * r ^ 2 : ℝ≥0) ∈ D.carrier :=
        hslab ⟨by
          change a ≤ (q.time : ℝ) - (Tminus : ℝ) * (r : ℝ) ^ 2
          nlinarith only [hpast, mul_pos hα (sq_pos_of_pos hr)],
          (sub_le_self _ (NNReal.coe_nonneg _)).trans hq⟩
      ∀ (t : D.carrier), (t : ℝ) ∈ Icc a b →
        sliceVolume S.base.metric t
          {y | (⟨t, y⟩ : SpaceTime F) ∈
            F.parabolicNeighborhood q (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hb} ≤
          ENNReal.ofReal
            (transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
              (r : ℝ) ^ Module.finrank ℝ E) := by
  intro F q hq hpast hb t ht
  let hKs := hK a b hab hslab
  have hS := hflow.isSolutionOn_of_ordConnected hinterval hab hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo a b ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  have hw : 0 ≤ (Tminus : ℝ) * (r : ℝ) ^ 2 := mul_nonneg Tminus.coe_nonneg (sq_nonneg _)
  have hbuffer : 0 < α * (r : ℝ) ^ 2 := mul_pos hα (sq_pos_of_pos hr)
  have hpast' : a ≤ (q.time : ℝ) - (Tminus : ℝ) * (r : ℝ) ^ 2 := by
    nlinarith only [hpast, hbuffer]
  have hqa : a ≤ (q.time : ℝ) := hpast'.trans (sub_le_self _ hw)
  let q' : SlabPoint M a b := (q.point, ⟨q.time, hqa, hq⟩)
  let t' : Icc a b := ⟨t, ht⟩
  let N := (Function.update
    (fun τ => pointedNashEntropy S.base.metric K ((q.time : ℝ) - τ) q.time q.point) 0 0)
      ((Tminus : ℝ) * (r : ℝ) ^ 2)
  have hN : N ≤ 0 := by
    by_cases hz : (Tminus : ℝ) * (r : ℝ) ^ 2 = 0
    · simp only [N, hz, Function.update_self, le_refl]
    · have hwait : 0 < (Tminus : ℝ) * (r : ℝ) ^ 2 := lt_of_le_of_ne hw (Ne.symm hz)
      dsimp only [N]
      rw [Function.update_of_ne hz]
      exact pointedNashEntropy_nonpos S hS hKs hg hq
        (fun s hs => hreg ⟨hs.1, hs.2.trans_le hq⟩)
        (fun s hs => hslab ⟨hs.1, hs.2.trans hq⟩)
        ⟨hwait, by linarith only [hpast']⟩ q.point
  have hvol := volume_transportNeighborhood_slice_le_entropy S hS hKs hg hreg hslab q'
    (r := (r : ℝ)) (A := (A : ℝ)) (Tminus := (Tminus : ℝ)) (Tplus := (Tplus : ℝ))
    hr A.coe_nonneg Tminus.coe_nonneg hα hpast (NeZero.pos _) t'
  have he : Real.exp N ≤ 1 := Real.exp_le_one_iff.mpr hN
  have hC := one_lt_transportSliceVolumeConstant (Module.finrank ℝ E)
    (A : ℝ) Tminus Tplus hα
  have hbound : (sliceVolume S.base.metric t).real
      {y : M | (y, t') ∈ transportNeighborhood S.base.metric K hKs q'
        ((A : ℝ) * (r : ℝ)) ((Tminus : ℝ) * (r : ℝ) ^ 2)
        ((Tplus : ℝ) * (r : ℝ) ^ 2)} ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
        (r : ℝ) ^ Module.finrank ℝ E := by
    refine hvol.trans ?_
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (zero_lt_one.trans hC).le)
      (pow_nonneg r.coe_nonneg (Module.finrank ℝ E))
    simpa only [mul_one, N, q', SolutionOn.family_metric] using hh
  have hset : {y : M | (⟨t, y⟩ : SpaceTime F) ∈
      F.parabolicNeighborhood q (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hb} =
      {y : M | (y, t') ∈ transportNeighborhood S.base.metric K hKs q'
        ((A : ℝ) * (r : ℝ)) ((Tminus : ℝ) * (r : ℝ) ^ 2)
        ((Tplus : ℝ) * (r : ℝ) ^ 2)} := by
    ext y
    exact mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
      hinterval _ _ _ hab.le (hslab ⟨le_rfl, hab.le⟩) (hslab ⟨hab.le, le_rfl⟩)
      q' (y, t') (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)
      (by simpa only [q', NNReal.coe_mul, NNReal.coe_pow] using hpast')
  let : IsFiniteMeasure (sliceVolume S.base.metric t) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  rw [hset]
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hbound)

end RicciFlow.Bamler.Structure
