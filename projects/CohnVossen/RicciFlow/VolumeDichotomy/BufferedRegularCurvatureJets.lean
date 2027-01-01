/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BufferedPointRecenter
import RicciFlow.VolumeDichotomy.PhysicalCurvatureJetRows
import RicciFlow.VolumeDichotomy.RegularComparisonCurvatureJets
import RicciFlow.VolumeDichotomy.RegularComparisonCore
import RicciFlow.VolumeDichotomy.RegularComparisonProbes
import RicciFlow.VolumeDichotomy.CurvatureBufferProbes
import RicciFlow.VolumeDichotomy.RecenteredCurvatureSign

/-! # Common curvature derivative constants on regular comparisons -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Bamler
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- The SAME Appendix A constants bound all intrinsic curvature derivatives
on every positive-mass regular comparison chart of the retained physical rows.
The constants are chosen before the row, time, chart and point. -/
theorem exists_regular_comparison_curvature_derivative_constants
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {o' : M} (hzero : BallVolumeRatioLimit g o' 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ Cj : ℕ → ℝ, (∀ r, 0 < Cj r) ∧
    ∀ {h t m : ℝ} (_hh : 0 < h) (_ht : t < h) (hm : 0 < m) (_hsmall : h ≤ m/2)
      (q : ℕ → ℝ) (hq : ∀ n, m ≤ q n) (hs : ∀ n, h ≤ q n/2) (p : ℕ → M),
      Tendsto (fun n => f (p n)) atTop atTop →
      Tendsto (fun n => q n/f (p n)) atTop (𝓝 0) →
      ∀ (K U : ℕ → Set M)
        (_hKU : ModelBufferDomains hn (h := h) q (fun n => hm.trans_le (hq n)) p K U)
        (j : ℕ → ℕ),
      (∀ᶠ n in atTop, W.retainsScalarBuffer (fun y s => κ y s)
        n (j n) (p n) (hm.trans_le (hq n)) (hs n) (K n) (U n) ∧
        W.retainsScalarCurvature n (j n) (closure (U n)) (hm.trans_le (hq n)) h ∧
        W.retainsScalarCurvatureJets n (j n) (closure (U n)) (hm.trans_le (hq n)) h) →
      (∃ V : ℝ, ∀ᶠ n in atTop,
        let u := localSignCenteredPotential hn (q n) (f (p n)) t
        let ν := transportedPoleMeasure hn (fun y s => κ y s) (q n) h (p n) t
        Integrable (fun x => (u x) ^ 2) ν ∧ (∫ x, (u x) ^ 2 ∂ν) ≤ V) →
      ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
      ∀ {d : ℕ} {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
        [IsManifold (𝓡 d) ∞ D] [T2Space D] [SigmaCompactSpace D]
        (gD : SmoothRiemannianMetric (𝓡 d) D) (x : D) (mass : Set D → ℝ),
      (∀ A : Set D, A ∈ 𝓝 x → 0 < mass A) →
      RegularSliceComparison gD x
        (fun i => W.scalarPhysicalMetric (k i) (j (k i)) (hm.trans_le (hq (k i))) t)
        (fun i => W.scalarPhysicalMeasure (k i) (j (k i)) (p (k i))
          (hm.trans_le (hq (k i))) (hs (k i)) t) mass →
      ∀ r : ℕ, curvDerivNorm r gD x ≤ Cj r*(metricScalarAt gD x)^((1 : ℝ)+(r : ℝ)/2) := by
  obtain ⟨Ctime,Cj,hCt,hCj,hmodel⟩ := zero_avr_recentered_derivative_bounds hn hdim hzero κ
    hcompare hreg hexclude
  refine ⟨Cj,hCj,?_⟩
  intro h t m hh ht hm hsmall q hq hs p hf hesc K U hKU j hret hmom k hk
    d D _ _ _ _ _ gD x mass hpos c
  let l := k ∘ c.seq
  have hl : Tendsto l atTop atTop := hk.comp c.strict.tendsto_atTop
  let pos := fun n => hm.trans_le (hq n)
  let Φ := fun i => W.scalarPhysicalMap (l i) (j (l i)) (q (l i))
  let z := fun i => c.embed i ⟨x,c.contains⟩
  let y := fun i => (Φ i).symm (z i)
  let g' := fun i => W.scalarPhysicalMetric (l i) (j (l i)) (pos (l i)) t
  let G := fun i => localSignScaledMetric hn (q (l i)) (pos (l i)) t
  let S := metricScalarAt (gD.restrictOpen c.domain) ⟨x,c.contains⟩
  obtain ⟨A,a,R,_,ha,hR,hA⟩ := c.exists_kernel_core hpos
  obtain ⟨hlifts,hratio⟩ := W.recenter_on_buffered_diagonal _ hh ht hm q hq hs p hf K U hKU j
    (hret.mono fun _ hi => hi.1) hmom l hl z (fun i => c.embed i '' A) ha hR hA
  have hy : ∀ᶠ i in atTop, y i ∈ closure (U (l i)) ∧ Φ i (y i) = z i := by
    filter_upwards [hlifts] with i hi
    exact ⟨subset_closure hi.2,(Φ i).right_inv hi.1⟩
  have hwin : ∀ᶠ i in atTop, t ∈ Icc (-((l i : ℝ) + 1)) h := by
    filter_upwards [hl.eventually (eventually_mem_bufferWindow ht)] with i hi
    exact Ioo_subset_Icc_self ((bufferWindow_endpoints hh _).2 hi)
  have hscalarError := W.physical_scalar_error_tendsto_zero q pos h (fun n => closure (U n)) j
    (hret.mono fun _ hi => hi.2.1) l hl (fun _ => t) y z hwin hy
  change Tendsto (fun i => metricScalarAt (g' i) (z i) -
    metricScalarAt (G i) (y i)) atTop (𝓝 0) at hscalarError
  have hsrcScalar : Tendsto (fun i => metricScalarAt (g' i) (z i)) atTop (𝓝 S) := c.scalar_tendsto
  have hmodelScalar : Tendsto (fun i => metricScalarAt (G i) (y i)) atTop (𝓝 S) := by
    simpa only [sub_sub_cancel,sub_zero] using hsrcScalar.sub hscalarError
  have hbound : ∀ᶠ i in atTop, metricScalarAt (G i) (y i) ≤ max 0 (S+1) :=
    (hmodelScalar.eventually (gt_mem_nhds (lt_add_one S))).mono fun _ hi =>
      hi.le.trans (le_max_right _ _)
  have hest := hmodel (q ∘ l) (fun i => f (p (l i))) (fun _ => t) y m |t| (max 0 (S+1))
    hm (abs_nonneg t) (le_max_left _ _) (fun i => hq (l i)) (fun _ => le_rfl)
    (fun _ => ht.le.trans hsmall) (hf.comp hl) (hesc.comp hl) hratio hbound
  intro r
  have herror := W.physical_curvature_derivative_error_tendsto_zero q pos h
    (fun n => closure (U n)) j (hret.mono fun _ hi => hi.2.2)
    l hl (fun _ => t) y z hwin hy r
  change Tendsto (fun i => curvDerivNorm r (g' i) (z i) -
    curvDerivNorm r (G i) (y i)) atTop (𝓝 0) at herror
  have hsrcNorm : Tendsto (fun i => curvDerivNorm r (g' i) (z i)) atTop
      (𝓝 (curvDerivNorm r (gD.restrictOpen c.domain) ⟨x,c.contains⟩)) := c.curvDerivNorm_tendsto r
  have hmodelNorm : Tendsto (fun i => curvDerivNorm r (G i) (y i)) atTop
      (𝓝 (curvDerivNorm r (gD.restrictOpen c.domain) ⟨x,c.contains⟩)) := by
    simpa only [sub_sub_cancel,sub_zero] using hsrcNorm.sub herror
  have hpow : Tendsto (fun i => Cj r * (metricScalarAt (G i) (y i)) ^
      ((1 : ℝ) + (r : ℝ) / 2)) atTop (𝓝 (Cj r * S ^ ((1 : ℝ) + (r : ℝ) / 2))) :=
    (hmodelScalar.rpow_const (p := (1 : ℝ) + (r : ℝ) / 2)
      (Or.inr (by positivity))).const_mul (Cj r)
  have hle : curvDerivNorm r (gD.restrictOpen c.domain) ⟨x,c.contains⟩ ≤
      Cj r * S ^ ((1 : ℝ) + (r : ℝ) / 2) :=
    le_of_tendsto_of_tendsto hmodelNorm hpow (hest.mono fun _ hi => hi.1 r)
  simpa only [S,curvDerivNorm_restrictOpen,metricScalarAt_restrictOpen] using hle
end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
