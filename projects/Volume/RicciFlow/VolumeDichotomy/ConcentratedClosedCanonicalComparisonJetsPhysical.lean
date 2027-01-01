/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalComparisonJets
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.VolumeDichotomy.RegularChartScalarTime
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # Shared canonical curvature jets on actual physical-limit regular charts

A fixed comparison-jet contract is assembled on the genuine closed limit,
using its actual positive-mass charts and original physical diagonal. -/

noncomputable section
open Bamler.MetricFlow Bamler.SmoothFlow RicciFlow.Bamler.Entropy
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
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N]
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

/-- With the derivative sequence fixed before the physical data, all actual
regular charts inherit those same constants. This assembly is independent
of which analytic theorem produced the comparison-jet contract. -/
theorem regular_chart_derivative_bounds_on_physical_limit_of_comparison_concentrated
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) (μ : M → ℝ → Measure M) (Cj : ℕ → ℝ)
    (H : PhysicalComparisonCurvatureDerivativeBounds.{_, _, _, u} W μ Cj)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    {h m : ℝ} (hh : 0 < h) (hm : 0 < m) (hsmall : h ≤ m / 2)
    (q : ℕ → ℝ) (hq : ∀ n, m ≤ q n) (hs : ∀ n, h ≤ q n / 2) (p : ℕ → M)
    (hf : Tendsto (fun n => f (p n)) atTop atTop)
    (hesc : Tendsto (fun n => q n / f (p n)) atTop (𝓝 0)) (K U : ℕ → Set M)
    (hKU : ModelBufferDomains hn (h := h) q (fun n => hm.trans_le (hq n)) p K U)
    (j : ℕ → ℕ) (hret : ∀ᶠ n in atTop, W.retainsScalarBuffer μ
      n (j n) (p n) (hm.trans_le (hq n)) (hs n) (K n) (U n) ∧
      W.retainsScalarCurvature n (j n) (closure (U n)) (hm.trans_le (hq n)) h ∧
      W.retainsScalarCurvatureJets n (j n) (closure (U n)) (hm.trans_le (hq n)) h)
    (hmom : ∀ t < h, ∃ V : ℝ, ∀ᶠ n in atTop,
      let u := localSignCenteredPotential hn (q n) (f (p n)) t
      let ν := transportedPoleMeasure hn μ (q n) h (p n) t
      Integrable (fun x => (u x) ^ 2) ν ∧ (∫ x, (u x) ^ 2 ∂ν) ≤ V)
    {b : ℝ} (hN : ∀ᶠ n in atTop, b ≤ W.scalarPoleNash n (j n) (p n) (hm.trans_le (hq n)) (hs n))
    (X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
      (fun n => W.scalarClosedPair n (j n) (p n) (hm.trans_le (hq n)) hh.le (hs n))) :
    ∀ (φ : X.strictPast.RegularChart) (t : ℝ), t ∈ φ.openTimes → ∀ x : φ.Carrier,
      ∀ r : ℕ, curvDerivNorm r (φ.metric t) x ≤
        Cj r * (metricScalarAt (φ.metric t) x) ^ ((1 : ℝ) + (r : ℝ) / 2) := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let pos := fun n => hm.trans_le (hq n)
  let V := fun n => scalarDiagonalTail W.source n (q n)
  let D := X.closedNoncollapsedPresentation hh.le
    (fun n => (V n).scalarRecanonicalMetric (j n) (pos n))
    (fun n => (V n).scalarRecanonicalRicciFlowOn (n := n) (j n) (pos n) (hs n) le_rfl)
    (fun n => W.scalarClosedCenter n (q n) (V n) (p n) (j n)) b hN
  intro φ t ht x
  let τ := (⟨t,φ.times_subset ht.1⟩ : Iio h)
  let τ' : X.limit.times := ⟨t,X.allTimes.ge (show t ≤ h from le_of_lt (show t < h from τ.2))⟩
  let ν := (X.limit.conjugate.probability τ' : Measure (X.limit.flow.Slice τ'))
  let mass := fun C : Set φ.Carrier => ν.real (φ.slice ⟨t, ht.1⟩ '' C)
  have hpos : ∀ C : Set φ.Carrier, C ∈ 𝓝 x → 0 < mass C := by
    intro C hC
    have hopen := regularChart_isOpenMap_slice φ ⟨t, ht.1⟩
      (isLeftAccumulationTime_of_isOpen isOpen_Iio τ.2)
    have hp : φ.slice ⟨t,ht.1⟩ x ∈ ν.support := by
      rw [show ν.support = univ from X.limit.fullSupport τ']
      trivial
    have hm := (Measure.mem_support_iff_forall (μ := ν) _).1 hp _ (hopen.image_mem_nhds hC)
    exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  obtain ⟨c⟩ := hsmooth hdim hh.le b X.limit X.allTimes X.futureContinuous X.pole
    (by simpa only [hdim] using (X.bounds _ Subset.rfl).concentrated) D φ t ht x
  exact H hh τ.2 hm hsmall q hq hs p hf hesc K U hKU j hret
    (hmom t τ.2) X.seq X.seq_strict.tendsto_atTop (φ.metric t) x mass hpos c

/-- The canonical closed-flow test supplies the original physical regular-
chart derivative estimates, without universal heat-coordinate approximation.
The preceding comparison contract fixes the same constants for all charts. -/
theorem regular_chart_derivative_bounds_on_physical_limit_of_closed_regularity_concentrated
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {o' : M} (hzero : BallVolumeRatioLimit g o' 0)
    (κ : M → Kernel ℝ M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    {h m : ℝ} (hh : 0 < h) (hm : 0 < m) (hsmall : h ≤ m / 2)
    (q : ℕ → ℝ) (hq : ∀ n, m ≤ q n) (hs : ∀ n, h ≤ q n / 2) (p : ℕ → M)
    (hf : Tendsto (fun n => f (p n)) atTop atTop)
    (hesc : Tendsto (fun n => q n / f (p n)) atTop (𝓝 0)) (K U : ℕ → Set M)
    (hKU : ModelBufferDomains hn (h := h) q (fun n => hm.trans_le (hq n)) p K U)
    (j : ℕ → ℕ) (hret : ∀ᶠ n in atTop, W.retainsScalarBuffer (fun y s => κ y s)
      n (j n) (p n) (hm.trans_le (hq n)) (hs n) (K n) (U n) ∧
      W.retainsScalarCurvature n (j n) (closure (U n)) (hm.trans_le (hq n)) h ∧
      W.retainsScalarCurvatureJets n (j n) (closure (U n)) (hm.trans_le (hq n)) h)
    (hmom : ∀ t < h, ∃ V : ℝ, ∀ᶠ n in atTop,
      let u := localSignCenteredPotential hn (q n) (f (p n)) t
      let ν := transportedPoleMeasure hn (fun y s => κ y s) (q n) h (p n) t
      Integrable (fun x => (u x) ^ 2) ν ∧ (∫ x, (u x) ^ 2 ∂ν) ≤ V)
    {b : ℝ} (hN : ∀ᶠ n in atTop, b ≤ W.scalarPoleNash n (j n) (p n) (hm.trans_le (hq n)) (hs n))
    (X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
      (fun n => W.scalarClosedPair n (j n) (p n) (hm.trans_le (hq n)) hh.le (hs n))) :
    ∃ Cj : ℕ → ℝ, (∀ r, 0 < Cj r) ∧
    ∀ (φ : X.strictPast.RegularChart) (t : ℝ), t ∈ φ.openTimes → ∀ x : φ.Carrier,
      ∀ r : ℕ, curvDerivNorm r (φ.metric t) x ≤
        Cj r * (metricScalarAt (φ.metric t) x) ^ ((1 : ℝ) + (r : ℝ) / 2) := by
  obtain ⟨Cj,hCj,H⟩ := W.exists_physical_comparison_derivative_constants_of_closed_regularity
    hdim hzero κ hcompare h17 hmin hexclude
  refine ⟨Cj,hCj,?_⟩
  exact W.regular_chart_derivative_bounds_on_physical_limit_of_comparison_concentrated hdim _ Cj
    H hsmooth
    hh hm hsmall q hq hs p hf hesc K U hKU j hret hmom hN X

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
