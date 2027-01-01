/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConcentratedClosedCanonicalComparisonJetsPhysical
import RicciFlow.VolumeDichotomy.RegularChartScalarTime
import RicciFlow.VolumeDichotomy.ClosedCanonicalComparisonJetsTime
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # The shared scalar-time constant on actual physical regular charts -/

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

/-- The same fixed comparison derivative sequence yields a single positive
scalar-time constant on every physical regular chart, through its native
scalar evolution and actual dimension. No direct time-jet comparison or
strictly positive limiting scalar is required. -/
theorem regular_chart_derivative_and_time_bounds_on_physical_limit_of_comparison_concentrated
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) (μ : M → ℝ → Measure M) (Cj : ℕ → ℝ)
    (hCj : ∀ r, 0 < Cj r) (H : PhysicalComparisonCurvatureDerivativeBounds.{_, _, _, u} W μ Cj)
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
    0 < closedCanonicalComparisonScalarTimeConstant Cj ∧
    ∀ (φ : X.strictPast.RegularChart) (t : ℝ), t ∈ φ.openTimes → ∀ x : φ.Carrier,
      (∀ r : ℕ, curvDerivNorm r (φ.metric t) x ≤
        Cj r * (metricScalarAt (φ.metric t) x) ^ ((1 : ℝ) + (r : ℝ) / 2)) ∧
      |deriv (fun s => metricScalarAt (φ.metric s) x) t| ≤
        closedCanonicalComparisonScalarTimeConstant Cj * (metricScalarAt (φ.metric t) x) ^ 2 := by
  have hbound := W.regular_chart_derivative_bounds_on_physical_limit_of_comparison_concentrated
    hdim μ Cj H hsmooth hh hm hsmall q hq hs p hf hesc K U hKU j hret hmom hN X
  let Ctime := closedCanonicalComparisonScalarTimeConstant Cj
  have hCt : 0 < Ctime := by
    have h₂ := hCj 2
    dsimp [Ctime,closedCanonicalComparisonScalarTimeConstant]
    positivity
  refine ⟨hCt,?_⟩
  intro φ t ht x
  refine ⟨hbound φ t ht x,?_⟩
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let pos := fun n => hm.trans_le (hq n)
  let V := fun n => scalarDiagonalTail W.source n (q n)
  let D := X.closedNoncollapsedPresentation hh.le
    (fun n => (V n).scalarRecanonicalMetric (j n) (pos n))
    (fun n => (V n).scalarRecanonicalRicciFlowOn (n := n) (j n) (pos n) (hs n) le_rfl)
    (fun n => W.scalarClosedCenter n (q n) (V n) (p n) (j n)) b hN
  obtain ⟨c⟩ := hsmooth hdim hh.le b X.limit X.allTimes X.futureContinuous X.pole
    (by simpa only [hdim] using (X.bounds _ Subset.rfl).concentrated) D φ t ht x
  have hφ : φ.dim = 4 := c.dimension_eq.trans hdim
  have h₀ := hbound φ t ht x 0
  have h₂ := hbound φ t ht x 2
  have he : (1 : ℝ) + 2 / 2 = 2 := by norm_num
  simp only [Nat.cast_zero,zero_div,add_zero,Real.rpow_one] at h₀
  simp only [Nat.cast_ofNat,he,Real.rpow_two] at h₂
  have hb := regularChart_abs_scalar_time_deriv_le_relative φ ht x h₀ h₂
  simpa only [closedCanonicalComparisonScalarTimeConstant,hφ,Nat.cast_ofNat] using hb

/-- The canonical closed-flow result supplies both the physical regular-
chart spatial jets and the scalar-time estimate, with their original
minimal kernel and every genuine retained comparison map preserved. -/
theorem regular_chart_derivative_and_time_bounds_on_physical_limit_of_closed_regularity_concentrated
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
    ∃ (Cj : ℕ → ℝ) (Ctime : ℝ), (∀ r, 0 < Cj r) ∧ 0 < Ctime ∧
    ∀ (φ : X.strictPast.RegularChart) (t : ℝ), t ∈ φ.openTimes → ∀ x : φ.Carrier,
      (∀ r : ℕ, curvDerivNorm r (φ.metric t) x ≤
        Cj r * (metricScalarAt (φ.metric t) x) ^ ((1 : ℝ) + (r : ℝ) / 2)) ∧
      |deriv (fun s => metricScalarAt (φ.metric s) x) t| ≤
        Ctime * (metricScalarAt (φ.metric t) x) ^ 2 := by
  obtain ⟨Cj,hCj,H⟩ := W.exists_physical_comparison_derivative_constants_of_closed_regularity
    hdim hzero κ hcompare h17 hmin hexclude
  obtain ⟨hCtime,hbound⟩ :=
    W.regular_chart_derivative_and_time_bounds_on_physical_limit_of_comparison_concentrated
      hdim _ Cj hCj H hsmooth hh hm hsmall q hq hs p hf hesc K U hKU j hret hmom hN X
  exact ⟨Cj,closedCanonicalComparisonScalarTimeConstant Cj,hCj,hCtime,hbound⟩

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
