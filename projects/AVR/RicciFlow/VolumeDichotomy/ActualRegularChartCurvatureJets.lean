/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BufferedRegularCurvatureJets
import RicciFlow.VolumeDichotomy.ClosedLimitIntrinsic
import RicciFlow.VolumeDichotomy.RegularChartScalarTime

/-! # Appendix A derivative bounds on every regular chart of the actual closed limit -/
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

/-- The original model's common derivative constants pass through the single
physical diagonal to every regular chart of its actual closed limit. -/
theorem regular_chart_curvature_derivative_bounds_on_physical_limit
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {o' : M} (hzero : BallVolumeRatioLimit g o' 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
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
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let pos := fun n => hm.trans_le (hq n)
  let V := fun n => scalarDiagonalTail W.source n (q n)
  let D := X.closedNoncollapsedPresentation hh.le
    (fun n => (V n).scalarRecanonicalMetric (j n) (pos n))
    (fun n => (V n).scalarRecanonicalRicciFlowOn (n := n) (j n) (pos n) (hs n) le_rfl)
    (fun n => W.scalarClosedCenter n (q n) (V n) (p n) (j n)) b hN
  obtain ⟨Cj,hCj,hbound⟩ := W.exists_regular_comparison_curvature_derivative_constants
    hdim hzero κ hcompare hreg hexclude
  refine ⟨Cj,hCj,?_⟩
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
  obtain ⟨c⟩ := hsmooth hdim hh.le b X.limit X.allTimes X.futureContinuous X.pole D φ t ht x
  exact hbound hh τ.2 hm hsmall q hq hs p hf hesc K U hKU j hret
    (hmom t τ.2) X.seq X.seq_strict.tendsto_atTop (φ.metric t) x mass hpos c

/-- The shared Appendix A spatial constants also yield one shared scalar-time
constant, through the genuine scalar evolution on all regular charts. -/
theorem regular_chart_curvature_and_scalar_time_bounds_on_physical_limit
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {o' : M} (hzero : BallVolumeRatioLimit g o' 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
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
  obtain ⟨Cj,hCj,hbound⟩ := W.regular_chart_curvature_derivative_bounds_on_physical_limit
    hdim hzero κ hcompare hreg hexclude hsmooth hh hm hsmall q hq hs p hf hesc
    K U hKU j hret hmom hN X
  let Ctime := (4 : ℝ) ^ 6 * Cj 2 + 2 * (4 : ℝ) ^ 4 * Cj 0 ^ 2
  have hCt : 0 < Ctime := by
    have h₂ := hCj 2
    dsimp [Ctime]
    positivity
  refine ⟨Cj,Ctime,hCj,hCt,?_⟩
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
  obtain ⟨c⟩ := hsmooth hdim hh.le b X.limit X.allTimes X.futureContinuous X.pole D φ t ht x
  have hφ : φ.dim = 4 := c.dimension_eq.trans hdim
  have h₀ := hbound φ t ht x 0
  have h₂ := hbound φ t ht x 2
  have he : (1 : ℝ) + 2 / 2 = 2 := by norm_num
  simp only [Nat.cast_zero,zero_div,add_zero,Real.rpow_one] at h₀
  simp only [Nat.cast_ofNat,he,Real.rpow_two] at h₂
  have hb := regularChart_abs_scalar_time_deriv_le_relative φ ht x h₀ h₂
  simpa only [Ctime,hφ,Nat.cast_ofNat] using hb

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
