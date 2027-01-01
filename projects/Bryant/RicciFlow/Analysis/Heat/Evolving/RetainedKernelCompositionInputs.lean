/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelRetentionInputs
import RicciFlow.Analysis.Integration.Measure.DensityTailProduct
import RicciFlow.Geometry.Metric.CoreTestInputs
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelIntegrable

/-! # Actual composition test transport and cap error -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The actual cap pairing with the transported compact test is exactly its
original-volume retained pairing. No limiting argument occurs in this identity. -/
theorem ClosedKernelCore.integral_cap_test_eq_original
    (A : ClosedKernelCore.{u} J g a b L C) (x : A.source) (s t : ℝ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ A.source) :
    let q := (Subtype.val : A.target → A.N).extend
      (fun y : A.target => f (A.core.symm y).val) 0
    (∫ y, A.kernel (A.core x).val t y s * q y ∂sliceVolume A.metric s) =
      ∫ y, A.pullbackKernel x.val t y s * f y ∂riemannianVolumeMeasure I M (g s) := by
  let : SigmaCompactSpace A.source := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I A.source.isOpen)
  have heq := RicciFlow.Geometry.Metric.integral_core_test_transport (g s) (A.metric s)
    A.source A.target A.core (A.pullback s) hf hc hs
    (fun y => A.kernel (A.core x).val t y s)
  exact heq.trans (A.integral_pullbackKernel_mul_earlier_eq x s t f).symm

/-- Both factors in a fixed compact composition test transport through the same
actual core at the intermediate canonical volume. -/
theorem ClosedKernelCore.integral_cap_composition_test_eq_original
    (A : ClosedKernelCore.{u} J g a b L C) (x y : A.source) (s r t : ℝ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ A.source) :
    let q := (Subtype.val : A.target → A.N).extend
      (fun z : A.target => f (A.core.symm z).val) 0
    (∫ z, A.kernel (A.core x).val t z r * A.kernel z r (A.core y).val s * q z
      ∂sliceVolume A.metric r) =
      ∫ z, A.pullbackKernel x.val t z r * A.pullbackKernel z r y.val s * f z
        ∂riemannianVolumeMeasure I M (g r) := by
  let : SigmaCompactSpace A.source := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I A.source.isOpen)
  have heq := RicciFlow.Geometry.Metric.integral_core_test_transport (g r) (A.metric r)
    A.source A.target A.core (A.pullback r) hf hc hs
    (fun z => A.kernel (A.core x).val t z r * A.kernel z r (A.core y).val s)
  dsimp only
  refine heq.trans ?_
  have hcore := A.integral_pullbackKernel_mul_earlier_eq x r t
    (fun z => A.pullbackKernel z r y.val s * f z)
  calc
    _ = ∫ z : A.source, A.kernel (A.core x).val t (A.core z).val r *
        (A.pullbackKernel z.val r y.val s * f z.val)
        ∂riemannianVolumeMeasure I A.source ((g r).restrictOpen A.source) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        dsimp only
        rw [A.pullbackKernel_eq z y s r, mul_assoc]
    _ = _ := by simpa only [mul_assoc] using hcore.symm

/-- The error in the actual retained composition test is bounded by the common
whole-cap second-factor bound times the actual first-factor test deficit. -/
theorem ClosedKernelCore.abs_composition_test_error_le
    (A : ClosedKernelCore.{u} J g a b L C) (x y : A.source)
    {s r t : ℝ} (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    {D : ℝ}
    (hbound : ∀ z : A.N, |A.kernel z r (A.core y).val s| ≤ D)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ A.source) (hb : ∀ z, f z ∈ Icc 0 1) :
    |A.pullbackKernel x.val t y.val s -
      ∫ z, A.pullbackKernel x.val t z r * A.pullbackKernel z r y.val s * f z
        ∂riemannianVolumeMeasure I M (g r)| ≤
      D * (1 - ∫ z, A.pullbackKernel x.val t z r * f z
        ∂riemannianVolumeMeasure I M (g r)) := by
  let q := (Subtype.val : A.target → A.N).extend
    (fun z : A.target => f (A.core.symm z).val) 0
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport
    A.source A.target A.core hf hc hs
  have hqb := RicciFlow.Geometry.Metric.core_test_transport_mem_unit_interval
    A.source A.target A.core hb
  have hu : Integrable (fun z => A.kernel (A.core x).val t z r) (sliceVolume A.metric r) := by
    simpa only [mul_one] using A.isKernel.integrableEarlier r t (has.trans hsr.le) hrt htb
      (A.core x).val (fun _ => 1) continuous_const
  have hv : Integrable (fun z => A.kernel z r (A.core y).val s) (sliceVolume A.metric r) := by
    simpa only [mul_one] using A.isKernel.integrableLater s r has hsr (hrt.le.trans htb)
      (A.core y).val (fun _ => 1) continuous_const
  have he := RicciFlow.Analysis.Integration.Measure.abs_integral_product_test_deficit_le
    hu (fun z => (A.isKernel.positive r t (has.trans hsr.le) hrt htb (A.core x).val z).le)
    hv.aestronglyMeasurable hbound hq.1.continuous.aestronglyMeasurable hqb
  rw [A.isKernel.mass r t (has.trans hsr.le) hrt htb,
    ← A.isKernel.composition s r t has hsr hrt htb,
    A.integral_cap_composition_test_eq_original x y s r t hf hc hs,
    A.integral_cap_test_eq_original x r t hf hc hs] at he
  simpa only [A.pullbackKernel_eq x y s t] using he

end RicciFlow.Analysis.Heat.Evolving
