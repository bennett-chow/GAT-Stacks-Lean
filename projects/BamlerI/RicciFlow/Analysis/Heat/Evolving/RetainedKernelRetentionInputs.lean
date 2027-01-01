/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelTestIntegrals
import RicciFlow.Geometry.Metric.CoreTestInputs
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelIntegrable

/-! # Actual test deficits and whole-cap tails -/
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

/-- The actual original-volume earlier integral of each retained approximant
is at most one, including poles outside its core. -/
theorem ClosedKernelCore.integral_pullbackKernel_earlier_le_one
    (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    (∫ y, A.pullbackKernel x t y s ∂riemannianVolumeMeasure I M (g s)) ≤ 1 := by
  have hb := A.lintegral_pullbackKernel_earlier_le_one has hst htb x
  rw [← ofReal_integral_eq_lintegral_ofReal
    (A.integrable_pullbackKernel_earlier has hst htb x)
    (Filter.Eventually.of_forall fun y => A.pullbackKernel_nonneg has hst htb x y)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using hb)

/-- Actual compact unit-test pairings of every retained approximant lie between
zero and one. This is a subprobability estimate, not mass conservation on the core. -/
theorem ClosedKernelCore.integral_pullbackKernel_unit_test_mem_Icc
    (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hb : ∀ y, f y ∈ Icc 0 1) :
    (∫ y, A.pullbackKernel x t y s * f y ∂riemannianVolumeMeasure I M (g s)) ∈ Icc 0 1 := by
  have hi := A.integrable_pullbackKernel_earlier has hst htb x
  have hif := hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hc
  constructor
  · exact integral_nonneg fun y => mul_nonneg (A.pullbackKernel_nonneg has hst htb x y) (hb y).1
  · apply (integral_mono hif hi (fun y =>
      mul_le_of_le_one_right (A.pullbackKernel_nonneg has hst htb x y) (hb y).2)).trans
    exact A.integral_pullbackKernel_earlier_le_one has hst htb x

/-- Once the original test support lies in the retained core, the whole closed-cap
tail, including the added region, is exactly one minus the actual original test
pairing. Both sides use the same core identification and canonical slice volumes. -/
theorem ClosedKernelCore.whole_cap_tail_eq_test_deficit
    (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : A.source)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ A.source) (hb : ∀ y, f y ∈ Icc 0 1) :
    let q := (Subtype.val : A.target → A.N).extend
      (fun y : A.target => f (A.core.symm y).val) 0
    0 ≤ (∫ y, A.kernel (A.core x).val t y s * (1 - q y) ∂sliceVolume A.metric s) ∧
      (∫ y, A.kernel (A.core x).val t y s * (1 - q y) ∂sliceVolume A.metric s) =
        1 - ∫ y, A.pullbackKernel x.val t y s * f y
          ∂riemannianVolumeMeasure I M (g s) := by
  classical
  let : SigmaCompactSpace A.source := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I A.source.isOpen)
  let q := (Subtype.val : A.target → A.N).extend
    (fun y : A.target => f (A.core.symm y).val) 0
  change 0 ≤ (∫ y, A.kernel (A.core x).val t y s * (1 - q y) ∂sliceVolume A.metric s) ∧ _
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport
    A.source A.target A.core hf hc hs
  have hqb := RicciFlow.Geometry.Metric.core_test_transport_mem_unit_interval
    A.source A.target A.core hb
  have hi : Integrable (fun y => A.kernel (A.core x).val t y s) (sliceVolume A.metric s) := by
    simpa only [mul_one] using A.isKernel.integrableEarlier s t has hst htb
      (A.core x).val (fun _ => 1) continuous_const
  have hiq := A.isKernel.integrableEarlier s t has hst htb (A.core x).val q hq.1.continuous
  constructor
  · exact integral_nonneg fun y => mul_nonneg
      (A.isKernel.positive s t has hst htb (A.core x).val y).le (sub_nonneg.mpr (hqb y).2)
  · have heq := RicciFlow.Geometry.Metric.integral_core_test_transport (g s) (A.metric s)
      A.source A.target A.core (A.pullback s) hf hc hs
      (fun y => A.kernel (A.core x).val t y s)
    change (∫ y, A.kernel (A.core x).val t y s * q y ∂sliceVolume A.metric s) = _ at heq
    rw [← A.integral_pullbackKernel_mul_earlier_eq x s t f] at heq
    calc
      _ = (∫ y, A.kernel (A.core x).val t y s ∂sliceVolume A.metric s) -
          ∫ y, A.kernel (A.core x).val t y s * q y ∂sliceVolume A.metric s := by
        rw [← integral_sub hi hiq]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by ring
      _ = _ := by rw [A.isKernel.mass s t has hst htb, heq]

end RicciFlow.Analysis.Heat.Evolving
