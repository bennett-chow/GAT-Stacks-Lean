/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Basic
import RicciFlow.Probability.Kernel.IntermediateVariance
/-! # Reproduction through one new intermediate time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
/-- Old reproduction, a Dirac comparison and the sharp temporal self-variance bound
 imply reproduction through a new intermediate time. Incoming kernels are explicit
 data; no completion or support-restriction construction is assumed in this theorem. -/
theorem kernel_comp_of_new_intermediate
    {I : Set ℝ} (F : MetricFlow I) (a : ℝ)
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S : I) (hSa : (S : ℝ) < a)
    (r : ℕ → I) (har : ∀ n, a < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    [∀ U, IsMarkovKernel (β U)]
    (hβ : ∀ (U V : {t : I // a < (t : ℝ)}) (hUV : U.1 ≤ V.1),
      β U ∘ₖ F.kernel U.1 V.1 hUV = β V)
    (κ : Kernel X (F.Slice S)) [IsMarkovKernel κ]
    (hcross : ∀ (U : {t : I // a < (t : ℝ)}) (z : F.Slice U.1) (x : X),
      wassersteinOnePrimal (F.kernelProbability S U.1 (hSa.trans U.property).le z)
        (κ x).toProbabilityMeasure ≤
        wassersteinOnePrimal (β U z).toProbabilityMeasure (Measure.dirac x).toProbabilityMeasure)
    (H : ℝ≥0)
    (hv : ∀ (U : {t : I // a < (t : ℝ)}) (z : F.Slice U.1),
      metricVariance (β U z) (β U z) ≤ ENNReal.ofReal ((H : ℝ) * (U.1 - a)))
    (T : {t : I // a < (t : ℝ)}) :
    κ ∘ₖ β T = F.kernel S T.1 (hSa.trans T.property).le := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hr).2 (T.1 : ℝ) T.property)
  let R (n : ℕ) : {t : I // a < (t : ℝ)} := ⟨r (n + N), har (n + N)⟩
  have hRT (n : ℕ) : (R n).1 ≤ T.1 := (hN (n + N) (Nat.le_add_left N n)).le
  apply Kernel.comp_eq_of_intermediate_variance_limits (fun n => F.Slice (R n).1)
    (F.kernel S T.1 (hSa.trans T.property).le) (β T) κ
    (fun n => F.kernel S (R n).1 (hSa.trans (R n).property).le)
    (fun n => β (R n)) (fun n => F.kernel (R n).1 T.1 (hRT n))
    (fun n => F.kernel_comp _ _ _ _ _) (fun n => hβ (R n) T (hRT n))
    (fun n => hcross (R n)) (fun n => ENNReal.ofReal ((H : ℝ) * ((R n).1 - a)))
  · have hh := (tendsto_const_nhds (x := (H : ℝ))).mul
      ((hr.comp (tendsto_add_atTop_nat N)).sub_const a)
    simpa [R, Function.comp_def] using ENNReal.tendsto_ofReal hh
  · exact fun n => hv (R n)
end Bamler.MetricFlow
