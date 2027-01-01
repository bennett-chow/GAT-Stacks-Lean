/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EmbeddingKernelComposition
import RicciFlow.Bamler.MetricFlow.NewIntermediateReproduction
/-! # Composition through a new time with an extended earlier target -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- A vanishing self-variance estimate and the cross-distance bound force
composition through a new intermediate time, even into an earlier slice of
an arbitrary extension. The approximating times and incoming reproduction
are needed only in the original flow; no concentration of the extension is assumed. -/
theorem kernel_comp_of_new_intermediate_in_extension
    {I J : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (hIJ : I ⊆ J) (f : FlowIsometricEmbedding F P hIJ) (a : ℝ)
    {X : Type v} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S : J) (hSa : (S : ℝ) < a)
    (r : ℕ → I) (har : ∀ n, a < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    [∀ U, IsMarkovKernel (β U)]
    (hβ : ∀ (U V : {t : I // a < (t : ℝ)}) (hUV : U.1 ≤ V.1),
      β U ∘ₖ F.kernel U.1 V.1 hUV = β V)
    (κ : Kernel X (P.Slice S)) [IsMarkovKernel κ]
    (hcross : ∀ (U : {t : I // a < (t : ℝ)}) (z : F.Slice U.1) (x : X),
      wassersteinOnePrimal
        (P.kernelProbability S ⟨U.1, hIJ U.1.property⟩ (hSa.trans U.property).le (f.slice U.1 z))
        (κ x).toProbabilityMeasure ≤
        wassersteinOnePrimal (β U z).toProbabilityMeasure (Measure.dirac x).toProbabilityMeasure)
    (H : ℝ≥0)
    (hv : ∀ (U : {t : I // a < (t : ℝ)}) (z : F.Slice U.1),
      metricVariance (β U z) (β U z) ≤ ENNReal.ofReal ((H : ℝ) * (U.1 - a)))
    (T : {t : I // a < (t : ℝ)}) :
    κ ∘ₖ β T = (P.kernel S ⟨T.1, hIJ T.1.property⟩ (hSa.trans T.property).le).comap
      (f.slice T.1) (f.slice T.1).continuous.measurable := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hr).2 (T.1 : ℝ) T.property)
  let R (n : ℕ) : {t : I // a < (t : ℝ)} := ⟨r (n + N), har (n + N)⟩
  have hRT (n : ℕ) : (R n).1 ≤ T.1 := (hN (n + N) (Nat.le_add_left N n)).le
  let j (t : I) : J := ⟨t, hIJ t.property⟩
  let g (t : I) : F.Slice t → P.Slice (j t) := f.slice t
  have hg (t : I) : Measurable (g t) := (f.slice t).continuous.measurable
  let η := (P.kernel S (j T.1) (hSa.trans T.property).le).comap (g T.1) (hg T.1)
  let α (n : ℕ) := (P.kernel S (j (R n).1) (hSa.trans (R n).property).le).comap
    (g (R n).1) (hg (R n).1)
  change κ ∘ₖ β T = η
  apply Kernel.comp_eq_of_intermediate_variance_limits (fun n => F.Slice (R n).1)
    η (β T) κ α
    (fun n => β (R n)) (fun n => F.kernel (R n).1 T.1 (hRT n))
    (fun n => F.kernel_comp_comap_of_flow_embedding P hIJ f S (R n).1 T.1
      (hSa.trans (R n).property).le (hRT n))
    (fun n => hβ (R n) T (hRT n))
    (fun n => hcross (R n)) (fun n => ENNReal.ofReal ((H : ℝ) * ((R n).1 - a)))
  · have hh := (tendsto_const_nhds (x := (H : ℝ))).mul
      ((hr.comp (tendsto_add_atTop_nat N)).sub_const a)
    simpa [R, Function.comp_def] using ENNReal.tendsto_ofReal hh
  · exact fun n => hv (R n)
end Bamler.MetricFlow
