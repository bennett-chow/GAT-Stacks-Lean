/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PastKernelRealization
import RicciFlow.Probability.Kernel.TransportContraction
/-! # Composition from original-point models of one supported endpoint -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v w
namespace Bamler.MetricFlow
/-- Original incoming composition and two cross bounds against one actual
continuous endpoint imply composition of the limiting kernels. A single actual
original-point sequence approximates both rows. No old-row map equations for
the endpoint isometries or whole-slice transport realization are needed here. -/
theorem kernel_comp_of_common_endpoint_bounds
    {I : Set ℝ} (F : MetricFlow.{u} I) (c : ℝ)
    (G : MetricFlow.{u} ({c} ∪ (I ∩ Ioi c)))
    {H : ℝ≥0} (hG : G.IsHConcentrated H)
    (hc : G.IsFutureContinuousAt ⟨c, Or.inl rfl⟩)
    (r : ℕ → I) (hcr : ∀ n, c < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 c))
    (e : ∀ U : {t : I // c < (t : ℝ)},
      F.Slice U.1 ≃ᵢ G.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩)
    (T : {t : I // c < (t : ℝ)}) (w : F.Slice T.1)
    {X : Type v} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {Y : Type w} [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (hk : ∀ x y, wassersteinOnePrimal (κ x).toProbabilityMeasure
      (κ y).toProbabilityMeasure ≤ edist x y)
    (β : ∀ U : {t : I // c < (t : ℝ)}, Kernel (F.Slice U.1) Y)
    (η : ∀ U : {t : I // c < (t : ℝ)}, Kernel (F.Slice U.1) X)
    [∀ U, IsMarkovKernel (β U)] [∀ U, IsMarkovKernel (η U)]
    (hcomp : ∀ U, κ ∘ₖ β U = η U)
    (ρ : Kernel (G.sliceSupport ⟨c, Or.inl rfl⟩) Y)
    (σ : Kernel (G.sliceSupport ⟨c, Or.inl rfl⟩) X)
    [IsMarkovKernel ρ] [IsMarkovKernel σ]
    (hβ : ∀ U (z : F.Slice U.1) x,
      wassersteinOnePrimal (β U z).toProbabilityMeasure (ρ x).toProbabilityMeasure ≤
        wassersteinOnePrimal (G.kernelProbability ⟨c, Or.inl rfl⟩
          ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
          (Measure.dirac x.1).toProbabilityMeasure)
    (hη : ∀ U (z : F.Slice U.1) x,
      wassersteinOnePrimal (η U z).toProbabilityMeasure (σ x).toProbabilityMeasure ≤
        wassersteinOnePrimal (G.kernelProbability ⟨c, Or.inl rfl⟩
          ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
          (Measure.dirac x.1).toProbabilityMeasure) :
    κ ∘ₖ ρ = σ := by
  let A := Σ U : {t : I // c < (t : ℝ)}, F.Slice U.1
  apply Kernel.comp_eq_of_common_probability_limits κ ρ σ hk
    (fun p : A => (β p.1 p.2).toProbabilityMeasure)
    (fun p : A => (η p.1 p.2).toProbabilityMeasure)
  · intro p
    exact congrArg (fun k : Kernel (F.Slice p.1.1) X => k p.2) (hcomp p.1)
  · intro x
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hr).2 (T.1 : ℝ) T.property)
    let t (n : ℕ) : ({c} ∪ (I ∩ Ioi c) : Set ℝ) :=
      ⟨r (n + N), Or.inr ⟨(r (n + N)).property, hcr (n + N)⟩⟩
    obtain ⟨p, _, hp, _, _⟩ :=
      G.exists_two_point_approximations_of_futureContinuous_of_terminal hG
        ⟨c, Or.inl rfl⟩ ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩
        T.property hc t (fun n => (hcr (n + N)).le)
        (fun n => (hN (n + N) (Nat.le_add_left N n)).le)
        (hr.comp (tendsto_add_atTop_nat N)) (e T w) x.1 x.1 x.2 x.2
    let U (n : ℕ) : {t : I // c < (t : ℝ)} := ⟨r (n + N), hcr (n + N)⟩
    let q (n : ℕ) : F.Slice (U n).1 := (e (U n)).symm (p n)
    have hq : Tendsto (fun n => wassersteinOnePrimal
        (G.kernelProbability ⟨c, Or.inl rfl⟩
          ⟨(U n).1, Or.inr ⟨(U n).1.property, (U n).property⟩⟩
          (U n).property.le (e (U n) (q n)))
        (Measure.dirac x.1).toProbabilityMeasure) atTop (𝓝 0) := by
      simpa only [q, IsometryEquiv.apply_symm_apply] using hp
    refine ⟨fun n => ⟨U n, q n⟩, ?_, ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
        (fun _ => bot_le) (fun n => hβ (U n) (q n) x)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
        (fun _ => bot_le) (fun n => hη (U n) (q n) x)
end Bamler.MetricFlow
