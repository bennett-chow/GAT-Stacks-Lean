/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PastKernelLimit
import RicciFlow.Probability.Kernel.DiracApproximation
/-! # Simultaneous past kernels from an indexed family of Dirac models -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v w
namespace Bamler.MetricFlow
/-- Construct all old-past kernels simultaneously from transport-dominated
Dirac models and actual paired old-point approximations. The indexed terminal
family may be only a subfamily of future times. No target endpoint flow,
concentration, completeness of the new source or nonempty point is assumed. -/
theorem exists_pastKernelLimit_of_dirac_models
    {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
    {X : Type v} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [StandardBorelSpace Z]
    (i : X → Z) (hi : Isometry i)
    {ι : Type*} (T : ι → I) (haT : ∀ j, a < (T j : ℝ))
    (μ : ∀ j, F.Slice (T j) → ProbabilityMeasure Z)
    (hbound : ∀ (S : {s : I // (s : ℝ) < a})
      (U V : ι) (p : F.Slice (T U)) (q : F.Slice (T V)),
      wassersteinOnePrimal (F.kernelProbability S.1 (T U) (S.property.trans (haT U)).le p)
        (F.kernelProbability S.1 (T V) (S.property.trans (haT V)).le q) ≤
          wassersteinOnePrimal (μ U p) (μ V q))
    (happrox : ∀ x y : X, ∃ (U : ℕ → ι)
      (p q : ∀ n, F.Slice (T (U n))),
      Tendsto (fun n => (T (U n) : ℝ)) atTop (𝓝 a) ∧
      Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 (dist x y)) ∧
      Tendsto (fun n => wassersteinOnePrimal (μ (U n) (p n))
        (Measure.dirac (i x)).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => wassersteinOnePrimal (μ (U n) (q n))
        (Measure.dirac (i y)).toProbabilityMeasure) atTop (𝓝 0)) :
    ∃ K : PastKernelLimit F a X,
      ∀ (S : {s : I // (s : ℝ) < a}) (U : ι)
        (p : F.Slice (T U)) (x : X),
        wassersteinOnePrimal (F.kernelProbability S.1 (T U) (S.property.trans (haT U)).le p)
          (K.kernel S x).toProbabilityMeasure ≤
          wassersteinOnePrimal (μ U p) (Measure.dirac (i x)).toProbabilityMeasure := by
  let A := Σ U : ι, F.Slice (T U)
  let m (p : A) := μ p.1 p.2
  have happ (x : X) : ∃ p : ℕ → A,
      Tendsto (fun n => wassersteinOnePrimal (m (p n))
        (Measure.dirac (i x)).toProbabilityMeasure) atTop (𝓝 0) := by
    obtain ⟨U, p, _, _, _, hp, _⟩ := happrox x x
    exact ⟨fun n => ⟨U n, p n⟩, hp⟩
  have hex (S : {s : I // (s : ℝ) < a}) :=
    Kernel.exists_of_dirac_approximations i hi m
      (fun p : A => F.kernelProbability S.1 (T p.1) (S.property.trans (haT p.1)).le p.2)
      (fun p q => hbound S p.1 q.1 p.2 q.2) happ
  choose κ hκ hLip hcross hseq using hex
  have : ∀ S, IsMarkovKernel (κ S) := hκ
  refine ⟨⟨κ, hκ, ?_⟩, fun S U p x => hcross S ⟨U, p⟩ x⟩
  intro x y
  obtain ⟨U, p, q, ht, hd, hp, hq⟩ := happrox x y
  exact ⟨fun n => T (U n), fun n => haT (U n), p, q, ht, hd,
    fun S => ⟨hseq S x (fun n => ⟨U n, p n⟩) hp,
      hseq S y (fun n => ⟨U n, q n⟩) hq⟩⟩
end Bamler.MetricFlow
