/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelLimitMonotonicity
import RicciFlow.Bamler.MetricFlow.TwoPointApproximation
import RicciFlow.Probability.Kernel.DiracApproximation
/-! # New terminal kernels into the old past of a realized endpoint
The domain is the intrinsic support as a metric subspace, not a new flow
isometric embedding. Old times earlier than the endpoint belong to the original
flow and need not belong to the endpoint flow.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- A future-continuous endpoint with realized old point kernels has an actual
nonexpansive backward kernel from its intrinsic support to every strictly earlier
old slice. The comparison with every old future point and convergence along every
valid future-point approximation are retained. An actual future point supplies the
support approximations; no support-flow construction is assumed. -/
theorem exists_past_kernel_of_endpoint_realization
    {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)))
    {H : ℝ≥0} (hG : G.IsHConcentrated H)
    (hc : G.IsFutureContinuousAt ⟨a, Or.inl rfl⟩)
    (r : ℕ → I) (har : ∀ n, a < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (e : ∀ T : {t : I // a < (t : ℝ)},
      F.Slice T.1 ≃ᵢ G.Slice ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩)
    (i : ∀ n, F.Slice (r n) → G.Slice ⟨a, Or.inl rfl⟩)
    (hi : ∀ n, Isometry (i n))
    (hlim : ∀ T : {t : I // a < (t : ℝ)},
      ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T.1), ∀ x,
        Tendsto (fun n => wassersteinOnePrimal
          ((F.kernelProbability (r (n + N)) T.1
            (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
          (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (e T x)))
          atTop (𝓝 0))
    (T : {t : I // a < (t : ℝ)}) (w : F.Slice T.1)
    (S : I) (hSa : (S : ℝ) < a) :
    ∃ (κ : Kernel (G.sliceSupport ⟨a, Or.inl rfl⟩) (F.Slice S))
      (_ : IsMarkovKernel κ),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (κ x).toProbabilityMeasure) ∧
      (∀ (U : {t : I // a < (t : ℝ)}) (y : F.Slice U.1)
        (x : G.sliceSupport ⟨a, Or.inl rfl⟩),
        wassersteinOnePrimal (F.kernelProbability S U.1 (hSa.trans U.property).le y)
          (κ x).toProbabilityMeasure ≤
          wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U y))
            (Measure.dirac x.1).toProbabilityMeasure) ∧
      ∀ (x : G.sliceSupport ⟨a, Or.inl rfl⟩)
        (U : ℕ → {t : I // a < (t : ℝ)}) (y : ∀ n, F.Slice (U n).1),
        Tendsto (fun n => wassersteinOnePrimal
          (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨(U n).1, Or.inr ⟨(U n).1.property, (U n).property⟩⟩
            (U n).property.le (e (U n) (y n))) (Measure.dirac x.1).toProbabilityMeasure)
          atTop (𝓝 0) →
        Tendsto (fun n => wassersteinOnePrimal
          (F.kernelProbability S (U n).1 (hSa.trans (U n).property).le (y n))
          (κ x).toProbabilityMeasure) atTop (𝓝 0) := by
  let A := Σ U : {t : I // a < (t : ℝ)}, F.Slice U.1
  let μ (p : A) := G.kernelProbability ⟨a, Or.inl rfl⟩
    ⟨p.1.1, Or.inr ⟨p.1.1.property, p.1.property⟩⟩ p.1.property.le (e p.1 p.2)
  let ν (p : A) := F.kernelProbability S p.1.1 (hSa.trans p.1.property).le p.2
  have hbound (p q : A) : wassersteinOnePrimal (ν p) (ν q) ≤
      wassersteinOnePrimal (μ p) (μ q) := by
    apply F.wassersteinOnePrimal_kernel_le_of_limit_tails S p.1.1 q.1.1
      (hSa.trans p.1.property).le (hSa.trans q.1.property).le r
      (fun n => (hSa.trans (har n)).le) i hi p.2 q.2 (μ p) (μ q)
    · obtain ⟨N, hN, hh⟩ := hlim p.1
      exact ⟨N, hN, hh p.2⟩
    · obtain ⟨N, hN, hh⟩ := hlim q.1
      exact ⟨N, hN, hh q.2⟩
  have happ (x : G.sliceSupport ⟨a, Or.inl rfl⟩) : ∃ p : ℕ → A,
      Tendsto (fun n => wassersteinOnePrimal (μ (p n))
        (Measure.dirac x.1).toProbabilityMeasure) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hr).2 (T.1 : ℝ) T.property)
    let t (n : ℕ) : ({a} ∪ (I ∩ Ioi a) : Set ℝ) :=
      ⟨r (n + N), Or.inr ⟨(r (n + N)).property, har (n + N)⟩⟩
    obtain ⟨y, _, hy, _, _⟩ :=
      G.exists_two_point_approximations_of_futureContinuous_of_terminal hG
        ⟨a, Or.inl rfl⟩ ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩
        T.property hc t (fun n => (har (n + N)).le)
        (fun n => (hN (n + N) (Nat.le_add_left N n)).le)
        (hr.comp (tendsto_add_atTop_nat N)) (e T w) x.1 x.1 x.2 x.2
    let p (n : ℕ) : A :=
      ⟨⟨r (n + N), har (n + N)⟩, (e ⟨r (n + N), har (n + N)⟩).symm (y n)⟩
    refine ⟨p, ?_⟩
    simpa only [μ, p, IsometryEquiv.apply_symm_apply] using hy
  obtain ⟨κ, hκ, hLip, hcross, hseq⟩ :=
    Kernel.exists_of_dirac_approximations
      (Subtype.val : G.sliceSupport ⟨a, Or.inl rfl⟩ → G.Slice ⟨a, Or.inl rfl⟩)
      isometry_subtype_coe μ ν hbound happ
  refine ⟨κ, hκ, hLip, (fun U y x => hcross ⟨U, y⟩ x), ?_⟩
  intro x U y hh
  exact hseq x (fun n => ⟨U n, y n⟩) hh
end Bamler.MetricFlow
