/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.TwoPointApproximation
/-! # Approximating supported continuous endpoints from original slices -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Every supported continuous endpoint point is approached by actual original points. -/
theorem FlowIsometricEmbedding.exists_original_point_models
    {I J : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    {H : ℝ≥0} (hP : P.IsHConcentrated H) (hIJ : I ⊆ J)
    (f : FlowIsometricEmbedding F P hIJ) {a : ℝ} (haJ : a ∈ J)
    (hc : P.IsFutureContinuousAt ⟨a, haJ⟩)
    (T₀ : I) (haT₀ : a < (T₀ : ℝ)) (w₀ : F.Slice T₀)
    (r : ℕ → I) (hr : ∀ n, a < (r n : ℝ))
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (x : P.Slice ⟨a, haJ⟩) (hx : x ∈ P.sliceSupport ⟨a, haJ⟩) :
    ∃ (N : ℕ) (p : ∀ n, F.Slice (r (n + N))),
      Tendsto (fun n => wassersteinOnePrimal
        (P.kernelProbability ⟨a, haJ⟩ ⟨r (n + N), hIJ (r (n + N)).property⟩
          (hr (n + N)).le (f.slice (r (n + N)) (p n)))
        (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) := by
  let j (t : I) : F.Slice t ≃ᵢ P.Slice ⟨t, hIJ t.property⟩ := f.slice t
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hrlim).2 (T₀ : ℝ) haT₀)
  let t (n : ℕ) : J := ⟨r (n + N), hIJ (r (n + N)).property⟩
  obtain ⟨q, _, hq, _, _⟩ :=
    P.exists_two_point_approximations_of_futureContinuous_of_terminal hP ⟨a, haJ⟩
      ⟨T₀, hIJ T₀.property⟩ haT₀ hc t (fun n => (hr (n + N)).le)
      (fun n => (hN (n + N) (Nat.le_add_left N n)).le)
      (hrlim.comp (tendsto_add_atTop_nat N)) (j T₀ w₀) x x hx hx
  let p (n : ℕ) : F.Slice (r (n + N)) := (j (r (n + N))).symm (q n)
  refine ⟨N, p, ?_⟩
  change Tendsto (fun n => wassersteinOnePrimal
    (P.kernelProbability ⟨a, haJ⟩ (t n) (hr (n + N)).le
      (j (r (n + N)) ((j (r (n + N))).symm (q n))))
    (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0)
  simpa only [IsometryEquiv.apply_symm_apply] using hq
end Bamler.MetricFlow
