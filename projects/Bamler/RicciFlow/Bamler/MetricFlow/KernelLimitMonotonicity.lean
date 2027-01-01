/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelComparison
import RicciFlow.MeasureTheory.WassersteinOne.Isometry
/-! # Backward transport monotonicity across a common limiting target
The old lower target need not belong to the endpoint flow. No concentration,
time convergence, moment assumption or completeness of the ambient is used.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- Old backward transport is bounded by the distance of simultaneous limiting
rows in a common ambient, including different original terminal times. -/
theorem wassersteinOnePrimal_kernel_le_of_limits
    {I : Set ℝ} (F : MetricFlow.{u} I) (S T U : I)
    (r : ℕ → I) (hSr : ∀ n, S ≤ r n) (hrT : ∀ n, r n ≤ T)
    (hrU : ∀ n, r n ≤ U)
    {Z : Type v} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [StandardBorelSpace Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Isometry (i n))
    (x : F.Slice T) (y : F.Slice U) (μ ν : ProbabilityMeasure Z)
    (hμ : Tendsto (fun n => wassersteinOnePrimal
      ((F.kernelProbability (r n) T (hrT n) x).map (i n)) μ) atTop (𝓝 0))
    (hν : Tendsto (fun n => wassersteinOnePrimal
      ((F.kernelProbability (r n) U (hrU n) y).map (i n)) ν) atTop (𝓝 0)) :
    wassersteinOnePrimal (F.kernelProbability S T ((hSr 0).trans (hrT 0)) x)
      (F.kernelProbability S U ((hSr 0).trans (hrU 0)) y) ≤
      wassersteinOnePrimal μ ν := by
  have hlim := (hμ.add (tendsto_const_nhds (x := wassersteinOnePrimal μ ν))).add hν
  simp only [zero_add, add_zero] at hlim
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  exact Eventually.of_forall (fun n => calc
    _ ≤ wassersteinOnePrimal (F.kernelProbability (r n) T (hrT n) x)
        (F.kernelProbability (r n) U (hrU n) y) :=
      F.wassersteinOnePrimal_kernel_mono_of_terminal_times S (r n) T U
        (hSr n) (hrT n) (hrU n) x y
    _ = wassersteinOnePrimal ((F.kernelProbability (r n) T (hrT n) x).map (i n))
        ((F.kernelProbability (r n) U (hrU n) y).map (i n)) :=
      (wassersteinOnePrimal_map_eq _ _ (hi n)).symm
    _ ≤ _ := by
      calc
        _ ≤ wassersteinOnePrimal
            ((F.kernelProbability (r n) T (hrT n) x).map (i n)) μ +
            wassersteinOnePrimal μ ((F.kernelProbability (r n) U (hrU n) y).map (i n)) :=
          wassersteinOnePrimal_triangle _ _ _
        _ ≤ _ := by
          dsimp only
          rw [wassersteinOnePrimal_comm ((F.kernelProbability (r n) U (hrU n) y).map (i n)) ν]
          exact (add_le_add le_rfl (wassersteinOnePrimal_triangle μ ν _)).trans_eq
            (add_assoc _ _ _).symm)
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- The two terminal rows may converge on different admissible tails of the
same ambient realization. Synchronizing the tails preserves the backward bound. -/
theorem wassersteinOnePrimal_kernel_le_of_limit_tails
    {I : Set ℝ} (F : MetricFlow.{u} I) (S T U : I) (hST : S ≤ T) (hSU : S ≤ U)
    (r : ℕ → I) (hSr : ∀ n, S ≤ r n)
    {Z : Type v} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [StandardBorelSpace Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Isometry (i n))
    (x : F.Slice T) (y : F.Slice U) (μ ν : ProbabilityMeasure Z)
    (hμ : ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T),
      Tendsto (fun n => wassersteinOnePrimal
        ((F.kernelProbability (r (n + N)) T (hN (n + N) (Nat.le_add_left N n)) x).map
          (i (n + N))) μ) atTop (𝓝 0))
    (hν : ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ U),
      Tendsto (fun n => wassersteinOnePrimal
        ((F.kernelProbability (r (n + N)) U (hN (n + N) (Nat.le_add_left N n)) y).map
          (i (n + N))) ν) atTop (𝓝 0)) :
    wassersteinOnePrimal (F.kernelProbability S T hST x)
      (F.kernelProbability S U hSU y) ≤ wassersteinOnePrimal μ ν := by
  obtain ⟨N, hN, hm⟩ := hμ
  obtain ⟨M, hM, hn⟩ := hν
  apply F.wassersteinOnePrimal_kernel_le_of_limits S T U (fun n => r (n + (N + M)))
    (fun n => hSr _) (fun n => hN _ (by omega)) (fun n => hM _ (by omega))
    (fun n => i (n + (N + M))) (fun n => hi _) x y μ ν
  · have he (k l : ℕ) (hk : r k ≤ T) (hl : r l ≤ T) (hkl : k = l) :
        (F.kernelProbability (r k) T hk x).map (i k) =
          (F.kernelProbability (r l) T hl x).map (i l) := by subst l; rfl
    refine (hm.comp (tendsto_add_atTop_nat M)).congr (fun n => ?_)
    exact congrArg (fun p : ProbabilityMeasure Z => wassersteinOnePrimal p μ)
      (he ((n + M) + N) (n + (N + M)) _ _ (by omega))
  · have he (k l : ℕ) (hk : r k ≤ U) (hl : r l ≤ U) (hkl : k = l) :
        (F.kernelProbability (r k) U hk y).map (i k) =
          (F.kernelProbability (r l) U hl y).map (i l) := by subst l; rfl
    refine (hn.comp (tendsto_add_atTop_nat N)).congr (fun n => ?_)
    exact congrArg (fun p : ProbabilityMeasure Z => wassersteinOnePrimal p ν)
      (he ((n + N) + M) (n + (N + M)) _ _ (by omega))
end Bamler.MetricFlow
