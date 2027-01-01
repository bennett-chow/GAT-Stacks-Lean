/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Order.FiniteForwardSampling
import RicciFlow.Bamler.MetricFlow.PairMeanSelection
/-! # Uniform means and finite forward sampling for controlled metric flow pairs -/
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ENNReal NNReal
universe u
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- The actual original conjugate means converge uniformly on any compact continuity
set of their pointwise limit. All-time finite variance comes from the given controlled
representatives, including a retained terminal time. -/
theorem tendstoUniformlyOn_mean_of_compactnessBounds
    (hI : OrdConnected I) (hbounded : BddAbove I)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
    {K : Set I} (hK : IsCompact K) (D : I → ℝ) (hD : ContinuousOn D K)
    (hlim : ∀ t ∈ K, Tendsto (fun n => (P n).conjugate.meanDistance
      ⟨t, (hP n).fully t.2⟩) atTop (𝓝 (D t))) :
    TendstoUniformlyOn (fun n (t : I) => (P n).conjugate.meanDistance ⟨t, (hP n).fully t.2⟩)
      D atTop K := by
  apply Filter.tendstoUniformlyOn_of_pointwise_of_order_modulus hK _ D hD
    (fun x => Real.sqrt ((H : ℝ) * x)) (by fun_prop) (by simp) _ hlim
  intro n s _ t _ hst
  exact (P n).conjugate.meanDistance_le_add (hP n).concentrated _ _ hst
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hP n).variance_le hI hbounded _))

/-- Choose one finite set of actual compact-set times and the monotone least future
selector before the sequence index, with prescribed time error and uniformly small
original mean increments on one common tail. Disconnected compact sets are allowed. -/
theorem exists_eventual_finite_mean_sampling
    (hI : OrdConnected I) (hbounded : BddAbove I)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
    {K : Set I} (hK : IsCompact K) (D : I → ℝ) (hD : ContinuousOn D K)
    (hlim : ∀ t ∈ K, Tendsto (fun n => (P n).conjugate.meanDistance
      ⟨t, (hP n).fully t.2⟩) atTop (𝓝 (D t)))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ S : Finset I, (∀ t ∈ S, t ∈ K) ∧
      ∃ τ : K → (S : Set I), Monotone τ ∧
        (∀ t : K, (t : I) ≤ (τ t : I)) ∧
        (∀ (t : K) (s : (S : Set I)), (t : I) ≤ (s : I) → (τ t : I) ≤ s) ∧
        (∀ t : K, (t : I) ∈ S → (τ t : I) = t) ∧
        (∀ t : K, ((τ t : I) : ℝ) - (t : I) < δ) ∧
        ∀ᶠ n in atTop, ∀ t : K,
          (P n).conjugate.meanDistance ⟨(τ t : I),(hP n).fully (τ t : I).2⟩ -
            (P n).conjugate.meanDistance ⟨(t : I),(hP n).fully (t : I).2⟩ < η := by
  apply hK.exists_eventual_finite_forward_sampling
    (fun n t => (P n).conjugate.meanDistance ⟨t, (hP n).fully t.2⟩) D hD
    (fun x => Real.sqrt ((H : ℝ) * x)) (by fun_prop) (by simp) _ hlim hδ hη
  intro n s _ t _ hst
  exact (P n).conjugate.meanDistance_le_add (hP n).concentrated _ _ hst
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hP n).variance_le hI hbounded _))
end Bamler.MetricFlowPair
