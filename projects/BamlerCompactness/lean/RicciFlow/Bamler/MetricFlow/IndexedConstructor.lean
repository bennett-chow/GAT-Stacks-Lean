/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.Isometry
/-! # Metric flows from injectively indexed slices and kernels -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
private noncomputable def ofIndexedRestrictedGaussianLaw
    {J : Type v} (time : J → ℝ) (htime : Function.Injective time)
    (X : J → Type u) [∀ t, MetricSpace (X t)] [∀ t, CompleteSpace (X t)]
    [∀ t, SeparableSpace (X t)] [∀ t, MeasurableSpace (X t)] [∀ t, BorelSpace (X t)]
    (kernel : ∀ s t : J, time s ≤ time t → Kernel (X t) (X s))
    [∀ s t hst, IsMarkovKernel (kernel s t hst)]
    (hrefl : ∀ t, kernel t t le_rfl = Kernel.id)
    (hcomp : ∀ r s t (hrs : time r ≤ time s) (hst : time s ≤ time t),
      kernel r s hrs ∘ₖ kernel s t hst = kernel r t (hrs.trans hst))
    (hgauss : ∀ s t (hst : time s < time t), ∀ τ : ℝ≥0, 0 < τ →
      ∀ f : X s → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
        ∃ g : X t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (time t - time s) + τ))⁻¹ g ∧
          ∀ x, (∫ y, gaussianProfile (f y) ∂kernel s t hst.le x) =
            gaussianProfile (g x)) :
    MetricFlow (Set.range time) := by
  let e := Equiv.ofInjective time htime
  have he (t : Set.range time) : time (e.symm t) = (t : ℝ) :=
    congrArg Subtype.val (e.apply_symm_apply t)
  let k (s t : Set.range time) (hst : s ≤ t) :
      Kernel (X (e.symm t)) (X (e.symm s)) :=
    kernel (e.symm s) (e.symm t) (by rw [he, he]; exact hst)
  have : ∀ s t hst, IsMarkovKernel (k s t hst) := fun s t hst => inferInstance
  refine ofRestrictedGaussianLaw (fun t => X (e.symm t)) k
    (fun t => hrefl _) (fun r s t hrs hst => hcomp _ _ _ _ _) ?_
  intro s t hst τ hτ f hf
  have hh := hgauss (e.symm s) (e.symm t) (by rw [he, he]; exact hst) τ hτ f hf
  simpa only [he] using hh
end Bamler.MetricFlow
namespace Bamler.MetricFlow
private noncomputable def familySliceCongr {J : Type v} (X : J → Type u)
    [∀ t, MetricSpace (X t)] {s t : J} (h : s = t) : X s ≃ᵢ X t := by
  subst t
  exact IsometryEquiv.refl _
private theorem familySliceCongr_map_kernel {J : Type v} (time : J → ℝ) (X : J → Type u)
    [∀ t, MetricSpace (X t)] [∀ t, MeasurableSpace (X t)]
    (kernel : ∀ s t : J, time s ≤ time t → Kernel (X t) (X s))
    {s t s' t' : J} (hs : s = s') (ht : t = t')
    (hst : time s ≤ time t) (hst' : time s' ≤ time t') (x : X t) :
    (kernel s t hst x).map (familySliceCongr X hs) =
      kernel s' t' hst' (familySliceCongr X ht x) := by
  subst s'
  subst t'
  change (kernel s t hst x).map id = kernel s t hst x
  exact Measure.map_id
/-- Injectively time-indexed complete separable Borel slices with reproducing Markov kernels
and restricted Gaussian regularization form an actual metric flow. The slice isometries
transport exactly the supplied kernels; H-concentration is equivalent to the indexed bounds. -/
theorem exists_of_indexed_restrictedGaussianLaw
    {J : Type v} (time : J → ℝ) (htime : Function.Injective time)
    (X : J → Type u) [∀ t, MetricSpace (X t)] [∀ t, CompleteSpace (X t)]
    [∀ t, SeparableSpace (X t)] [∀ t, MeasurableSpace (X t)] [∀ t, BorelSpace (X t)]
    (kernel : ∀ s t : J, time s ≤ time t → Kernel (X t) (X s))
    [∀ s t hst, IsMarkovKernel (kernel s t hst)]
    (hrefl : ∀ t, kernel t t le_rfl = Kernel.id)
    (hcomp : ∀ r s t (hrs : time r ≤ time s) (hst : time s ≤ time t),
      kernel r s hrs ∘ₖ kernel s t hst = kernel r t (hrs.trans hst))
    (hgauss : ∀ s t (hst : time s < time t), ∀ τ : ℝ≥0, 0 < τ →
      ∀ f : X s → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
        ∃ g : X t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (time t - time s) + τ))⁻¹ g ∧
          ∀ x, (∫ y, gaussianProfile (f y) ∂kernel s t hst.le x) =
            gaussianProfile (g x)) :
    ∃ G : MetricFlow.{u} (Set.range time),
      ∃ i : ∀ t, X t ≃ᵢ G.Slice ⟨time t, ⟨t, rfl⟩⟩,
        (∀ s t (hst : time s ≤ time t) (x : X t),
          (kernel s t hst x).map (i s) =
            G.kernel ⟨time s, ⟨s, rfl⟩⟩ ⟨time t, ⟨t, rfl⟩⟩ hst (i t x)) ∧
        ∀ H : ℝ≥0, G.IsHConcentrated H ↔
          ∀ s t (hst : time s ≤ time t) (x y : X t),
            metricVariance (kernel s t hst x) (kernel s t hst y) ≤
              edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (time t - time s)) := by
  let G := ofIndexedRestrictedGaussianLaw time htime X kernel hrefl hcomp hgauss
  let e := Equiv.ofInjective time htime
  let i (t : J) : X t ≃ᵢ G.Slice ⟨time t, ⟨t, rfl⟩⟩ :=
    familySliceCongr X (e.symm_apply_apply t).symm
  have hi s t (hst : time s ≤ time t) (x : X t) :
      (kernel s t hst x).map (i s) =
        G.kernel ⟨time s, ⟨s, rfl⟩⟩ ⟨time t, ⟨t, rfl⟩⟩ hst (i t x) :=
    familySliceCongr_map_kernel time X kernel _ _ _ _ x
  refine ⟨G, i, hi, ?_⟩
  intro H
  constructor
  · intro h s t hst x y
    have hh := h ⟨time s, ⟨s, rfl⟩⟩ ⟨time t, ⟨t, rfl⟩⟩ hst (i t x) (i t y)
    rw [← hi, ← hi, metricVariance_map_isometry _ _ (i s).isometry,
      (i t).isometry.edist_eq] at hh
    exact hh
  · rintro h ⟨s, ⟨j, rfl⟩⟩ ⟨t, ⟨k, rfl⟩⟩ hst x y
    obtain ⟨x, rfl⟩ := (i k).surjective x
    obtain ⟨y, rfl⟩ := (i k).surjective y
    rw [← hi, ← hi, metricVariance_map_isometry _ _ (i j).isometry,
      (i k).isometry.edist_eq]
    exact h j k hst x y
end Bamler.MetricFlow
