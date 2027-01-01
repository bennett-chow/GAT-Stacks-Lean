/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalPointModels
import RicciFlow.Bamler.MetricFlow.KernelComparison
import RicciFlow.MeasureTheory.Measure.ProbabilityDiracLimits
import RicciFlow.MeasureTheory.WassersteinOne.Isometry
/-! # Uniqueness and outgoing compatibility of endpoint isometries -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Original incoming kernels determine an endpoint isometry uniquely. Only the
source endpoint needs continuity, concentration and full intrinsic support. -/
theorem FlowIsometricEmbedding.endpoint_isometry_eq
    {I J K : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (Q : MetricFlow.{u} K) {H : ℝ≥0} (hP : P.IsHConcentrated H)
    (hIJ : I ⊆ J) (hIK : I ⊆ K)
    (f : FlowIsometricEmbedding F P hIJ) (g : FlowIsometricEmbedding F Q hIK)
    {a : ℝ} (haJ : a ∈ J) (haK : a ∈ K)
    (hc : P.IsFutureContinuousAt ⟨a, haJ⟩) (hs : P.sliceSupport ⟨a, haJ⟩ = univ)
    (T₀ : I) (haT₀ : a < (T₀ : ℝ)) (w₀ : F.Slice T₀)
    (r : ℕ → I) (hr : ∀ n, a < (r n : ℝ))
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (j j' : P.Slice ⟨a, haJ⟩ ≃ᵢ Q.Slice ⟨a, haK⟩)
    (hj : ∀ (T : I) (haT : a < (T : ℝ)) (w : F.Slice T),
      (P.kernel ⟨a, haJ⟩ ⟨T, hIJ T.property⟩ haT.le (f.slice T w)).map j =
        Q.kernel ⟨a, haK⟩ ⟨T, hIK T.property⟩ haT.le (g.slice T w))
    (hj' : ∀ (T : I) (haT : a < (T : ℝ)) (w : F.Slice T),
      (P.kernel ⟨a, haJ⟩ ⟨T, hIJ T.property⟩ haT.le (f.slice T w)).map j' =
        Q.kernel ⟨a, haK⟩ ⟨T, hIK T.property⟩ haT.le (g.slice T w)) : j = j' := by
  let A := Σ T : {t : I // a < (t : ℝ)}, F.Slice T.val
  let μ (b : A) := P.kernelProbability ⟨a, haJ⟩
    ⟨b.1.val, hIJ b.1.val.property⟩ b.1.property.le (f.slice b.1.val b.2)
  have hμ : ∀ x : P.Slice ⟨a, haJ⟩, ∃ p : ℕ → A,
      Tendsto (fun n => μ (p n)) atTop (𝓝 (Measure.dirac x).toProbabilityMeasure) := by
    intro x
    obtain ⟨N, p, hp⟩ := f.exists_original_point_models F P hP hIJ haJ hc
      T₀ haT₀ w₀ r hr hrlim x (hs ▸ mem_univ x)
    exact ⟨fun n => ⟨⟨r (n + N), hr (n + N)⟩, p n⟩,
      tendsto_of_wassersteinOnePrimal_tendsto_zero hp⟩
  have he : (j : P.Slice ⟨a, haJ⟩ → Q.Slice ⟨a, haK⟩) = j' := by
    apply eq_of_map_eq_of_dirac_limits μ hμ j.continuous j'.continuous
    intro b
    apply ProbabilityMeasure.toMeasure_injective
    exact (hj b.1.val b.1.property b.2).trans (hj' b.1.val b.1.property b.2).symm
  exact IsometryEquiv.ext (congrFun he)
end Bamler.MetricFlow

namespace Bamler.MetricFlow
/-- Incoming compatibility determines every outgoing kernel at a supported
continuous endpoint, with the prescribed isometry on each earlier original slice. -/
theorem FlowIsometricEmbedding.map_outgoing_kernel_of_incoming_map
    {I J K : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (Q : MetricFlow.{u} K) {H : ℝ≥0} (hP : P.IsHConcentrated H)
    (hIJ : I ⊆ J) (hIK : I ⊆ K)
    (f : FlowIsometricEmbedding F P hIJ) (g : FlowIsometricEmbedding F Q hIK)
    {a : ℝ} (haJ : a ∈ J) (haK : a ∈ K)
    (hc : P.IsFutureContinuousAt ⟨a, haJ⟩)
    (T₀ : I) (haT₀ : a < (T₀ : ℝ)) (w₀ : F.Slice T₀)
    (r : ℕ → I) (hr : ∀ n, a < (r n : ℝ))
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (j : P.Slice ⟨a, haJ⟩ ≃ᵢ Q.Slice ⟨a, haK⟩)
    (hj : ∀ (T : I) (haT : a < (T : ℝ)) (w : F.Slice T),
      (P.kernel ⟨a, haJ⟩ ⟨T, hIJ T.property⟩ haT.le (f.slice T w)).map j =
        Q.kernel ⟨a, haK⟩ ⟨T, hIK T.property⟩ haT.le (g.slice T w))
    (S : I) (hSa : (S : ℝ) < a) (x : P.Slice ⟨a, haJ⟩)
    (hx : x ∈ P.sliceSupport ⟨a, haJ⟩) :
    (P.kernel ⟨S, hIJ S.property⟩ ⟨a, haJ⟩ hSa.le x).map
      ((f.slice S).symm.trans (g.slice S)) =
        Q.kernel ⟨S, hIK S.property⟩ ⟨a, haK⟩ hSa.le (j x) := by
  let fp (t : I) : F.Slice t ≃ᵢ P.Slice ⟨t, hIJ t.property⟩ := f.slice t
  let gq (t : I) : F.Slice t ≃ᵢ Q.Slice ⟨t, hIK t.property⟩ := g.slice t
  let k := (fp S).symm.trans (gq S)
  obtain ⟨N, p, hp⟩ := f.exists_original_point_models F P hP hIJ haJ hc
    T₀ haT₀ w₀ r hr hrlim x hx
  let U (n : ℕ) := r (n + N)
  let μP (n : ℕ) := P.kernelProbability ⟨a, haJ⟩ ⟨U n, hIJ (U n).property⟩
    (hr (n + N)).le (fp (U n) (p n))
  let μQ (n : ℕ) := Q.kernelProbability ⟨a, haK⟩ ⟨U n, hIK (U n).property⟩
    (hr (n + N)).le (gq (U n) (p n))
  let νP (n : ℕ) := P.kernelProbability ⟨S, hIJ S.property⟩
    ⟨U n, hIJ (U n).property⟩ (hSa.trans (hr (n + N))).le (fp (U n) (p n))
  let νQ (n : ℕ) := Q.kernelProbability ⟨S, hIK S.property⟩
    ⟨U n, hIK (U n).property⟩ (hSa.trans (hr (n + N))).le (gq (U n) (p n))
  let ρP := P.kernelProbability ⟨S, hIJ S.property⟩ ⟨a, haJ⟩ hSa.le x
  let ρQ := Q.kernelProbability ⟨S, hIK S.property⟩ ⟨a, haK⟩ hSa.le (j x)
  have hμ (n : ℕ) : (μP n).map j = μQ n := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hj (U n) (hr (n + N)) (p n)
  have hν (n : ℕ) : (νP n).map k = νQ n := by
    apply ProbabilityMeasure.toMeasure_injective
    change (P.kernel ⟨S, hIJ S.property⟩ ⟨U n, hIJ (U n).property⟩ _
      (fp (U n) (p n))).map k = _
    have hfrow : (F.kernel S (U n) (hSa.trans (hr (n + N))).le (p n)).map
        (fp S) = P.kernel ⟨S, hIJ S.property⟩ ⟨U n, hIJ (U n).property⟩
          (hSa.trans (hr (n + N))).le (fp (U n) (p n)) :=
      f.map_kernel S (U n) (hSa.trans (hr (n + N))).le (p n)
    rw [← hfrow]
    rw [Measure.map_map k.continuous.measurable (fp S).continuous.measurable]
    have he : k ∘ fp S = gq S := by
      funext y
      exact congrArg (gq S) ((fp S).symm_apply_apply y)
    rw [he]
    exact g.map_kernel S (U n) (hSa.trans (hr (n + N))).le (p n)
  have hdirP : P.kernelProbability ⟨a, haJ⟩ ⟨a, haJ⟩ le_rfl x =
      (Measure.dirac x).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.kernel ⟨a, haJ⟩ ⟨a, haJ⟩ le_rfl x = Measure.dirac x
    rw [P.kernel_refl, Kernel.id_apply]
  have hdirQ : Q.kernelProbability ⟨a, haK⟩ ⟨a, haK⟩ le_rfl (j x) =
      (Measure.dirac (j x)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    change Q.kernel ⟨a, haK⟩ ⟨a, haK⟩ le_rfl (j x) = Measure.dirac (j x)
    rw [Q.kernel_refl, Kernel.id_apply]
  have hdirj : (Measure.dirac x).toProbabilityMeasure.map j =
      (Measure.dirac (j x)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_dirac' j.continuous.measurable x
  have hPbound (n : ℕ) : wassersteinOnePrimal (νP n) ρP ≤
      wassersteinOnePrimal (μP n) (Measure.dirac x).toProbabilityMeasure := by
    simpa only [hdirP] using P.wassersteinOnePrimal_kernel_mono_of_terminal_times
      ⟨S, hIJ S.property⟩ ⟨a, haJ⟩ ⟨U n, hIJ (U n).property⟩ ⟨a, haJ⟩
      hSa.le (hr (n + N)).le le_rfl (fp (U n) (p n)) x
  have hQbound (n : ℕ) : wassersteinOnePrimal (νQ n) ρQ ≤
      wassersteinOnePrimal (μP n) (Measure.dirac x).toProbabilityMeasure := by
    have hb := Q.wassersteinOnePrimal_kernel_mono_of_terminal_times
      ⟨S, hIK S.property⟩ ⟨a, haK⟩ ⟨U n, hIK (U n).property⟩ ⟨a, haK⟩
      hSa.le (hr (n + N)).le le_rfl (gq (U n) (p n)) (j x)
    change wassersteinOnePrimal (νQ n) ρQ ≤
      wassersteinOnePrimal (μQ n)
        (Q.kernelProbability ⟨a, haK⟩ ⟨a, haK⟩ le_rfl (j x)) at hb
    rw [hdirQ, ← hμ n, ← hdirj, wassersteinOnePrimal_map_eq _ _ j.isometry] at hb
    exact hb
  have hPconv : Tendsto νP atTop (𝓝 ρP) := by
    apply tendsto_of_wassersteinOnePrimal_tendsto_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => bot_le) hPbound
  have hQconv : Tendsto νQ atTop (𝓝 ρQ) := by
    apply tendsto_of_wassersteinOnePrimal_tendsto_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => bot_le) hQbound
  have he : ρP.map k = ρQ := tendsto_nhds_unique
    (tendsto_map_of_tendsto_of_continuous _ _ hPconv k.continuous)
    (hQconv.congr (fun n => (hν n).symm))
  exact congrArg (fun μ : ProbabilityMeasure (Q.Slice ⟨S, hIK S.property⟩) =>
    (μ : Measure (Q.Slice ⟨S, hIK S.property⟩))) he
end Bamler.MetricFlow
