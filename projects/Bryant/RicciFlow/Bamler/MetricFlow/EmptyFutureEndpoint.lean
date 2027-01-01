/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureContinuousEndpoint
/-! # The empty-future branch of the one-endpoint construction -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- When every strictly future old slice is empty and a future time exists, one may
adjoin an empty past endpoint. It is time continuous, has full intrinsic support,
and preserves all old strictly future slices and kernels with the same H. -/
theorem exists_empty_future_endpoint
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (a : ℝ) (T : I) (haT : a < (T : ℝ))
    (hEmpty : ∀ U : {t : I // a < (t : ℝ)}, IsEmpty (F.Slice U.1)) :
    ∃ G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)), G.IsHConcentrated H ∧
      G.IsTimeContinuousAt ⟨a, Or.inl rfl⟩ ∧
      IsEmpty (G.Slice ⟨a, Or.inl rfl⟩) ∧
      G.sliceSupport ⟨a, Or.inl rfl⟩ = univ ∧
      ∃ e : ∀ U : {t : I // a < (t : ℝ)},
        F.Slice U.1 ≃ᵢ G.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩,
        ∀ S U (hSU : S.1 ≤ U.1) x,
          (F.kernel S.1 U.1 hSU x).map (e S) =
            G.kernel ⟨S.1, Or.inr ⟨S.1.property, S.property⟩⟩
              ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ hSU (e U x) := by
  have : ∀ U : {t : I // a < (t : ℝ)}, IsEmpty (F.Slice U.1) := hEmpty
  have : IsEmpty (F.Slice T) := hEmpty ⟨T, haT⟩
  let K (U : {t : I // a < (t : ℝ)}) : Kernel (F.Slice U.1) (F.Slice T) :=
    Kernel.const _ 0
  have : ∀ U, IsMarkovKernel (K U) := fun U => ⟨fun x => isEmptyElim x⟩
  have hcomp : ∀ S U (hSU : S.1 ≤ U.1), K S ∘ₖ F.kernel S.1 U.1 hSU = K U :=
    fun S U hSU => Kernel.ext (fun x => isEmptyElim x)
  have hvar : ∀ U x y, metricVariance (K U x) (K U y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((U.1 : ℝ) - a)) :=
    fun U x => isEmptyElim x
  have hgauss (U : {t : I // a < (t : ℝ)}) (τ : ℝ≥0) (_ : 0 < τ)
      (f : F.Slice T → ℝ) (_ : LipschitzWith (NNReal.sqrt τ)⁻¹ f) :
      ∃ g : F.Slice U.1 → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((U.1 : ℝ) - a) + τ))⁻¹ g ∧
        ∀ x, (∫ z, gaussianProfile (f z) ∂K U x) = gaussianProfile (g x) :=
    ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le, fun x => isEmptyElim x⟩
  obtain ⟨G, hG, e₀, e, _, he⟩ := F.exists_adjoin_past_endpoint hF a K hcomp hvar hgauss
  have hE : IsEmpty (G.Slice ⟨a, Or.inl rfl⟩) := e₀.surjective.isEmpty
  refine ⟨G, hG, ?_, hE, Set.eq_univ_of_forall (fun x => isEmptyElim x), e, he⟩
  intro J hJI haJ μ _
  obtain ⟨x⟩ := (μ.probability ⟨a, haJ⟩).nonempty
  exact isEmptyElim (show G.Slice ⟨a, Or.inl rfl⟩ from x)
end Bamler.MetricFlow
