/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportedEndpointSystem
/-! # Original-time laws for a fixed supported endpoint -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow.SupportedEndpointSystem
variable {I : Set ℝ} {F : MetricFlow.{u} I} {H : ℝ≥0} {a : ℝ}
/-- Incoming kernels reproduce through an original intermediate time. -/
theorem incoming_comp (A : SupportedEndpointSystem F a H)
    (U V : {t : I // a < (t : ℝ)}) (hUV : U.1 ≤ V.1) :
    A.incoming U ∘ₖ F.kernel U.1 V.1 hUV = A.incoming V :=
  F.kernel_comp_of_endpoint_row_maps a A.ambient Subtype.val
    (MeasurableEmbedding.subtype_coe (A.ambient.isClosed_sliceSupport _).measurableSet)
    A.futureIso A.futureKernelMap A.incoming A.incoming_map U V hUV

/-- Incoming rows contract Wasserstein distance between original source points. -/
theorem incoming_contraction (A : SupportedEndpointSystem F a H)
    (U : {t : I // a < (t : ℝ)}) (x y : F.Slice U.1) :
    wassersteinOnePrimal (A.incoming U x).toProbabilityMeasure
      (A.incoming U y).toProbabilityMeasure ≤ edist x y := by
  have hm (z : F.Slice U.1) : (A.incoming U z).toProbabilityMeasure.map Subtype.val =
      A.ambient.kernelProbability ⟨a, Or.inl rfl⟩
        ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (A.futureIso U z) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact A.incoming_map U z
  have hh := A.ambient.wassersteinOnePrimal_kernel_le_edist ⟨a, Or.inl rfl⟩
    ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le
    (A.futureIso U x) (A.futureIso U y)
  rw [← hm x, ← hm y, wassersteinOnePrimal_map_eq _ _ isometry_subtype_coe,
    (A.futureIso U).isometry.edist_eq] at hh
  exact hh

/-- Incoming rows retain the original concentration constant and exact time gap. -/
theorem incoming_concentration (A : SupportedEndpointSystem F a H)
    (U : {t : I // a < (t : ℝ)}) (x y : F.Slice U.1) :
    metricVariance (A.incoming U x) (A.incoming U y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (U.1 - a)) :=
  F.endpoint_lift_concentration a A.ambient Subtype.val isometry_subtype_coe
    A.futureIso A.incoming A.incoming_map A.concentrated U x y

/-- Incoming kernels satisfy the positive-scale Gaussian regularization law. -/
theorem incoming_gaussian (A : SupportedEndpointSystem F a H)
    (U : {t : I // a < (t : ℝ)}) (τ : ℝ≥0) (hτ : 0 < τ) (φ : A.Slice → ℝ)
    (hφ : LipschitzWith (NNReal.sqrt τ)⁻¹ φ) :
    ∃ g : F.Slice U.1 → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal (U.1 - a) + τ))⁻¹ g ∧
      ∀ x, (∫ z, gaussianProfile (φ z) ∂A.incoming U x) = gaussianProfile (g x) :=
  A.ambient.restrictedGaussianLaw_of_isometric_kernel_map ⟨a, Or.inl rfl⟩
    ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property
    Subtype.val isometry_subtype_coe (A.futureIso U) (A.futureIso U).isometry.lipschitzWith
    (A.incoming U) (A.incoming_map U) τ hτ φ hφ

/-- Composition through the added endpoint recovers every original crossing kernel. -/
theorem past_comp_incoming (A : SupportedEndpointSystem F a H)
    (S : {s : I // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)}) :
    A.past.kernel S ∘ₖ A.incoming U = F.kernel S.1 U.1 (S.property.trans U.property).le :=
  F.kernel_comp_of_endpoint_lifts a A.ambient A.concentrated Subtype.val isometry_subtype_coe
    A.futureIso A.futureKernelMap A.incoming A.incoming_map A.approach A.above A.tendsTo
    S.1 S.property (A.past.kernel S) (A.past_cross S) U
end Bamler.MetricFlow.SupportedEndpointSystem
