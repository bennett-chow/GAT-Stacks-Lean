/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportedEndpointSystem
import RicciFlow.Bamler.MetricFlow.IsometricExtendedKernel
import RicciFlow.Bamler.MetricFlow.PastKernelExtensionCompatibility
/-! # Transitions between previously fixed supported endpoints -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow.SupportedEndpointSystem
variable {I : Set ℝ} {F : MetricFlow.{u} I} {H : ℝ≥0} {a b : ℝ}
/-- An actual transition between two already fixed endpoint systems. The cross
bound and original incoming law are retained; three-time composition is derived. -/
structure Transition (A : SupportedEndpointSystem F a H) (B : SupportedEndpointSystem F b H)
    (hab : a < b) where
  /-- The actual backward kernel between the two fixed intrinsic supports. -/
  kernel : Kernel B.Slice A.Slice
  markov : IsMarkovKernel kernel
  contraction : ∀ x y, wassersteinOnePrimal (kernel x).toProbabilityMeasure
    (kernel y).toProbabilityMeasure ≤ edist x y
  concentration : ∀ x y, metricVariance (kernel x) (kernel y) ≤
    edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (b - a))
  gaussian : ∀ τ : ℝ≥0, 0 < τ → ∀ φ : A.Slice → ℝ,
    LipschitzWith (NNReal.sqrt τ)⁻¹ φ →
    ∃ g : B.Slice → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal (b - a) + τ))⁻¹ g ∧
      ∀ x, (∫ z, gaussianProfile (φ z) ∂kernel x) = gaussianProfile (g x)
  incoming : ∀ U : {t : I // b < (t : ℝ)},
    kernel ∘ₖ B.incoming U = A.incoming ⟨U.1, hab.trans U.property⟩
  cross : ∀ (U : {t : I // b < (t : ℝ)}) (z : F.Slice U.1) (x : B.Slice),
    wassersteinOnePrimal (A.incoming ⟨U.1, hab.trans U.property⟩ z).toProbabilityMeasure
      (kernel x).toProbabilityMeasure ≤
      wassersteinOnePrimal (B.ambient.kernelProbability ⟨b, Or.inl rfl⟩
        ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (B.futureIso U z))
        (Measure.dirac x.1).toProbabilityMeasure
attribute [instance] Transition.markov

/-- Construct a transition between two previously fixed systems. Its incoming laws
and cross bounds hold for every original terminal time; no three-time law is assumed. -/
theorem exists_transition (A : SupportedEndpointSystem F a H)
    (B : SupportedEndpointSystem F b H) (hab : a < b) :
    Nonempty (Transition A B hab) := by
  let hIJ : I ⊆ ({a} ∪ I : Set ℝ) := fun _ ht => Or.inr ht
  obtain ⟨L, hL, _⟩ := F.exists_compatible_pastKernelLimit_in_extension A.extension hIJ A.embedding
    b B.ambient B.concentrated B.futureContinuous B.approach B.above B.tendsTo B.futureIso
    B.realization B.realization_isometry B.realizes B.futureTime B.futurePoint B.past B.past_cross
  let S : {s : ({a} ∪ I : Set ℝ) // (s : ℝ) < b} := ⟨⟨a, Or.inl rfl⟩, hab⟩
  let η (U : {t : I // b < (t : ℝ)}) := A.incoming ⟨U.1, hab.trans U.property⟩
  have hη (U : {t : I // b < (t : ℝ)}) (z : F.Slice U.1) :
      (η U z).map A.newIso = A.extension.kernel S.1 ⟨U.1, hIJ U.1.property⟩
        (S.property.trans U.property).le (A.embedding.slice U.1 z) :=
    A.incoming_extension ⟨U.1, hab.trans U.property⟩ z
  obtain ⟨κ, hκ, _, hk, hv, hg, hin, hcross⟩ :=
    F.exists_kernel_to_isometric_extended_slice A.extension hIJ A.embedding b B.ambient
      B.concentrated B.futureIso B.futureKernelMap B.incoming B.incoming_map
      B.approach B.above B.tendsTo L S (hL S) A.newIso η hη
  exact ⟨{ kernel := κ
           markov := hκ
           contraction := hk
           concentration := hv H A.extension_concentrated
           gaussian := hg
           incoming := hin
           cross := hcross }⟩
end Bamler.MetricFlow.SupportedEndpointSystem
