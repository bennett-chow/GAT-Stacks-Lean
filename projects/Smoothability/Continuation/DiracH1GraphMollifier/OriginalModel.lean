import Continuation.DiracFirstJet.FirstOrderCompatibility
import Continuation.DiracFirstJet.SupportCompatibility

/-! Literal donor scalar kernel, mollifier and weak equation, with definitional
correspondence to the already accepted original implementations. Helper exports
reuse accepted proofs; no alternate kernel, norm or distribution is chosen. -/
noncomputable section
open MeasureTheory
open scoped ContDiff Topology

namespace IndexTheory.Index.FirstOrderKernelMoment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Explicit mass-preserving dilation of a fixed real kernel. -/
def dilateKernel (ρ : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • x)

theorem dilateKernel_eq_accepted (ρ : E → ℝ) (ε : ℝ) :
    dilateKernel ρ ε = Smoothability.FirstOrderKernelMoment.dilateKernel ρ ε := rfl
end IndexTheory.Index.FirstOrderKernelMoment

namespace IndexTheory.Index.L2ApproximateIdentity
open FirstOrderKernelMoment
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E)
/-- The pointwise representative of the same fixed-kernel convolution. -/
def mollify (ρ : E → ℝ) (ε : ℝ) (u : E → F) : E → F :=
  fun x => ∫ y, dilateKernel ρ ε (x-y) • u y ∂μ

theorem mollify_eq_accepted (ρ : E → ℝ) (ε : ℝ) (u : E → F) :
    mollify μ ρ ε u = Smoothability.L2ApproximateIdentity.mollify μ ρ ε u := rfl

export Smoothability.L2ApproximateIdentity
  (contDiff_dilateKernel hasCompactSupport_dilateKernel scalar_kernel_bound
   contDiff_mollify integrable_mollify_row tendsto_mollify_sub_eLpNorm)
end IndexTheory.Index.L2ApproximateIdentity

namespace IndexTheory.Index.FirstOrderGraphMollification
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]
  (μ : Measure E)
/-- A scalar-test vector-valued distribution equation. Each derivative falls
on the actual test or coefficient; no derivative of u is mentioned. -/
def WeakEquation (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) (u : E → V) (f : E → W) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • f x ∂μ) =
      -(∑ j, ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ) -
        (∑ j, ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ) +
          ∫ x, φ x • b x (u x) ∂μ

theorem weakEquation_iff_accepted
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) (u : E → V) (f : E → W) :
    WeakEquation μ a b v u f ↔
      Smoothability.FirstOrderGraphMollification.WeakEquation μ a b v u f := Iff.rfl

export Smoothability.FirstOrderGraphMollification
  (integrable_compact_clm_apply integrable_scalar_coefficient fderiv_translated_kernel
   fderiv_mollify tendsto_graph_mollify_of_compact_coefficients)
end IndexTheory.Index.FirstOrderGraphMollification

namespace IndexTheory.Index.SupportedMollification
export Smoothability.SupportedMollification (exists_uniform_mollify_support_buffer)
end IndexTheory.Index.SupportedMollification
