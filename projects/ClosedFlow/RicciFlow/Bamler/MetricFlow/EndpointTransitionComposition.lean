/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EndpointTransition
import RicciFlow.Bamler.MetricFlow.EndpointSystemLaws
import RicciFlow.Bamler.MetricFlow.CommonEndpointComposition
/-! # All strict reproduction cases involving two or three new endpoints -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow.SupportedEndpointSystem.Transition
variable {I : Set ℝ} {F : MetricFlow.{u} I} {H : ℝ≥0} {a b c : ℝ}
/-- Three transitions over the same fixed systems satisfy the reproduction identity. -/
theorem comp_eq
    {A : SupportedEndpointSystem F a H} {B : SupportedEndpointSystem F b H}
    {C : SupportedEndpointSystem F c H} {hab : a < b} {hbc : b < c} {hac : a < c}
    (AB : Transition A B hab) (BC : Transition B C hbc) (AC : Transition A C hac) :
    AB.kernel ∘ₖ BC.kernel = AC.kernel := by
  apply F.kernel_comp_of_common_endpoint_bounds c C.ambient C.concentrated C.futureContinuous
    C.approach C.above C.tendsTo C.futureIso C.futureTime C.futurePoint
    AB.kernel AB.contraction
    (fun U => B.incoming ⟨U.1, hbc.trans U.property⟩)
    (fun U => A.incoming ⟨U.1, hac.trans U.property⟩)
    (fun U => AB.incoming ⟨U.1, hbc.trans U.property⟩)
    BC.kernel AC.kernel
  · exact BC.cross
  · exact AC.cross
/-- Outgoing kernels compose through a second new time. -/
theorem past_comp
    {A : SupportedEndpointSystem F a H} {B : SupportedEndpointSystem F b H} {hab : a < b}
    (AB : Transition A B hab) (S : {s : I // (s : ℝ) < a}) :
    A.past.kernel S ∘ₖ AB.kernel = B.past.kernel ⟨S.1, S.property.trans hab⟩ := by
  have hk (x y : A.Slice) : wassersteinOnePrimal (A.past.kernel S x).toProbabilityMeasure
      (A.past.kernel S y).toProbabilityMeasure ≤ edist x y := by
    simpa only [ENNReal.coe_one, one_mul, WassersteinOne.edist_eq] using A.past.lipschitz S x y
  apply F.kernel_comp_of_common_endpoint_bounds b B.ambient B.concentrated B.futureContinuous
    B.approach B.above B.tendsTo B.futureIso B.futureTime B.futurePoint
    (A.past.kernel S) hk (fun U => A.incoming ⟨U.1, hab.trans U.property⟩)
    (fun U => F.kernel S.1 U.1 ((S.property.trans hab).trans U.property).le)
    (fun U => A.past_comp_incoming S ⟨U.1, hab.trans U.property⟩)
    AB.kernel (B.past.kernel ⟨S.1, S.property.trans hab⟩)
  · exact AB.cross
  · exact B.past_cross ⟨S.1, S.property.trans hab⟩

/-- A new-to-new transition factors through any original time between its endpoints. -/
theorem incoming_comp_past
    {A : SupportedEndpointSystem F a H} {B : SupportedEndpointSystem F b H} {hab : a < b}
    (AB : Transition A B hab) (R : I) (haR : a < (R : ℝ)) (hRb : (R : ℝ) < b) :
    A.incoming ⟨R, haR⟩ ∘ₖ B.past.kernel ⟨R, hRb⟩ = AB.kernel := by
  let : IsMarkovKernel (A.incoming ⟨R, haR⟩) := A.incoming_markov ⟨R, haR⟩
  let : IsMarkovKernel (B.past.kernel ⟨R, hRb⟩) := B.past.markov ⟨R, hRb⟩
  apply F.kernel_comp_of_common_endpoint_bounds b B.ambient B.concentrated B.futureContinuous
    B.approach B.above B.tendsTo B.futureIso B.futureTime B.futurePoint
    (A.incoming ⟨R, haR⟩) (A.incoming_contraction ⟨R, haR⟩)
    (fun U => F.kernel R U.1 (hRb.trans U.property).le)
    (fun U => A.incoming ⟨U.1, hab.trans U.property⟩)
    (fun U => A.incoming_comp ⟨R, haR⟩ ⟨U.1, hab.trans U.property⟩
      (hRb.trans U.property).le)
    (B.past.kernel ⟨R, hRb⟩) AB.kernel
  · exact B.past_cross ⟨R, hRb⟩
  · exact AB.cross

/-- The kernel of a transition is unique for the same two fixed endpoint systems. -/
theorem kernel_eq
    {A : SupportedEndpointSystem F a H} {B : SupportedEndpointSystem F b H} {hab : a < b}
    (AB AB' : Transition A B hab) : AB.kernel = AB'.kernel := by
  have hk (x y : A.Slice) : wassersteinOnePrimal (Kernel.id x).toProbabilityMeasure
      (Kernel.id y).toProbabilityMeasure ≤ edist x y := by
    simp only [Kernel.id_apply, wassersteinOnePrimal_dirac,
      Measure.coe_toProbabilityMeasure, lintegral_dirac, le_refl]
  have hh := F.kernel_comp_of_common_endpoint_bounds b B.ambient B.concentrated B.futureContinuous
    B.approach B.above B.tendsTo B.futureIso B.futureTime B.futurePoint
    Kernel.id hk (fun U => A.incoming ⟨U.1, hab.trans U.property⟩)
    (fun U => A.incoming ⟨U.1, hab.trans U.property⟩)
    (fun U => Kernel.id_comp (A.incoming ⟨U.1, hab.trans U.property⟩))
    AB.kernel AB'.kernel AB.cross AB'.cross
  simpa only [Kernel.id_comp] using hh
end Bamler.MetricFlow.SupportedEndpointSystem.Transition
