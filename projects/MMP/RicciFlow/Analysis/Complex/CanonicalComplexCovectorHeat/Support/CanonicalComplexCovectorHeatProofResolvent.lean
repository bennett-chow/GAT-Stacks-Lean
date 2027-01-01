/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofForms
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofOperator
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofMaps

/-! Whole-proof SOURCE, uncompiled. Weak graph and variational equations are recovered
from the actual real minimal Hodge form on the same domain and the produced normalization. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
/-- Replace two equal arguments of the same equation without changing its test or value. -/
theorem equation_transport_two {X Y Z : Type*} (f : X → Y → Z)
    (a b : X) (c d : Y) (ha : a = b) (hc : c = d) (z : Z) (h : f b d = z) :
    f a c = z := (congrArg₂ f ha hc).trans h

universe uE uM
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance resolventRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance resolventRealPhysicalInner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] :
    InnerProductSpace ℝ (QL2 g) := InnerProductSpace.rclikeToReal ℂ _

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
  (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)

variable [qN : NormedAddCommGroup (QL2 g)] [qI : InnerProductSpace ℂ (QL2 g)]
  (F : PhysicalMap g) [gI : InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] QL2 g)
  (T : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g)
  (V : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B)
  (hN : NormalizationLaws g hg F B H K P T V)


variable [qComplete : CompleteSpace (QL2 g)]
variable (hD : CanonicalMinimalHodgeJOriginal.DomainContract g hg B C H)
  (hV : ∀ (r : ℝ) (u : complexGraphDomain B), (r : ℂ) • u = r • u)
  (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
  (hR : Minimal.Realization.ResolventContract B W A)
  (hcommR : ∀ r f, CanonicalMinimalHodgeJOriginal.J0 g hg
    (Minimal.Realization.resolvent B W r f) =
      Minimal.Realization.resolvent B W r (CanonicalMinimalHodgeJOriginal.J0 g hg f))
  (Ac : QL2 g →ₗ.[ℂ] QL2 g)
  (hgA : ∀ x h, (T x, T h) ∈ Ac.graph ↔ (x, h) ∈ A.graph)
  (Rc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] QL2 g)
  (Wc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] complexGraphDomain B)
  (hRc : ∀ r f, Rc r (T f) = T (Minimal.Realization.resolvent B W r f))
  (hWc : ∀ r f, Wc r (T f) = V (W r f))

omit qComplete in
include hN hRc in
/-- The resolvent intertwines the actual unnormalized physical mass map. -/
theorem resolvent_physical_apply (r : Minimal.Realization.PositiveShift) (f : CovectorL2 g) :
    Rc r (F f) = F (Minimal.Realization.resolvent B W r f) := by
  have hY : ∀ (r : ℝ) (y : QL2 g), (r : ℂ) • y = r • y := Complex.coe_smul
  exact physical_intertwining_of_normalized T T F F hN.1 hN.1 hY hY
    (Minimal.Realization.resolvent B W r) (Rc r) (hRc r) f

omit qComplete in
include hN hWc in
/-- The variational lift intertwines the original physical minimal-domain map. -/
theorem resolvent_lift_physical_apply
    (hVreal : ∀ (r : ℝ) (u : complexGraphDomain B), (r : ℂ) • u = r • u)
    (r : Minimal.Realization.PositiveShift) (f : CovectorL2 g) : Wc r (F f) = K (W r f) := by
  have hY : ∀ (r : ℝ) (y : QL2 g), (r : ℂ) • y = r • y := Complex.coe_smul
  exact heat_checked_app% physical_intertwining_of_normalized [
    (CovectorL2 g), (QL2 g), ↥(graphDomain B), ↥(complexGraphDomain B),
    (inferInstance : NormedAddCommGroup (CovectorL2 g)),
    (inferInstance : NormedSpace ℝ (CovectorL2 g)),
    (inferInstance : NormedAddCommGroup (graphDomain B)),
    (inferInstance : NormedSpace ℝ (graphDomain B)), qN,
    (inferInstance : NormedSpace ℝ (QL2 g)), (inferInstance : NormedSpace ℂ (QL2 g)),
    (inferInstance : NormedAddCommGroup (complexGraphDomain B)),
    (inferInstance : NormedSpace ℝ (complexGraphDomain B)),
    (inferInstance : NormedSpace ℂ (complexGraphDomain B)),
    T, V, F, K.toContinuousLinearMap, hN.1, hN.2.1, hY, hVreal, (W r), (Wc r),
    (fun f : CovectorL2 g => hWc r f), f]

omit qComplete in
include hN hWc hRc in
/-- The mass projection of the actual variational lift is the actual resolvent. -/
theorem resolvent_lift_mass (r : Minimal.Realization.PositiveShift) (x : QL2 g) :
    P (Wc r x) = Rc r x := by
  obtain ⟨f, rfl⟩ := T.surjective x
  calc
    P (Wc r (T f)) = P (V (W r f)) := congrArg P (hWc r f)
    _ = T (realize B (W r f)) := hN.2.2.2.2.1 (W r f)
    _ = Rc r (T f) := (hRc r f).symm

omit qComplete in
include hN hR hD hWc hRc in
/-- The actual complex variational identity retains both real and imaginary test equations. -/
theorem resolvent_variational (r : Minimal.Realization.PositiveShift) (x : QL2 g)
    (w : complexGraphDomain B) :
    complexGraphEnergy B (Wc r x) w + (r.val : ℂ) * ⟪Rc r x, P w⟫_ℂ = ⟪x, P w⟫_ℂ := by
  obtain ⟨f, rfl⟩ := T.surjective x
  have hW := hR.1
  have hv := heat_context_app% complex_variational
  exact heat_checked_app% equation_transport_two [
    ↥(complexGraphDomain B), (QL2 g), ℂ,
    (fun (u : complexGraphDomain B) (y : QL2 g) =>
      complexGraphEnergy B u w + (r.val : ℂ) * ⟪y, P w⟫_ℂ),
    (Wc r (T f)), (V (W r f)), (Rc r (T f)),
    (T (Minimal.Realization.resolvent B W r f)), (hWc r f), (hRc r f),
    (⟪T f, P w⟫_ℂ), hv]

omit qComplete in
include hN hR hWc in
/-- Uniqueness in the actual complex form domain is inherited from the real variational law. -/
theorem resolvent_variational_unique (r : Minimal.Realization.PositiveShift) (x : QL2 g)
    (u : complexGraphDomain B)
    (hu : ∀ v, complexGraphEnergy B u v + (r.val : ℂ) * ⟪P u, P v⟫_ℂ = ⟪x, P v⟫_ℂ) :
    u = Wc r x := by
  obtain ⟨f, rfl⟩ := T.surjective x
  rw [hWc]
  let w := u
  have hw := hu
  have hW := hR.1
  exact heat_context_app% complex_variational_unique

include hN hR hcommR hRc in
/-- Self-adjointness, positivity, sharp norm, injection and dense range of the resolvent. -/
theorem resolvent_operator_properties (r : Minimal.Realization.PositiveShift) :
    IsSelfAdjoint (Rc r) ∧ (∀ x, 0 ≤ (⟪Rc r x, x⟫_ℂ).re) ∧
      ‖Rc r‖ ≤ r.val⁻¹ ∧ Function.Injective (Rc r) ∧ DenseRange (Rc r) := by
  have hr := hR.2.1 r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact complex_transport_selfAdjoint T
      (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
      hN.2.2.1 _ hr.1 (hcommR r) _ (hRc r)
  · exact complex_transport_nonnegative T _ hr.2.1 _ (hRc r)
  · exact complex_transport_norm_le T _ _ (hRc r) (le_of_lt (inv_pos.mpr r.property)) hr.2.2.1
  · exact complex_transport_injective T _ _ (hRc r) hr.2.2.2.1
  · exact complex_transport_denseRange T _ _ (hRc r) hr.2.2.2.2

omit gI qComplete in
include hR hgA hRc in
/-- First inverse law on every physical input, with exact actual graph membership. -/
theorem resolvent_graph_inverse (r : Minimal.Realization.PositiveShift) :
    ∀ x, (Rc r x, x - (r.val : ℂ) • Rc r x) ∈ Ac.graph := by
  have hY : ∀ (r : ℝ) (y : QL2 g), (r : ℂ) • y = r • y := Complex.coe_smul
  exact complex_shift_graph_inverse T hY A Ac hgA _ _ (hRc r) r.val (hR.2.2.1 r)

omit gI qComplete in
include hR hgA hRc in
/-- Second inverse law on the entire actual complex operator domain. -/
theorem resolvent_domain_inverse (r : Minimal.Realization.PositiveShift) :
    ∀ v : Ac.domain, Rc r ((r.val : ℂ) • v.val + Ac v) = v.val := by
  have hY : ∀ (r : ℝ) (y : QL2 g), (r : ℂ) • y = r • y := Complex.coe_smul
  exact complex_shift_domain_inverse T hY A Ac hgA _ _ (hRc r) r.val (hR.2.2.2.1 r)

omit gI qComplete in
include hR hRc in
/-- The literal two-shift resolvent identity preserves the original sign. -/
theorem resolvent_difference (r s : Minimal.Realization.PositiveShift) :
    Rc r - Rc s = ((s.val - r.val : ℝ) : ℂ) • (Rc r).comp (Rc s) := by
  have hY : ∀ (r : ℝ) (y : QL2 g), (r : ℂ) • y = r • y := Complex.coe_smul
  exact complex_resolvent_identity T hY _ _ _ _ (hRc r) (hRc s)
    (s.val - r.val) (hR.2.2.2.2 r s)

include hN hD hV hR hcommR hgA hRc hWc in
/-- All nine original physical resolvent laws, including both full inverse laws. -/
theorem resolvent_laws_of_normalized :
    heat_checked_app% ResolventLaws [E, eN, eC, eF, M, mT, mC, mI, mH, mS,
      g, qN, qI, qComplete, F, B, gI, K, P, W, Ac, Rc, Wc] := by
  have hVreal := hV
  exact heat_operator_and%[
    (heat_context_app% resolvent_physical_apply),
    (heat_context_app% resolvent_lift_physical_apply),
    (heat_context_app% resolvent_lift_mass),
    (heat_context_app% resolvent_variational),
    (heat_context_app% resolvent_variational_unique),
    (heat_context_app% resolvent_operator_properties),
    (heat_context_app% resolvent_graph_inverse),
    (heat_context_app% resolvent_domain_inverse),
    (heat_context_app% resolvent_difference)]
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
