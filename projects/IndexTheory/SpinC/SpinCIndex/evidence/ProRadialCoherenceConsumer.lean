import SpinCIndex.evidence.ProHermitianMetricConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer
import IndexTheory.SpinCIndex.RadialParallelTransport
import IndexTheory.SpinCIndex.ConnectionCurveReparam
import IndexTheory.SpinCIndex.RadialConnectionGauge
import IndexTheory.SpinCIndex.RadialTransportCoherence

/-! Eight boundaries on the two original chiral connections: construct the SAME
smooth unitary families with radial scaling; derive endpoint section parallelism
from a fixed vector in the actual atlas; derive the defined radial gauge from
endpoint coframe values; derive local endpoint smoothness through the actual
 inverse chart. Original smoothness and coframe assembly inputs remain
explicit; none is a geometric index theorem. -/

noncomputable section
open Bundle Set DifferentialGeometry
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProRadialCoherenceConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric

/-- The SAME original positive radial transport has smooth unitary laws
and a proved scaling identity between the actual radial paths. -/
theorem originalPositiveRadialTransport_coherent_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (U : TopologicalSpace.Opens Model4) (hU : StarConvex ℝ 0 (U : Set Model4))
    {Φ : Model4 → M} (hΦ : ContMDiffOn 𝓘(ℝ, Model4) I ∞ Φ U) :
    let γ : ℝ → U → M := fun t p => Φ (t • (p : Model4))
    ∃ T : ∀ t : ℝ, ∀ p : U, C.positiveCore.Fiber (γ 0 p) ≃L[ℝ] C.positiveCore.Fiber (γ t p),
      (∀ p : U, γ 0 p = Φ 0) ∧
      (∀ p : U, γ 1 p = Φ (p : Model4)) ∧
      (∀ p : U, ∀ v : C.positiveCore.Fiber (γ 0 p), T 0 p v = v) ∧
      (∀ (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
          (fun q : (ℝ × U) × positiveSpinors =>
            (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ 0 q.1.2) q.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
          {q | q.1.1 ∈ Icc 0 1 ∧ γ 0 q.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
          (fun q : (ℝ × U) × positiveSpinors =>
            (⟨γ 0 q.1.2, (T q.1.1 q.1.2).symm
              (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
          {q | q.1.1 ∈ Icc 0 1 ∧ γ q.1.1 q.1.2 ∈ e.baseSet}) ∧
      (∀ p : U, ∀ v : C.positiveCore.Fiber (γ 0 p), ∀ t ∈ Icc 0 1,
        A.positiveCovariantDerivative.derivAlongWithin (fun t => γ t p) (fun t => T t p v) (Icc 0 1) t = 0) ∧
      (∀ p : U, ∀ v : C.positiveCore.Fiber (γ 0 p), A.positiveCovariantDerivative.IsPiecewiseParallelOn
        (fun t => γ t p) (fun t => T t p v) 0 1) ∧
      (∀ t ∈ Icc 0 1, ∀ p : U, ∀ c : ℂ, ∀ v : C.positiveCore.Fiber (γ 0 p),
        T t p (c • v) = c • T t p v) ∧
      (∀ t ∈ Icc 0 1, ∀ p : U, ∀ v w : C.positiveCore.Fiber (γ 0 p),
        inner ℂ (T t p v) (T t p w) = inner ℂ v w) ∧
      (∀ h₀ : (0 : Model4) ∈ U, ∀ t ∈ Icc 0 1, ∀ v : C.positiveCore.Fiber (γ 0 ⟨0, h₀⟩),
        HEq (T t ⟨0, h₀⟩ v) v) ∧
      (∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
        (v : C.positiveCore.Fiber (γ 0 p))
        (w : C.positiveCore.Fiber (γ 0 ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩)),
        HEq w v → ∀ t ∈ Icc 0 1,
          HEq (T t ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v)) := by
  exact exists_radial_complex_unitary_transport_coherent (I := I) (F := positiveSpinors)
    (V := C.positiveCore.Fiber) A.positiveCovariantDerivative hcov
    (originalPositiveConnection_isMetricCompatible A)
    (fun c σ _ hσ => originalPositiveConnection_complex_smul A c σ hσ) U hU hΦ

#check @originalPositiveRadialTransport_coherent_exists
#print axioms originalPositiveRadialTransport_coherent_exists

/-- The SAME original negative radial transport has smooth unitary laws
and a proved scaling identity between the actual radial paths. -/
theorem originalNegativeRadialTransport_coherent_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (U : TopologicalSpace.Opens Model4) (hU : StarConvex ℝ 0 (U : Set Model4))
    {Φ : Model4 → M} (hΦ : ContMDiffOn 𝓘(ℝ, Model4) I ∞ Φ U) :
    let γ : ℝ → U → M := fun t p => Φ (t • (p : Model4))
    ∃ T : ∀ t : ℝ, ∀ p : U, C.negativeCore.Fiber (γ 0 p) ≃L[ℝ] C.negativeCore.Fiber (γ t p),
      (∀ p : U, γ 0 p = Φ 0) ∧
      (∀ p : U, γ 1 p = Φ (p : Model4)) ∧
      (∀ p : U, ∀ v : C.negativeCore.Fiber (γ 0 p), T 0 p v = v) ∧
      (∀ (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
          (fun q : (ℝ × U) × negativeSpinors =>
            (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ 0 q.1.2) q.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
          {q | q.1.1 ∈ Icc 0 1 ∧ γ 0 q.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
          (fun q : (ℝ × U) × negativeSpinors =>
            (⟨γ 0 q.1.2, (T q.1.1 q.1.2).symm
              (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
          {q | q.1.1 ∈ Icc 0 1 ∧ γ q.1.1 q.1.2 ∈ e.baseSet}) ∧
      (∀ p : U, ∀ v : C.negativeCore.Fiber (γ 0 p), ∀ t ∈ Icc 0 1,
        A.negativeCovariantDerivative.derivAlongWithin (fun t => γ t p) (fun t => T t p v) (Icc 0 1) t = 0) ∧
      (∀ p : U, ∀ v : C.negativeCore.Fiber (γ 0 p), A.negativeCovariantDerivative.IsPiecewiseParallelOn
        (fun t => γ t p) (fun t => T t p v) 0 1) ∧
      (∀ t ∈ Icc 0 1, ∀ p : U, ∀ c : ℂ, ∀ v : C.negativeCore.Fiber (γ 0 p),
        T t p (c • v) = c • T t p v) ∧
      (∀ t ∈ Icc 0 1, ∀ p : U, ∀ v w : C.negativeCore.Fiber (γ 0 p),
        inner ℂ (T t p v) (T t p w) = inner ℂ v w) ∧
      (∀ h₀ : (0 : Model4) ∈ U, ∀ t ∈ Icc 0 1, ∀ v : C.negativeCore.Fiber (γ 0 ⟨0, h₀⟩),
        HEq (T t ⟨0, h₀⟩ v) v) ∧
      (∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
        (v : C.negativeCore.Fiber (γ 0 p))
        (w : C.negativeCore.Fiber (γ 0 ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩)),
        HEq w v → ∀ t ∈ Icc 0 1,
          HEq (T t ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v)) := by
  exact exists_radial_complex_unitary_transport_coherent (I := I) (F := negativeSpinors)
    (V := C.negativeCore.Fiber) A.negativeCovariantDerivative hcov
    (originalNegativeConnection_isMetricCompatible A)
    (fun c σ _ hσ => originalNegativeConnection_complex_smul A c σ hσ) U hU hΦ

#check @originalNegativeRadialTransport_coherent_exists
#print axioms originalNegativeRadialTransport_coherent_exists


omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- An actual endpoint section inherits the parallel equation of the SAME
original positive transport, by the proved radial coherence and locality. -/
theorem originalPositiveEndpointSection_parallel
    (U : TopologicalSpace.Opens Model4) (hU : StarConvex ℝ 0 (U : Set Model4))
    {Φ : Model4 → M}
    (T : ∀ t : ℝ, ∀ p : U, C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ] C.positiveCore.Fiber (Φ (t • (p : Model4))))
    (hscale : ∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
      (v : C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
      (w : C.positiveCore.Fiber (Φ ((0 : ℝ) • (r • (p : Model4))))), HEq w v → ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v))
    (e : Trivialization positiveSpinors
      (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M))
    [MemTrivializationAtlas e] (he : Φ 0 ∈ e.baseSet) (ξ₀ : C.positiveCore.Fiber (Φ 0))
    (η : ∀ p : U, C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
    (hηdef : ∀ p : U, η p = e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
      (e.continuousLinearMapAt ℝ (Φ 0) ξ₀))
    (σ : ∀ x, C.positiveCore.Fiber x) (hσ : ∀ p : U, HEq (σ (Φ (p : Model4))) (T 1 p (η p)))
    (hTpar : ∀ p : U, ∀ t ∈ Icc 0 1,
      A.positiveCovariantDerivative.derivAlongWithin (fun s : ℝ => Φ (s • (p : Model4)))
        (fun s => T s p (η p)) (Icc 0 1) t = 0)
    (p : U) (t : ℝ) (ht : t ∈ Icc 0 1) :
    A.positiveCovariantDerivative.derivAlongWithin (fun s : ℝ => Φ (s • (p : Model4)))
      (fun s => σ (Φ (s • (p : Model4)))) (Icc 0 1) t = 0 := by
  have hη (p q : U) : HEq (η p) (η q) := by
    rw [hηdef p, hηdef q]
    exact (initialVector_in_radial_source_heq (Φ := Φ) e he (p : Model4) ξ₀).trans
      (initialVector_in_radial_source_heq (Φ := Φ) e he (q : Model4) ξ₀).symm
  exact radial_endpoint_section_parallel (I := I) (F := positiveSpinors)
    (V := C.positiveCore.Fiber) A.positiveCovariantDerivative
    U hU T hscale η hη σ hσ hTpar p t ht

#check @originalPositiveEndpointSection_parallel
#print axioms originalPositiveEndpointSection_parallel

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- An actual endpoint section inherits the parallel equation of the SAME
original negative transport, by the proved radial coherence and locality. -/
theorem originalNegativeEndpointSection_parallel
    (U : TopologicalSpace.Opens Model4) (hU : StarConvex ℝ 0 (U : Set Model4))
    {Φ : Model4 → M}
    (T : ∀ t : ℝ, ∀ p : U, C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ] C.negativeCore.Fiber (Φ (t • (p : Model4))))
    (hscale : ∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
      (v : C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
      (w : C.negativeCore.Fiber (Φ ((0 : ℝ) • (r • (p : Model4))))), HEq w v → ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v))
    (e : Trivialization negativeSpinors
      (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M))
    [MemTrivializationAtlas e] (he : Φ 0 ∈ e.baseSet) (ξ₀ : C.negativeCore.Fiber (Φ 0))
    (η : ∀ p : U, C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
    (hηdef : ∀ p : U, η p = e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
      (e.continuousLinearMapAt ℝ (Φ 0) ξ₀))
    (σ : ∀ x, C.negativeCore.Fiber x) (hσ : ∀ p : U, HEq (σ (Φ (p : Model4))) (T 1 p (η p)))
    (hTpar : ∀ p : U, ∀ t ∈ Icc 0 1,
      A.negativeCovariantDerivative.derivAlongWithin (fun s : ℝ => Φ (s • (p : Model4)))
        (fun s => T s p (η p)) (Icc 0 1) t = 0)
    (p : U) (t : ℝ) (ht : t ∈ Icc 0 1) :
    A.negativeCovariantDerivative.derivAlongWithin (fun s : ℝ => Φ (s • (p : Model4)))
      (fun s => σ (Φ (s • (p : Model4)))) (Icc 0 1) t = 0 := by
  have hη (p q : U) : HEq (η p) (η q) := by
    rw [hηdef p, hηdef q]
    exact (initialVector_in_radial_source_heq (Φ := Φ) e he (p : Model4) ξ₀).trans
      (initialVector_in_radial_source_heq (Φ := Φ) e he (q : Model4) ξ₀).symm
  exact radial_endpoint_section_parallel (I := I) (F := negativeSpinors)
    (V := C.negativeCore.Fiber) A.negativeCovariantDerivative
    U hU T hscale η hη σ hσ hTpar p t ht

#check @originalNegativeEndpointSection_parallel
#print axioms originalNegativeEndpointSection_parallel


omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Time-one values of the SAME original positive transport give radial gauge;
the inverse-frame parallel equation is derived, not an additional premise. -/
theorem originalPositiveRadialGauge_of_endpoint_transport
    (q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
    (U : TopologicalSpace.Opens Model4) (hU : StarConvex ℝ 0 (U : Set Model4))
    {Φ : Model4 → M}
    (T : ∀ t : ℝ, ∀ p : U, C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ] C.positiveCore.Fiber (Φ (t • (p : Model4))))
    (hscale : ∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
      (v : C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
      (w : C.positiveCore.Fiber (Φ ((0 : ℝ) • (r • (p : Model4))))), HEq w v → ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v))
    (η : ∀ p : U, positiveSpinors → C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
    (hη : ∀ p r : U, ∀ ξ : positiveSpinors, HEq (η p ξ) (η r ξ))
    (hendpoint : ∀ p : U, ∀ ξ : positiveSpinors,
      HEq ((q (Φ (p : Model4))).symm ξ) (T 1 p (η p ξ)))
    (hTpar : ∀ p : U, ∀ ξ : positiveSpinors, ∀ t ∈ Icc 0 1,
      A.positiveCovariantDerivative.derivAlongWithin (fun s : ℝ => Φ (s • (p : Model4)))
        (fun s => T s p (η p ξ)) (Icc 0 1) t = 0)
    (p : U)
    (hq : ∀ ξ : positiveSpinors, ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (Φ (p : Model4)))
    (hΦ : MDifferentiableAt 𝓘(ℝ, Model4) I Φ (p : Model4)) :
    pulledColumnConnectionForm (I := I) (F := positiveSpinors) (V := C.positiveCore.Fiber) A.positiveCovariantDerivative (realUnitaryCoframe q) Φ (p : Model4) (p : Model4) = 0 := by
  exact pulledColumnConnection_radial_zero_of_endpoint_transport
    (I := I) (F := positiveSpinors) (V := C.positiveCore.Fiber)
    A.positiveCovariantDerivative (realUnitaryCoframe q)
    U hU T hscale η hη hendpoint hTpar p hq hΦ

#check @originalPositiveRadialGauge_of_endpoint_transport
#print axioms originalPositiveRadialGauge_of_endpoint_transport

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Time-one values of the SAME original negative transport give radial gauge;
the inverse-frame parallel equation is derived, not an additional premise. -/
theorem originalNegativeRadialGauge_of_endpoint_transport
    (q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
    (U : TopologicalSpace.Opens Model4) (hU : StarConvex ℝ 0 (U : Set Model4))
    {Φ : Model4 → M}
    (T : ∀ t : ℝ, ∀ p : U, C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ] C.negativeCore.Fiber (Φ (t • (p : Model4))))
    (hscale : ∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
      (v : C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
      (w : C.negativeCore.Fiber (Φ ((0 : ℝ) • (r • (p : Model4))))), HEq w v → ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v))
    (η : ∀ p : U, negativeSpinors → C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
    (hη : ∀ p r : U, ∀ ξ : negativeSpinors, HEq (η p ξ) (η r ξ))
    (hendpoint : ∀ p : U, ∀ ξ : negativeSpinors,
      HEq ((q (Φ (p : Model4))).symm ξ) (T 1 p (η p ξ)))
    (hTpar : ∀ p : U, ∀ ξ : negativeSpinors, ∀ t ∈ Icc 0 1,
      A.negativeCovariantDerivative.derivAlongWithin (fun s : ℝ => Φ (s • (p : Model4)))
        (fun s => T s p (η p ξ)) (Icc 0 1) t = 0)
    (p : U)
    (hq : ∀ ξ : negativeSpinors, ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (Φ (p : Model4)))
    (hΦ : MDifferentiableAt 𝓘(ℝ, Model4) I Φ (p : Model4)) :
    pulledColumnConnectionForm (I := I) (F := negativeSpinors) (V := C.negativeCore.Fiber) A.negativeCovariantDerivative (realUnitaryCoframe q) Φ (p : Model4) (p : Model4) = 0 := by
  exact pulledColumnConnection_radial_zero_of_endpoint_transport
    (I := I) (F := negativeSpinors) (V := C.negativeCore.Fiber)
    A.negativeCovariantDerivative (realUnitaryCoframe q)
    U hU T hscale η hη hendpoint hTpar p hq hΦ

#check @originalNegativeRadialGauge_of_endpoint_transport
#print axioms originalNegativeRadialGauge_of_endpoint_transport

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Actual endpoint values and the smooth inverse chart give local smoothness
of the original chiral section, with the original bundle atlas and one fixed
center vector. No smoothness of an arbitrary totalization is assumed. -/
theorem originalPositiveEndpointSection_smooth
    (U : TopologicalSpace.Opens Model4) {Φ : Model4 → M}
    (T : ∀ t : ℝ, ∀ p : U, C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ] C.positiveCore.Fiber (Φ (t • (p : Model4))))
    (hTf : ∀ (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun q : (ℝ × U) × positiveSpinors =>
          (⟨Φ (q.1.1 • (q.1.2 : Model4)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : Model4))) q.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : Model4)) ∈ e.baseSet})
    (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M))
    [MemTrivializationAtlas e] (he : Φ 0 ∈ e.baseSet) (ξ : C.positiveCore.Fiber (Φ 0))
    {S : Set M} (Ψ : M → U) (hΨ : ContMDiffOn I 𝓘(ℝ, Model4) ∞ Ψ S)
    (hinv : ∀ y ∈ S, Φ (Ψ y : Model4) = y)
    (σ : ∀ y, C.positiveCore.Fiber y)
    (hσ : ∀ p : U, HEq (σ (Φ (p : Model4))) (T 1 p
      (e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
        (e.continuousLinearMapAt ℝ (Φ 0) ξ)))) :
    ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) S := by
  exact contMDiffOn_radial_endpoint_section U T hTf e he ξ Ψ hΨ hinv σ hσ

#check originalPositiveEndpointSection_smooth
#print axioms originalPositiveEndpointSection_smooth

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Actual endpoint values and the smooth inverse chart give local smoothness
of the original chiral section, with the original bundle atlas and one fixed
center vector. No smoothness of an arbitrary totalization is assumed. -/
theorem originalNegativeEndpointSection_smooth
    (U : TopologicalSpace.Opens Model4) {Φ : Model4 → M}
    (T : ∀ t : ℝ, ∀ p : U, C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ] C.negativeCore.Fiber (Φ (t • (p : Model4))))
    (hTf : ∀ (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun q : (ℝ × U) × negativeSpinors =>
          (⟨Φ (q.1.1 • (q.1.2 : Model4)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : Model4))) q.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : Model4)) ∈ e.baseSet})
    (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M))
    [MemTrivializationAtlas e] (he : Φ 0 ∈ e.baseSet) (ξ : C.negativeCore.Fiber (Φ 0))
    {S : Set M} (Ψ : M → U) (hΨ : ContMDiffOn I 𝓘(ℝ, Model4) ∞ Ψ S)
    (hinv : ∀ y ∈ S, Φ (Ψ y : Model4) = y)
    (σ : ∀ y, C.negativeCore.Fiber y)
    (hσ : ∀ p : U, HEq (σ (Φ (p : Model4))) (T 1 p
      (e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
        (e.continuousLinearMapAt ℝ (Φ 0) ξ)))) :
    ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) S := by
  exact contMDiffOn_radial_endpoint_section U T hTf e he ξ Ψ hΨ hinv σ hσ

#check originalNegativeEndpointSection_smooth
#print axioms originalNegativeEndpointSection_smooth

end IndexTheory.SpinCIndex.ProRadialCoherenceConsumer
