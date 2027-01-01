import SpinCIndex.evidence.ProCenterRadialTransportConsumer
import SpinCIndex.evidence.ProHermitianMetricConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer

/-! ONE center-preserving radial transport family on each ORIGINAL chiral
bundle. Both use the supplied SAME center domain, vector domain and Phi.
The original global smooth-connection witness stays explicit. -/

noncomputable section
open Bundle Set DifferentialGeometry
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProCenterRadialTransportConsumer
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProOriginalCenterTransportConsumer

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

/-- The actual positive connection constructs one joint family, including
both atlas maps, parallel laws, complex unitarity and every central ray. -/
theorem originalPositiveCenterTransport_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hU : StarConvex ℝ 0 (U : Set Model4)) (Φ : M → Model4 → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hzero : ∀ p ∈ S, Φ p 0 = p) :
    let γ : ℝ → (S × U) → M := fun t z => Φ z.1 (t • (z.2 : Model4))
    ∃ T : ∀ t : ℝ, ∀ z : S × U, C.positiveCore.Fiber (γ 0 z) ≃L[ℝ] C.positiveCore.Fiber (γ t z),
      (∀ z : S × U, γ 0 z = (z.1 : M)) ∧
      (∀ z : S × U, γ 1 z = Φ z.1 z.2) ∧
      (∀ z : S × U, ∀ v : C.positiveCore.Fiber (γ 0 z), T 0 z v = v) ∧
      (∀ (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, positiveSpinors))
          (I.prod 𝓘(ℝ, positiveSpinors)) ∞
          (fun z : (ℝ × (S × U)) × positiveSpinors =>
            (⟨γ z.1.1 z.1.2, T z.1.1 z.1.2 (e.symmL ℝ (γ 0 z.1.2) z.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ 0 z.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, positiveSpinors))
          (I.prod 𝓘(ℝ, positiveSpinors)) ∞
          (fun z : (ℝ × (S × U)) × positiveSpinors =>
            (⟨γ 0 z.1.2, (T z.1.1 z.1.2).symm
              (e.symmL ℝ (γ z.1.1 z.1.2) z.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ z.1.1 z.1.2 ∈ e.baseSet}) ∧
      (∀ z : S × U, ∀ v : C.positiveCore.Fiber (γ 0 z), ∀ t ∈ Icc 0 1,
        A.positiveCovariantDerivative.derivAlongWithin (fun t => γ t z) (fun t => T t z v) (Icc 0 1) t = 0) ∧
      (∀ z : S × U, ∀ v : C.positiveCore.Fiber (γ 0 z), A.positiveCovariantDerivative.IsPiecewiseParallelOn
        (fun t => γ t z) (fun t => T t z v) 0 1) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ a : ℂ, ∀ v : C.positiveCore.Fiber (γ 0 z),
        T t z (a • v) = a • T t z v) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ v w : C.positiveCore.Fiber (γ 0 z),
        inner ℂ (T t z v) (T t z w) = inner ℂ v w) ∧
      (∀ h₀ : (0 : Model4) ∈ U, ∀ p : S, ∀ t ∈ Icc 0 1,
        ∀ v : C.positiveCore.Fiber (γ 0 (p, ⟨0, h₀⟩)), HEq (T t (p, ⟨0, h₀⟩) v) v) := by
  exact exists_center_radial_complex_unitary_transport (I := I) (F := positiveSpinors)
    (V := C.positiveCore.Fiber) A.positiveCovariantDerivative hcov
    (originalPositiveConnection_isMetricCompatible A)
    (fun a σ _ hσ => originalPositiveConnection_complex_smul A a σ hσ)
    S U hU Φ hΦ hzero

#check @originalPositiveCenterTransport_exists
#print axioms originalPositiveCenterTransport_exists

/-- The actual negative connection constructs one joint family, including
both atlas maps, parallel laws, complex unitarity and every central ray. -/
theorem originalNegativeCenterTransport_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hU : StarConvex ℝ 0 (U : Set Model4)) (Φ : M → Model4 → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hzero : ∀ p ∈ S, Φ p 0 = p) :
    let γ : ℝ → (S × U) → M := fun t z => Φ z.1 (t • (z.2 : Model4))
    ∃ T : ∀ t : ℝ, ∀ z : S × U, C.negativeCore.Fiber (γ 0 z) ≃L[ℝ] C.negativeCore.Fiber (γ t z),
      (∀ z : S × U, γ 0 z = (z.1 : M)) ∧
      (∀ z : S × U, γ 1 z = Φ z.1 z.2) ∧
      (∀ z : S × U, ∀ v : C.negativeCore.Fiber (γ 0 z), T 0 z v = v) ∧
      (∀ (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, negativeSpinors))
          (I.prod 𝓘(ℝ, negativeSpinors)) ∞
          (fun z : (ℝ × (S × U)) × negativeSpinors =>
            (⟨γ z.1.1 z.1.2, T z.1.1 z.1.2 (e.symmL ℝ (γ 0 z.1.2) z.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ 0 z.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, negativeSpinors))
          (I.prod 𝓘(ℝ, negativeSpinors)) ∞
          (fun z : (ℝ × (S × U)) × negativeSpinors =>
            (⟨γ 0 z.1.2, (T z.1.1 z.1.2).symm
              (e.symmL ℝ (γ z.1.1 z.1.2) z.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ z.1.1 z.1.2 ∈ e.baseSet}) ∧
      (∀ z : S × U, ∀ v : C.negativeCore.Fiber (γ 0 z), ∀ t ∈ Icc 0 1,
        A.negativeCovariantDerivative.derivAlongWithin (fun t => γ t z) (fun t => T t z v) (Icc 0 1) t = 0) ∧
      (∀ z : S × U, ∀ v : C.negativeCore.Fiber (γ 0 z), A.negativeCovariantDerivative.IsPiecewiseParallelOn
        (fun t => γ t z) (fun t => T t z v) 0 1) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ a : ℂ, ∀ v : C.negativeCore.Fiber (γ 0 z),
        T t z (a • v) = a • T t z v) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ v w : C.negativeCore.Fiber (γ 0 z),
        inner ℂ (T t z v) (T t z w) = inner ℂ v w) ∧
      (∀ h₀ : (0 : Model4) ∈ U, ∀ p : S, ∀ t ∈ Icc 0 1,
        ∀ v : C.negativeCore.Fiber (γ 0 (p, ⟨0, h₀⟩)), HEq (T t (p, ⟨0, h₀⟩) v) v) := by
  exact exists_center_radial_complex_unitary_transport (I := I) (F := negativeSpinors)
    (V := C.negativeCore.Fiber) A.negativeCovariantDerivative hcov
    (originalNegativeConnection_isMetricCompatible A)
    (fun a σ _ hσ => originalNegativeConnection_complex_smul A a σ hσ)
    S U hU Φ hΦ hzero

#check @originalNegativeCenterTransport_exists
#print axioms originalNegativeCenterTransport_exists

end IndexTheory.SpinCIndex.ProOriginalCenterTransportConsumer
