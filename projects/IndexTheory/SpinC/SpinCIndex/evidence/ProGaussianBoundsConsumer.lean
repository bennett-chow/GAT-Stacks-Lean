import SpinCIndex.evidence.ProHermitianMetricConsumer
import IndexTheory.SpinCIndex.GaussianBundleBounds

/-! Compact-family Gaussian estimates in BOTH original chiral spinor norms.
The real-part metric is supplied by the proved original unitary-atlas adapter,
not a new caller assumption. The smooth original connection, actual potential
and smooth geometric parameter families remain explicit producer inputs. -/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProGaussianBoundsConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [T2Space P]

local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
local instance : IsContMDiffRiemannianBundle I ∞ positiveSpinors C.positiveCore.Fiber :=
  originalPositiveRealMetric
local instance : IsContMDiffRiemannianBundle I ∞ negativeSpinors C.negativeCore.Fiber :=
  originalNegativeRealMetric

/-- The compact-family bound in the SAME original positive spinor norm. -/
theorem originalPositiveGaussianBound
    (g : SmoothRiemannianMetric I M)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    (K : ∀ x, C.positiveCore.Fiber x →L[ℝ] C.positiveCore.Fiber x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors) (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ) {σ : P → ∀ x, C.positiveCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) U)
    {Kpar : Set (P × M)} (hC : IsCompact Kpar) (hCU : Kpar ⊆ U) (r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ A ≥ 0, ∀ z ∈ Kpar, τ z.1 ≠ 0 → ∀ j ≤ r,
      ‖τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2‖ ≤
          A * Real.exp (-e z.1 z.2 / (2 * τ z.1)) := by
  with_reducible
    exact exists_compact_gaussian_bound_iterate_bundleOperator (I := I) (IP := IP) (F := positiveSpinors)
      (V := C.positiveCore.Fiber) g A.positiveCovariantDerivative K hK hU he hτ hσ hC hCU r

/-- The compact-family bound in the SAME original positive spinor norm. -/
theorem originalPositiveUniformRescaledGaussianBound
    (g : SmoothRiemannianMetric I M)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    (K : ∀ x, C.positiveCore.Fiber x →L[ℝ] C.positiveCore.Fiber x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors) (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ) {σ : P → ∀ x, C.positiveCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) U)
    {Kpar : Set (P × M)} (hC : IsCompact Kpar) (hCU : Kpar ⊆ U)
    (he0 : ∀ z ∈ Kpar, 0 ≤ e z.1 z.2) (r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ A ≥ 0, ∀ z ∈ Kpar, 0 < τ z.1 → ∀ j ≤ r,
      ‖τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2‖ ≤ A := by
  with_reducible
    exact exists_compact_bound_iterate_bundleOperator_gaussian (I := I) (IP := IP) (F := positiveSpinors)
      (V := C.positiveCore.Fiber) g A.positiveCovariantDerivative K hK hU he hτ hσ hC hCU he0 r

/-- The compact-family bound in the SAME original negative spinor norm. -/
theorem originalNegativeGaussianBound
    (g : SmoothRiemannianMetric I M)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (K : ∀ x, C.negativeCore.Fiber x →L[ℝ] C.negativeCore.Fiber x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors) (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ) {σ : P → ∀ x, C.negativeCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) U)
    {Kpar : Set (P × M)} (hC : IsCompact Kpar) (hCU : Kpar ⊆ U) (r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ A ≥ 0, ∀ z ∈ Kpar, τ z.1 ≠ 0 → ∀ j ≤ r,
      ‖τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2‖ ≤
          A * Real.exp (-e z.1 z.2 / (2 * τ z.1)) := by
  with_reducible
    exact exists_compact_gaussian_bound_iterate_bundleOperator (I := I) (IP := IP) (F := negativeSpinors)
      (V := C.negativeCore.Fiber) g A.negativeCovariantDerivative K hK hU he hτ hσ hC hCU r

/-- The compact-family bound in the SAME original negative spinor norm. -/
theorem originalNegativeUniformRescaledGaussianBound
    (g : SmoothRiemannianMetric I M)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (K : ∀ x, C.negativeCore.Fiber x →L[ℝ] C.negativeCore.Fiber x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors) (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ) {σ : P → ∀ x, C.negativeCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) U)
    {Kpar : Set (P × M)} (hC : IsCompact Kpar) (hCU : Kpar ⊆ U)
    (he0 : ∀ z ∈ Kpar, 0 ≤ e z.1 z.2) (r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ A ≥ 0, ∀ z ∈ Kpar, 0 < τ z.1 → ∀ j ≤ r,
      ‖τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2‖ ≤ A := by
  with_reducible
    exact exists_compact_bound_iterate_bundleOperator_gaussian (I := I) (IP := IP) (F := negativeSpinors)
      (V := C.negativeCore.Fiber) g A.negativeCovariantDerivative K hK hU he hτ hσ hC hCU he0 r

#check @originalPositiveGaussianBound
#print axioms originalPositiveGaussianBound
#check @originalPositiveUniformRescaledGaussianBound
#print axioms originalPositiveUniformRescaledGaussianBound
#check @originalNegativeGaussianBound
#print axioms originalNegativeGaussianBound
#check @originalNegativeUniformRescaledGaussianBound
#print axioms originalNegativeUniformRescaledGaussianBound

end IndexTheory.SpinCIndex.ProGaussianBoundsConsumer
