/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Family.Defs
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The compact evolving heat-kernel contract

This file specifies `ER-HK-existence`, Theorem `thm:kernel` in
the project notes.
It defines a proposition to be proved; it does NOT prove kernel existence.

All operators and measures are those of the actual metric. The first space-time
pair is the later pair `(t,x)`; the second is the earlier pair `(s,y)`.
The kernel is represented by a total real-valued function, but its values outside
`a ≤ s < t ≤ b` have no meaning and uniqueness is asserted only on that domain.
In particular, equal-time evolution is the identity, not a kernel density.

Endpoint metric smoothness means local smooth extendibility. Time derivatives
in the kernel equations are within the actual closed intervals. This prevents
arbitrary values outside the time slab from changing endpoint equations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

open Bundle Filter Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

/-- `K x t y s` has later variables `(x,t)` and earlier variables `(y,s)`. -/
abbrev KernelFunction (M : Type*) := M → ℝ → M → ℝ → ℝ

/-- The positive time-separation domain, in the order `((t,x),(s,y))`. -/
def kernelDomain (M : Type*) (a b : ℝ) : Set ((ℝ × M) × (ℝ × M)) :=
  {p | a ≤ p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ b}

/-- Uncurrying in space-time order, used for joint regularity and uniqueness. -/
def kernelUncurry {M : Type*} (K : KernelFunction M) : (ℝ × M) × (ℝ × M) → ℝ :=
  fun p => K p.1.2 p.1.1 p.2.2 p.2.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The manuscript's local smooth-extension hypothesis for the metric tensor.
Only agreement on the closed slab is required of each local extension.
The existing metric-family extension theorem accepts exactly this hypothesis. -/
def MetricFamilyLocallySmoothOn (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) : Prop :=
  ∀ p ∈ Icc a b ×ˢ (univ : Set M), ∃ U ∈ 𝓝 p,
    ∃ l : (z : ℝ × M) → TangentSpace I z.2 →L[ℝ] TangentSpace I z.2 →L[ℝ] ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun z => (⟨z.2, l z⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) U ∧
      ∀ z ∈ U, z ∈ Icc a b ×ˢ (univ : Set M) → l z = (g z.1).inner z.2

/-- The actual half metric trace of the time derivative, with one-sided
derivatives at the slab endpoints. The centered chart Gram matrix gives
`(1/2) trace (G⁻¹ ∂ₜG)`, not the unweighted coordinate trace.
This is the closed-interval counterpart of `traceTimeDerivMetric / 2`. -/
def volumeRateWithin (g : ℝ → SmoothRiemannianMetric I M) (a b t : ℝ) (x : M) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace ((chartGramMatrix (g t) x x)⁻¹ *
    Matrix.of (fun i j =>
      derivWithin (fun r => chartGramMatrix (g r) x x i j) (Icc a b) t))

/-- At interior times the endpoint-safe definition agrees with the existing
metric trace used by the volume-variation API. -/
theorem volumeRateWithin_eq_half_traceTimeDerivMetric
    (g : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ} (ht : t ∈ Ioo a b) (x : M) :
    volumeRateWithin g a b t x = (1 / 2 : ℝ) * traceTimeDerivMetric I g t x := by
  unfold volumeRateWithin traceTimeDerivMetric
  simp only [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Joint smoothness of the density, including local extensions at the two
outer slab endpoints. No regularity or finite density is asserted at `s=t`. -/
def KernelSmoothOn (K : KernelFunction M) (a b : ℝ) : Prop :=
  ∀ p ∈ kernelDomain M a b, ∃ U ∈ 𝓝 p,
    ∃ F : (ℝ × M) × (ℝ × M) → ℝ,
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞ F U ∧
      EqOn F (kernelUncurry K) (U ∩ kernelDomain M a b)

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

/-- Local canonical Borel structure; it does not install a global measurable-space instance. -/
private abbrev borelMeasurableSpace : MeasurableSpace M := borel M

attribute [local instance] borelMeasurableSpace

/-- The intrinsic scalar Laplacian `div_g grad_g` at time `t`. -/
def sliceLaplacian (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (f : M → ℝ) : M → ℝ :=
  laplacian (LeviCivita (g t)) (g t) f

/-- The canonical Riemannian volume measure of the metric at time `t`. -/
def sliceVolume (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) : Measure M :=
  riemannianVolumeMeasure I M (g t)

/-- Evolution of initial data by the density, with the identity at equal time.
Values for `t<s` or outside the slab are irrelevant to the contract. -/
def kernelEvolution (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s : ℝ) (φ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  if t = s then φ x else ∫ y, K x t y s * φ y ∂sliceVolume g s

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Equal-time evolution is exactly the prescribed initial value. -/
@[simp] theorem kernelEvolution_self (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s : ℝ) (φ : M → ℝ) (x : M) :
    kernelEvolution g K s φ s x = φ x := by
  simp [kernelEvolution]

/-- A uniqueness class containing the usual classical heat solutions: joint
continuity on the closed slab, twice continuously differentiable spatial
slices at interior times, and the actual pointwise heat equation there.
No spatial differentiability is imposed on the continuous initial value.
This finite-regularity class matches the existing compact comparison theorem. -/
structure IsHeatSolution (g : ℝ → SmoothRiemannianMetric I M) (s b : ℝ)
    (φ : M → ℝ) (u : ℝ → M → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (Icc s b ×ˢ (univ : Set M))
  spatialC2 : ∀ t ∈ Ioo s b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t)
  equation : ∀ t ∈ Ioo s b, ∀ x,
    HasDerivAt (fun r => u r x) (sliceLaplacian g t (u t) x) t
  initial : ∀ x, u s x = φ x

/-- All conclusions of the first main theorem, for ONE actual kernel.
These fields are outputs to construct, never hypotheses of the existence
theorem. The volume-variation term has sign `-a_s K` in `∂ₛK`.
Only the earlier-variable integral is normalized to one. -/
structure IsEvolvingHeatKernel (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (K : KernelFunction M) : Prop where
  smooth : KernelSmoothOn (I := I) K a b
  positive : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 < K x t y s
  forward : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y,
    HasDerivWithinAt (fun r => K x r y s)
      (sliceLaplacian g t (fun z => K z t y s) x) (Icc s b) t
  adjoint : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y,
    HasDerivWithinAt (fun r => K x t y r)
      (-sliceLaplacian g s (fun z => K x t z s) y -
        volumeRateWithin g a b s y * K x t y s) (Icc a t) s
  integrableEarlier : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x φ,
    Continuous φ → Integrable (fun y => K x t y s * φ y) (sliceVolume g s)
  integrableLater : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y φ,
    Continuous φ → Integrable (fun x => K x t y s * φ x) (sliceVolume g t)
  mass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
    (∫ y, K x t y s ∂sliceVolume g s) = 1
  composition : ∀ s r t, a ≤ s → s < r → r < t → t ≤ b → ∀ x y,
    K x t y s = ∫ z, K x t z r * K z r y s ∂sliceVolume g r
  solvesContinuousData : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
    IsHeatSolution g s b φ (kernelEvolution g K s φ)
  uniqueContinuousData : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
    ∀ u : ℝ → M → ℝ, IsHeatSolution g s b φ u →
      ∀ t ∈ Icc s b, ∀ x, u t x = kernelEvolution g K s φ t x
  smoothPositiveTimeData : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Ioc s b ×ˢ (univ : Set M))
  uniformInitial : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
    TendstoUniformly (fun t x => kernelEvolution g K s φ t x) φ (𝓝[Ioc s b] s)
  smoothInitial : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Icc s b ×ˢ (univ : Set M))
  weakEarlier : ∀ t ∈ Ioc a b, ∀ x, ∀ φ : M → ℝ, Continuous φ →
    Tendsto (fun s => ∫ y, K x t y s * φ y ∂sliceVolume g s)
      (𝓝[Ico a t] t) (𝓝 (φ x))
  weakLater : ∀ s ∈ Ico a b, ∀ y, ∀ φ : M → ℝ, Continuous φ →
    Tendsto (fun t => ∫ x, K x t y s * φ x ∂sliceVolume g t)
      (𝓝[Ioc s b] s) (𝓝 (φ y))

/-- Existence and uniqueness on the genuine kernel domain.
The total-function representation introduces no assertion about off-domain
values, so unrestricted function equality would be an incorrect conclusion.
This definition is a specification, not a proof of existence. -/
def CompactEvolvingHeatKernelConclusion
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) : Prop :=
  ∃ K : KernelFunction M, IsEvolvingHeatKernel g a b K ∧
    ∀ K' : KernelFunction M, IsEvolvingHeatKernel g a b K' →
      EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b)

end RicciFlow.Analysis.Heat.Evolving
