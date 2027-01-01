import IndexTheory.Index.GeometricKernelBound4
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.RealScalarSystem4
open Filter Set DifferentialGeometry
open GeometricKernelBound4 GeometricKernelSquare4
open CoordinateCometricBounds4 ChartCoefficients4
open scoped ContDiff Topology BigOperators Manifold NNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
private local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))

/-- Real orthonormal coordinates of the literal positive chiral model, with
its original inherited norm. The existing real rank theorem fixes four entries. -/
def positiveRealCoordinates : positiveSpinors ≃ₗᵢ[ℝ] E4 :=
  ((stdOrthonormalBasis ℝ positiveSpinors).reindex (finCongr finrank_real_positiveSpinors)).repr

/-- Real orthonormal coordinates of the literal negative chiral model, with
its original inherited norm. No new spinor norm or scalar action is introduced. -/
def negativeRealCoordinates : negativeSpinors ≃ₗᵢ[ℝ] E4 :=
  ((stdOrthonormalBasis ℝ negativeSpinors).reindex (finCongr finrank_real_negativeSpinors)).repr

theorem coordinateDomain_finrank : Module.finrank ℝ EuStd = 4 := by simp

section Transport
variable {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]

/-- Exact first-derivative transport through an actual real linear isometry. -/
theorem first_derivative_transport (e : F ≃ₗᵢ[ℝ] G) (w : E → F) (x v : E) :
    fderiv ℝ (e ∘ w) x v = e (fderiv ℝ w x v) := by
  rw [e.comp_fderiv]
  rfl

/-- The ordered second derivatives use the same inner/outer directions. -/
theorem second_derivative_transport (e : F ≃ₗᵢ[ℝ] G) (w : E → F) (x v₁ v₂ : E) :
    fderiv ℝ (fun z => fderiv ℝ (e ∘ w) z v₂) x v₁ =
      e (fderiv ℝ (fun z => fderiv ℝ w z v₂) x v₁) := by
  have hh : (fun z => fderiv ℝ (e ∘ w) z v₂) = e ∘ (fun z => fderiv ℝ w z v₂) := by
    funext z
    exact first_derivative_transport e w z v₂
  rw [hh]
  exact first_derivative_transport e _ x v₁

theorem norm_first_derivative_transport (e : F ≃ₗᵢ[ℝ] G) (w : E → F) (x : E) :
    ‖fderiv ℝ (e ∘ w) x‖ = ‖fderiv ℝ w x‖ := by
  rw [e.comp_fderiv]
  exact e.toLinearIsometry.norm_toContinuousLinearMap_comp

/-- Scalar principal coefficients commute with the SAME real isometry, and
therefore preserve the exact Hessian norm. -/
theorem norm_scalar_hessian_transport (e : F ≃ₗᵢ[ℝ] G) (w : E → F)
    (a : ι → ι → ℝ) (v : ι → E) (x : E) :
    ‖∑ i, ∑ j, a i j • fderiv ℝ (fun z => fderiv ℝ (e ∘ w) z (v j)) x (v i)‖ =
      ‖∑ i, ∑ j, a i j • fderiv ℝ (fun z => fderiv ℝ w z (v j)) x (v i)‖ := by
  simp only [second_derivative_transport, ← map_smul, ← map_sum, e.norm_map]

/-- A proved scalar-principal system bound transports without changing its
constant. This is algebraic transport, not a unique-continuation assertion. -/
theorem transport_system_bound (e : F ≃ₗᵢ[ℝ] G) (w : E → F)
    (a : ι → ι → ℝ) (v : ι → E) (x : E) (k : ℝ)
    (h : ‖∑ i, ∑ j, a i j • fderiv ℝ (fun z => fderiv ℝ w z (v j)) x (v i)‖ ≤
      k * (‖fderiv ℝ w x‖ + ‖w x‖)) :
    ‖∑ i, ∑ j, a i j • fderiv ℝ (fun z => fderiv ℝ (e ∘ w) z (v j)) x (v i)‖ ≤
      k * (‖fderiv ℝ (e ∘ w) x‖ + ‖(e ∘ w) x‖) := by
  rw [norm_scalar_hessian_transport, norm_first_derivative_transport]
  simpa only [Function.comp_apply, e.norm_map] using h
end Transport

/-- A finite smooth family has uniformly bounded derivatives through order
three on a compact ball, with Lipschitz original and second-derivative fields.
No coefficient bound or Lipschitz property is an input. -/
theorem finite_smooth_closedBall_control
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Fintype ι]
    (f : ι → E → ℝ) (x : E) (r : ℝ)
    (hf : ∀ i, ∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ ∞ (f i) y) :
    ∃ L : ℝ≥0,
      (∀ i, ∀ n : Fin 4, ∀ y ∈ Metric.closedBall x r, ‖iteratedFDeriv ℝ n.val (f i) y‖ ≤ L) ∧
      (∀ i, LipschitzOnWith L (f i) (Metric.closedBall x r)) ∧
      (∀ i, LipschitzOnWith L (iteratedFDeriv ℝ 2 (f i)) (Metric.closedBall x r)) := by
  let D := fun y (p : ι × Fin 4) => ‖iteratedFDeriv ℝ p.2.val (f p.1) y‖
  have hD : ContinuousOn D (Metric.closedBall x r) := by
    apply continuousOn_pi.mpr
    intro p y hy
    exact ((hf p.1 y hy).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hD
  let L : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  have hb : ∀ i, ∀ n : Fin 4, ∀ y ∈ Metric.closedBall x r,
      ‖iteratedFDeriv ℝ n.val (f i) y‖ ≤ L := by
    intro i n y hy
    change ‖iteratedFDeriv ℝ n.val (f i) y‖ ≤ max B 0
    have hh := (norm_le_pi_norm (D y) (i,n)).trans ((hB y hy).trans (le_max_left B 0))
    simpa only [D,norm_norm] using hh
  refine ⟨L,hb,?_,?_⟩
  · intro i
    apply (convex_closedBall x r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (hf i y hy).differentiableAt (by simp))
    intro y hy
    change ‖fderiv ℝ (f i) y‖ ≤ (L : ℝ)
    simpa only [norm_iteratedFDeriv_one] using hb i ⟨1,by decide⟩ y hy
  · intro i
    apply (convex_closedBall x r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => ((hf i y hy).iteratedFDeriv_right (m := 1) (by simp)).differentiableAt (by simp))
    intro y hy
    change ‖fderiv ℝ (iteratedFDeriv ℝ 2 (f i)) y‖ ≤ (L : ℝ)
    rw [norm_fderiv_iteratedFDeriv]
    exact hb i ⟨3,by decide⟩ y hy

section ActualGram
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)

/-- The actual coordinate Gram is smooth and symmetric, with one finite bound
for all derivatives through order three and Lipschitz second derivatives on
any compact coordinate ball contained in the genuine overlap. -/
theorem actual_gram_control (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b : M) (x : EuStd) (r : ℝ)
    (hΩ : Metric.closedBall x r ⊆ chartCoefficientDomain (C := C) a b) :
    (∀ i j, ContDiffOn ℝ ∞ (fun y => coordinateGram (C := C) g q a b y i j)
      (chartCoefficientDomain (C := C) a b)) ∧
    (∀ y i j, coordinateGram (C := C) g q a b y i j = coordinateGram (C := C) g q a b y j i) ∧
    ∃ L : ℝ≥0,
      (∀ i j, ∀ n : Fin 4, ∀ y ∈ Metric.closedBall x r,
        ‖iteratedFDeriv ℝ n.val (fun z => coordinateGram (C := C) g q a b z i j) y‖ ≤ L) ∧
      (∀ i j, LipschitzOnWith L (fun z => coordinateGram (C := C) g q a b z i j)
        (Metric.closedBall x r)) ∧
      (∀ i j, LipschitzOnWith L
        (iteratedFDeriv ℝ 2 (fun z => coordinateGram (C := C) g q a b z i j))
        (Metric.closedBall x r)) := by
  refine ⟨fun i j y hy => (contDiffAt_coordinateGram g q A R a b hy i j).contDiffWithinAt,
    fun y i j => coordinateGram_symmetric g q a b y i j,?_⟩
  obtain ⟨L,h0,h1,h2⟩ := finite_smooth_closedBall_control
    (fun p : Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4) =>
      fun y => coordinateGram (C := C) g q a b y p.1 p.2) x r
    (fun p y hy => contDiffAt_coordinateGram g q A R a b (hΩ hy) p.1 p.2)
  exact ⟨L,fun i j => h0 (i,j),fun i j => h1 (i,j),fun i j => h2 (i,j)⟩
end ActualGram
end IndexTheory.Index.Spin4.RealScalarSystem4
#lint- only unusedArguments simpNF synTaut
