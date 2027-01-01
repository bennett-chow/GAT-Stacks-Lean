import IndexTheory.SpinCIndex.ComplexChartConnection
import IndexTheory.SpinCIndex.ComplexConnectionField
import IndexTheory.SpinCIndex.PulledTangentField

/-! Compare the actual pulled one-form with the actual target-chart column
field. Changing tangent directions uses the differential of this SAME chart. -/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)
private local instance : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
variable (cov : CovariantDerivative I F V)
  (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)
  (q : ∀ y, V y ≃ₗᵢ[ℂ] F)
  (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
  (hq : ∀ z ∈ Φ.source, ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
    (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) (Φ z))
  (hqi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
    (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V))
      (Φ.target ×ˢ univ))

/-- The actual pulled coefficient equals the target coefficient on the SAME
chart differential, independently of the proof used to package complex linearity. -/
theorem complexPulledColumnConnectionFormOn_eq_chartColumn
    {z : E} (hz : z ∈ Φ.source) (v : E) :
    complexPulledColumnConnectionFormOn cov hcomplex q Φ Φ.source hq z v =
      complexChartColumnConnectionForm cov Φ q hqi hcomplex (Φ z)
        (mfderiv 𝓘(ℝ, E) I Φ z
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm v)) := by
  apply ContinuousLinearMap.ext
  intro ξ
  rw [complexPulledColumnConnectionFormOn_eq_cov cov hcomplex q Φ Φ.source hq hz]
  have he := complexChartColumnConnectionForm_restrictScalars cov Φ q hqi hcomplex
    (Φ.map_source hz) (mfderiv 𝓘(ℝ, E) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm v))
  have heval := congrArg (fun T : F →L[ℝ] F => T ξ) he
  rw [columnConnectionForm_apply cov (realUnitaryCoframe q) (hq z hz)] at heval
  exact heval.symm

/-- Evaluating the actual pulled form on a changing pulled tangent direction
returns the SAME target coefficient on the original tangent field. -/
theorem complexPulledColumnConnectionFormOn_pulledTangentDirection
    (X : ∀ y : M, TangentSpace I y) {z : E} (hz : z ∈ Φ.source) :
    complexPulledColumnConnectionFormOn cov hcomplex q Φ Φ.source hq z
      (pulledTangentDirection Φ X z) =
        complexChartColumnConnectionForm cov Φ q hqi hcomplex (Φ z) (X (Φ z)) := by
  rw [complexPulledColumnConnectionFormOn_eq_chartColumn cov hcomplex q Φ hq hqi hz,
    mfderiv_pulledTangentDirection Φ X hz]

/-- Vanishing of a linear trace on every pulled tangent input gives vanishing
on every actual target tangent input. This uses surjectivity of the SAME chart
 differential, without requiring a coordinate extension of the tangent input. -/
theorem trace_chartColumn_eq_zero_of_pulled
    (τ : (F →L[ℂ] F) →L[ℝ] ℝ)
    (htrace : ∀ z ∈ Φ.source, ∀ v,
      τ (complexPulledColumnConnectionFormOn cov hcomplex q Φ Φ.source hq z v) = 0)
    {y : M} (hy : y ∈ Φ.target) (X : TangentSpace I y) :
    τ (complexChartColumnConnectionForm cov Φ q hqi hcomplex y X) = 0 := by
  have hΦ : Φ.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ, E) I :=
    ⟨Φ.mdifferentiableOn (by simp), Φ.symm.mdifferentiableOn (by simp)⟩
  let z : E := Φ.symm y
  have hz : z ∈ Φ.source := Φ.map_target hy
  have hyz : Φ z = y := Φ.right_inv hy
  obtain ⟨v, hv⟩ := hΦ.mfderiv_surjective hz X
  change (mfderiv 𝓘(ℝ, E) I Φ z) v = X at hv
  have ht := htrace z hz (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z v)
  have he := complexPulledColumnConnectionFormOn_eq_chartColumn cov hcomplex q Φ hq hqi
    hz (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z v)
  rw [he, ContinuousLinearEquiv.symm_apply_apply, hv, hyz] at ht
  exact ht

end IndexTheory.SpinCIndex
