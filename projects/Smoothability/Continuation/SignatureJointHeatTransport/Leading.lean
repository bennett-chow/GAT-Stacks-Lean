import Continuation.SignatureCoefficientAgreement.Coordinates
import Continuation.DiracRadialIntegral.All
import Continuation.DiracParallelInput.WeightedParallel
import Mathlib.Tactic.Module

/-! # The radial transport equation in a supplied parallel coordinate frame -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : CompleteSpace F := FiniteDimensional.complete ℝ F
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The actual zeroth coefficient satisfies the radial transport equation in any supplied
parallel frame with positive differentiable density and genuine inverse coordinates.
There is no division by time, so the center and both endpoints are included. -/
theorem bundleHeatCoefficientInCoordinates_zero_transport
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hΨ : ∀ v ∈ U, Ψ (Φ v) = v)
    (hJ : ContDiffOn ℝ 1 J U) (hpos : ∀ v ∈ U, 0 < J v)
    {v : E} (hv : v ∈ U)
    (hT : ∀ b : F, MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨Φ (s • v), T (Φ (s • v)) b⟩ : TotalSpace F V)) (Icc (0 : ℝ) 1))
    (hpar : ∀ b : F, ∀ s ∈ Icc (0 : ℝ) 1,
      cov.derivAlongWithin (fun u => Φ (u • v))
        (fun u => T (Φ (u • v)) b) (Icc (0 : ℝ) 1) s = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    J (t • v) • cov.derivAlongWithin (fun s => Φ (s • v))
        (fun s => bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 0 (Φ (s • v)))
        (Icc (0 : ℝ) 1) t +
      (derivWithin (fun s : ℝ => J (s • v)) (Icc (0 : ℝ) 1) t / 2) •
        bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 0 (Φ (t • v)) = 0 := by
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s • v ∈ U :=
    hstar.smul_mem hv hs.1 hs.2
  have hJt : DifferentiableAt ℝ (fun s : ℝ => J (s • v)) t :=
    ((hJ.contDiffAt (hU.mem_nhds (hmem t ht))).differentiableAt one_ne_zero).comp t
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • v) t)
  have hcoef (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 0 (Φ (s • v)) =
        (Real.sqrt (J (s • v)))⁻¹ • T (Φ (s • v)) a := by
    change (Real.sqrt (J (Ψ (Φ (s • v)))))⁻¹ • T (Φ (s • v)) a = _
    rw [hΨ _ (hmem s hs)]
  have hweight := cov.derivAlongWithin_parallel_family_inv_sqrt
    (γ := fun s => Φ (s • v)) (T := fun s => (T (Φ (s • v))).toContinuousLinearMap)
    (a := fun _ => a) (J := fun s => J (s • v))
    (fun b => hT b t ht) (fun b => hpar b t ht) (differentiableWithinAt_const a)
    hJt.differentiableWithinAt (hpos _ (hmem t ht)) (uniqueDiffOn_Icc zero_lt_one t ht)
  simp only [derivWithin_fun_const, Pi.zero_apply, ContinuousLinearEquiv.coe_coe,
    map_zero, smul_zero] at hweight
  rw [← cov.derivAlongWithin_congr hcoef (hcoef t ht), ← hcoef t ht] at hweight
  exact hweight

end DifferentialGeometry.Analysis.HeatEquation
