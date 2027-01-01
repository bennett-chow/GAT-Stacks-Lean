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

private theorem weighted_recurrence {A : Type*} [AddCommGroup A] [Module ℝ A]
    (J w t j k : ℝ) (U D B B' S : A) (hw : w ≠ 0) (hJ : J = w * w)
    (hU : U = w⁻¹ • B) (hD : J • D + (j / 2) • U = w • B')
    (hS : t • B' + k • B = w • S) :
    J • (t • D + k • U) + (t * j / 2) • U = J • S := by
  have hJinv : J * w⁻¹ = w := by rw [hJ, mul_assoc, mul_inv_cancel₀ hw, mul_one]
  calc
    _ = t • (J • D + (j / 2) • U) + k • (J • U) := by module
    _ = (t * w) • B' + k • (J • U) := by rw [hD, smul_smul]
    _ = (t * w) • B' + k • (w • B) := by rw [hU, smul_smul J, hJinv]
    _ = w • (t • B' + k • B) := by module
    _ = w • (w • S) := by rw [hS]
    _ = J • S := by rw [smul_smul, ← hJ]

/-- The supplied-coordinate recursion satisfies the radial transport equation
when its frame is parallel, its coordinates invert on the radial domain, and its
actual next-coefficient source is differentiable there. -/
theorem bundleHeatCoefficientInCoordinates_transport
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F) (n : ℕ)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hΨ : ∀ v ∈ U, Ψ (Φ v) = v)
    (hJ : ContDiffOn ℝ 1 J U) (hpos : ∀ v ∈ U, 0 < J v)
    (hsource : ContDiffOn ℝ 1
      (fun v => Real.sqrt (J v) • (T (Φ v)).symm
        (rawBundleConnLap g cov (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a n) (Φ v) -
          K (Φ v) (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a n (Φ v)))) U)
    {v : E} (hv : v ∈ U)
    (hT : ∀ b : F, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨Φ (s • v), T (Φ (s • v)) b⟩ : TotalSpace F V)) (Icc (0 : ℝ) 1))
    (hpar : ∀ b : F, ∀ s ∈ Icc (0 : ℝ) 1,
      cov.derivAlongWithin (fun u => Φ (u • v))
        (fun u => T (Φ (u • v)) b) (Icc (0 : ℝ) 1) s = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    J (t • v) •
      (t • cov.derivAlongWithin (fun s => Φ (s • v))
        (fun s => bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n + 1) (Φ (s • v)))
        (Icc (0 : ℝ) 1) t +
        ((n : ℝ) + 1) • bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n + 1) (Φ (t • v))) +
      (t * derivWithin (fun s : ℝ => J (s • v)) (Icc (0 : ℝ) 1) t / 2) •
        bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n + 1) (Φ (t • v)) =
      J (t • v) •
        (rawBundleConnLap g cov (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a n)
            (Φ (t • v)) -
          K (Φ (t • v)) (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a n (Φ (t • v)))) := by
  let σ := bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a n
  let f : E → F := fun u => Real.sqrt (J u) • (T (Φ u)).symm
    (rawBundleConnLap g cov σ (Φ u) - K (Φ u) (σ (Φ u)))
  let A : ℝ → F := fun s => radialIntegral n f (s • v)
  let w : ℝ := Real.sqrt (J (t • v))
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s • v ∈ U :=
    hstar.smul_mem hv hs.1 hs.2
  have hp := hpos _ (hmem t ht)
  have hw : w ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : J (t • v) = w * w := by simpa only [pow_two] using (Real.sq_sqrt hp.le).symm
  have hAd : DifferentiableAt ℝ (radialIntegral n f) (t • v) :=
    ((contDiffOn_radialIntegral 1 n hU hstar hsource).contDiffAt
      (hU.mem_nhds (hmem t ht))).differentiableAt one_ne_zero
  have hA : DifferentiableAt ℝ A t := by
    simpa only [A, Function.comp_def] using hAd.comp t
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • v) t)
  have hJt : DifferentiableAt ℝ (fun s : ℝ => J (s • v)) t := by
    exact ((hJ.contDiffAt (hU.mem_nhds (hmem t ht))).differentiableAt one_ne_zero).comp t
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • v) t)
  have huniq := uniqueDiffOn_Icc zero_lt_one t ht
  have hAderiv := hA.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  have heuler := smul_deriv_radialIntegral_smul_add n hU hstar hsource.continuousOn v t (hmem t ht)
  have hcoef (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n + 1) (Φ (s • v)) =
        (Real.sqrt (J (s • v)))⁻¹ • T (Φ (s • v)) (A s) := by
    change (Real.sqrt (J (Ψ (Φ (s • v)))))⁻¹ •
      T (Φ (s • v)) (radialIntegral n f (Ψ (Φ (s • v)))) = _
    rw [hΨ _ (hmem s hs)]
  have hsourceT :
      t • T (Φ (t • v)) (derivWithin A (Icc (0 : ℝ) 1) t) +
        ((n : ℝ) + 1) • T (Φ (t • v)) (A t) =
      w • (rawBundleConnLap g cov σ (Φ (t • v)) - K (Φ (t • v)) (σ (Φ (t • v)))) := by
    rw [hAderiv]
    have he := congrArg (fun b => T (Φ (t • v)) b) heuler
    simpa only [map_add, map_smul, f, ContinuousLinearEquiv.apply_symm_apply] using he
  have hweight := cov.derivAlongWithin_parallel_family_inv_sqrt
    (γ := fun s => Φ (s • v)) (T := fun s => (T (Φ (s • v))).toContinuousLinearMap)
    (a := A) (J := fun s => J (s • v))
    (fun b => hT b t ht) (fun b => hpar b t ht) hA.differentiableWithinAt
    hJt.differentiableWithinAt hp huniq
  change J (t • v) •
      cov.derivAlongWithin (fun s => Φ (s • v))
        (fun s => (Real.sqrt (J (s • v)))⁻¹ • T (Φ (s • v)) (A s)) (Icc (0 : ℝ) 1) t +
      (derivWithin (fun s : ℝ => J (s • v)) (Icc (0 : ℝ) 1) t / 2) •
        ((Real.sqrt (J (t • v)))⁻¹ • T (Φ (t • v)) (A t)) =
      w • T (Φ (t • v)) (derivWithin A (Icc (0 : ℝ) 1) t) at hweight
  rw [← cov.derivAlongWithin_congr hcoef (hcoef t ht), ← hcoef t ht] at hweight
  exact weighted_recurrence (J (t • v)) w t
    (derivWithin (fun s : ℝ => J (s • v)) (Icc (0 : ℝ) 1) t) ((n : ℝ) + 1)
    _ _ _ _ _ hw hsq (hcoef t ht) hweight hsourceT

end DifferentialGeometry.Analysis.HeatEquation
