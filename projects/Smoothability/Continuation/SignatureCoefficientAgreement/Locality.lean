import Continuation.SignatureLeadingJets.Regularity
import Continuation.DiracLocalOperator.LocalDerivative


/-! # Locality of the connection Laplacian on sections -/
noncomputable section
open Bundle CovariantDerivative Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The connection Laplacian depends only on the local germ of a C² section. -/
theorem rawBundleConnLap_congr_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞) {σ τ : ∀ y, V y} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (hστ : ∀ᶠ y in 𝓝 x, σ y = τ y) :
    rawBundleConnLap g cov σ x = rawBundleConnLap g cov τ x := by
  have hστT : (fun y => (⟨y, σ y⟩ : TotalSpace F V)) =ᶠ[𝓝 x]
      (fun y => (⟨y, τ y⟩ : TotalSpace F V)) := by
    filter_upwards [hστ] with y hy
    exact congrArg (fun v : V y => (⟨y, v⟩ : TotalSpace F V)) hy
  have hτ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% τ) x :=
    hσ.congr_of_eventuallyEq hστT.symm
  have hDσ := hcov.contMDiffAt (m := 1) hσ (by norm_num)
  have hDτ := hcov.contMDiffAt (m := 1) hτ (by norm_num)
  have hDnear : ∀ᶠ y in 𝓝 x, cov σ y = cov τ y := by
    have hσnear := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num))).mono fun _ hy => hy.mdifferentiableAt one_ne_zero
    have hτnear := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hτ.of_le (by norm_num))).mono fun _ hy => hy.mdifferentiableAt one_ne_zero
    filter_upwards [hσnear, hτnear, hστ.eventually_nhds] with y hσy hτy hy
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσy hτy Filter.univ_mem hy
  have hDpoint : cov σ x = cov τ x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hσ.mdifferentiableAt (by norm_num)) (hτ.mdifferentiableAt (by norm_num))
      Filter.univ_mem hστ
  unfold rawBundleConnLap
  apply Finset.sum_congr rfl
  intro i _
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let e := smoothOrthoFrame g x i
  have he : ContMDiff I I.tangent ∞ (T% e) := smoothOrthoFrame_smooth g x i
  have hfirst : cov (covApply cov e σ) x = cov (covApply cov e τ) x := by
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hDσ.mdifferentiableAt one_ne_zero |>.clm_bundle_apply ((he x).mdifferentiableAt (by simp)))
      (hDτ.mdifferentiableAt one_ne_zero |>.clm_bundle_apply ((he x).mdifferentiableAt (by simp)))
      Filter.univ_mem
    filter_upwards [hDnear] with y hy
    rw [hy]
  change cov (covApply cov e σ) x (e x) - cov σ x (LeviCivita g e x (e x)) = _
  rw [hfirst, hDpoint]

end DifferentialGeometry.Geometry.Connection
