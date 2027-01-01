import Continuation.SignatureJointHeatTransport.Source
import Continuation.SignatureJointHeatTransport.Transport

/-! The actual successor transport equation with source regularity derived jointly. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

/-- Joint smoothness of the current coefficient and smooth frame action supply all source
regularity needed for the successor transport equation on the full radial segment. -/
theorem bundleHeatCoefficientInCoordinates_transport_of_joint
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : cov.ContMDiffCovariantDerivative ∞)
    {K : ∀ q, V q →L[ℝ] V q}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q))))
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ}
    {T : P → ∀ q, F ≃L[ℝ] V q} {S : Set P} {U : Set E} {D : Set (P × M)}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hleft : ∀ z ∈ S ×ˢ U, Ψ z.1 (Φ z.1 z.2) = z.2)
    (hT : ∀ b : F, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, T z.1 z.2 b⟩ : TotalSpace F V)) D)
    (a : F) (n : ℕ)
    (hcoef : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, bundleHeatCoefficientInCoordinates g cov K
        (Φ z.1) (Ψ z.1) (J z.1) (T z.1) a n z.2⟩ : TotalSpace F V)) D)
    {p : P} (hp : p ∈ S) {v : E} (hv : v ∈ U)
    (hRad : ∀ b : F, MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨Φ p (s • v), T p (Φ p (s • v)) b⟩ : TotalSpace F V)) (Icc (0 : ℝ) 1))
    (hpar : ∀ b : F, ∀ s ∈ Icc (0 : ℝ) 1,
      cov.derivAlongWithin (fun u => Φ p (u • v))
        (fun u => T p (Φ p (u • v)) b) (Icc (0 : ℝ) 1) s = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let C := bundleHeatCoefficientInCoordinates g cov K (Φ p) (Ψ p) (J p) (T p) a
    J p (t • v) • (t • cov.derivAlongWithin (fun s => Φ p (s • v))
        (fun s => C (n + 1) (Φ p (s • v))) (Icc (0 : ℝ) 1) t +
        ((n : ℝ) + 1) • C (n + 1) (Φ p (t • v))) +
      (t * derivWithin (fun s : ℝ => J p (s • v)) (Icc (0 : ℝ) 1) t / 2) •
        C (n + 1) (Φ p (t • v)) =
      J p (t • v) • (rawBundleConnLap g cov (C n) (Φ p (t • v)) -
        K (Φ p (t • v)) (C n (Φ p (t • v)))) := by
  have hw : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => Real.sqrt (J z.1 z.2)) (S ×ˢ U) := by
    intro z hz
    exact (Real.contDiffAt_sqrt (hpos z hz).ne').contMDiffAt.comp_contMDiffWithinAt z
      (hJ z hz)
  have hsource := contMDiffOn_weighted_bundleLaplacian_source g cov hcov hK
    (Φ := Φ) (w := fun p v => Real.sqrt (J p v)) (T := T)
    (σ := fun p => bundleHeatCoefficientInCoordinates g cov K (Φ p) (Ψ p) (J p) (T p) a n)
    hD hΦ hw hΦD hT hcoef
  have hslice := hsource.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun v hv' => (show (p, v) ∈ S ×ˢ U from ⟨hp, hv'⟩))
  have hJp := hJ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun v hv' => (show (p, v) ∈ S ×ˢ U from ⟨hp, hv'⟩))
  exact bundleHeatCoefficientInCoordinates_transport g cov K (Φ p) (Ψ p) (J p) (T p) a n
    hU hstar (fun u hu => hleft (p, u) ⟨hp, hu⟩) (hJp.contDiffOn.of_le (by simp))
    (fun u hu => hpos (p, u) ⟨hp, hu⟩) (hslice.contDiffOn.of_le (by simp)) hv hRad hpar ht

end DifferentialGeometry.Analysis.HeatEquation
