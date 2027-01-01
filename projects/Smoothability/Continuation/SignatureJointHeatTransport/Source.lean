import Continuation.SignatureJointHeatTransport.InverseFrame
import Continuation.SignatureCoefficientAgreement.ParameterLaplacian

/-! Joint smoothness of the actual weighted connection-Laplacian source. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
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

/-- The source of a connection Laplacian minus a smooth potential remains jointly smooth
after taking coordinates in a frame with smooth action and multiplying by a smooth weight. -/
theorem contMDiffOn_weighted_bundleLaplacian_source
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ q, V q →L[ℝ] V q}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q))))
    {Φ : P → E → M} {w : P → E → ℝ} {T : P → ∀ q, F ≃L[ℝ] V q} {σ : P → ∀ q, V q}
    {W : Set (P × E)} {D : Set (P × M)} (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) W)
    (hw : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) W)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) W D)
    (hT : ∀ a : F, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, T z.1 z.2 a⟩ : TotalSpace F V)) D)
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace F V)) D) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞
      (fun z : P × E => w z.1 z.2 • (T z.1 (Φ z.1 z.2)).symm
        (rawBundleConnLap g cov (σ z.1) (Φ z.1 z.2) -
          K (Φ z.1 z.2) (σ z.1 (Φ z.1 z.2)))) W := by
  have hA : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IP.prod I) ∞
      (fun z : P × E => (z.1, Φ z.1 z.2)) W := contMDiffOn_fst.prodMk hΦ
  have hΔ := contMDiffOn_rawBundleConnLap_partial g cov hcov hD (σ := σ) hσ
  have hpot := (hK.comp contMDiff_snd).contMDiffOn.clm_bundle_apply hσ
  have hsource : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, rawBundleConnLap g cov (σ z.1) z.2 - K z.2 (σ z.1 z.2)⟩ :
        TotalSpace F V)) D := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hpot)
  have hback := hsource.equiv_bundle_symm_apply_of_pointwise hT
  exact hw.smul (hback.comp hA hΦD)

end DifferentialGeometry.Geometry.Connection
