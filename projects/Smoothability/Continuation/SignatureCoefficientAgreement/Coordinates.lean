import Continuation.SignatureCoefficientAgreement.ParameterLaplacian
import Continuation.DiracRadialIntegral.ManifoldRadial


/-! # Bundle heat-coefficient recursion in a supplied coordinate frame -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- Radial coefficient recursion for the actual connection Laplacian minus a
bundle potential, expressed using supplied coordinates, density and transport.
Geometric heat-kernel applications must separately identify these supplied maps
with the normal chart, volume density and parallel transport. -/
def bundleHeatCoefficientInCoordinates
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F) : ℕ → ∀ q, V q
  | 0, q => (Real.sqrt (J (Ψ q)))⁻¹ • T q a
  | k + 1, q => (Real.sqrt (J (Ψ q)))⁻¹ • T q
      (radialIntegral k (fun v => Real.sqrt (J v) • (T (Φ v)).symm
        (rawBundleConnLap g cov
          (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a k) (Φ v) -
         K (Φ v) (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a k (Φ v)))) (Ψ q))

variable [T2Space M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold IP 1 P := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- Every finite coefficient in the supplied-frame recursion is jointly smooth,
on the same domain, in all parameters and the output point. The initial vector
may itself vary smoothly with the parameters. -/
theorem contMDiffOn_bundleHeatCoefficientInCoordinates_partial
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ q, V q →L[ℝ] V q}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q))))
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ}
    {T : P → ∀ q, F ≃L[ℝ] V q} {a : P → F}
    {S : Set P} {U : Set E} {D : Set (P × M)}
    (hS : IsOpen S) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (hT : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun z => (⟨z.2, (T z.1 z.2).toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun q => F →L[ℝ] V q))) D)
    (hTi : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun z => (⟨z.2, (T z.1 z.2).symm.toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] F))) D)
    (ha : ContMDiffOn IP 𝓘(ℝ, F) ∞ a S) (k : ℕ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, bundleHeatCoefficientInCoordinates g cov K
        (Φ z.1) (Ψ z.1) (J z.1) (T z.1) (a z.1) k z.2⟩ : TotalSpace F V)) D := by
  have hsqrt : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => Real.sqrt (J z.1 z.2)) (S ×ˢ U) := by
    intro z hz
    exact (Real.contDiffAt_sqrt (hJpos z hz).ne').contMDiffAt.comp_contMDiffWithinAt z
      (hJ z hz)
  have hB : ContMDiffOn (IP.prod I) (IP.prod 𝓘(ℝ, E)) ∞
      (fun z : P × M => (z.1, Ψ z.1 z.2)) D := contMDiffOn_fst.prodMk hΨ
  have hinv : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => (Real.sqrt (J z.1 (Ψ z.1 z.2)))⁻¹) D :=
    (hsqrt.inv₀ (fun z hz => (Real.sqrt_pos.mpr (hJpos z hz)).ne')).comp hB hΨU
  have hA : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IP.prod I) ∞
      (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) := contMDiffOn_fst.prodMk hΦ
  induction k with
  | zero =>
    have haD : ContMDiffOn (IP.prod I) 𝓘(ℝ, F) ∞
        (fun z : P × M => a z.1) D :=
      ha.comp contMDiffOn_fst (fun z hz => (hΨU hz).1)
    have hav : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
        (fun z : P × M => (⟨z.2, a z.1⟩ : TotalSpace F (Trivial M F))) D :=
      by
        intro z hz
        exact contMDiffWithinAt_totalSpace.mpr ⟨contMDiffWithinAt_snd, by simpa using haD z hz⟩
    exact hinv.smul_totalSpace (hT.clm_bundle_apply hav)
  | succ k ih =>
    let σ := fun p => bundleHeatCoefficientInCoordinates g cov K (Φ p) (Ψ p) (J p) (T p) (a p) k
    have hΔ := contMDiffOn_rawBundleConnLap_partial g cov hcov hD (σ := σ) ih
    have hpot := (hK.comp contMDiff_snd).contMDiffOn.clm_bundle_apply ih
    have hsource : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
        (fun z => (⟨z.2, rawBundleConnLap g cov (σ z.1) z.2 - K z.2 (σ z.1 z.2)⟩ :
          TotalSpace F V)) D := by
      simpa only [neg_one_smul, sub_eq_add_neg] using
        hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hpot)
    have hback : ContMDiffOn (IP.prod I) 𝓘(ℝ, F) ∞
        (fun z => (T z.1 z.2).symm
          (rawBundleConnLap g cov (σ z.1) z.2 - K z.2 (σ z.1 z.2))) D := by
      have h := hTi.clm_bundle_apply (F₂ := F) (E₂ := Trivial M F) hsource
      intro z hz
      simpa using (contMDiffWithinAt_totalSpace.mp (h z hz)).2
    have hin : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞
        (fun z : P × E => Real.sqrt (J z.1 z.2) • (T z.1 (Φ z.1 z.2)).symm
          (rawBundleConnLap g cov (σ z.1) (Φ z.1 z.2) -
            K (Φ z.1 z.2) (σ z.1 (Φ z.1 z.2)))) (S ×ˢ U) :=
      hsqrt.smul (hback.comp hA hΦD)
    have hrad := contMDiffOn_radialIntegral_joint (IP := IP) (⊤ : ℕ∞) k (hS.prod hU)
      (fun z hz r hr => ⟨hz.1, hstar.smul_mem hz.2 hr.1 hr.2⟩)
      (f := fun p v => Real.sqrt (J p v) • (T p (Φ p v)).symm
        (rawBundleConnLap g cov (σ p) (Φ p v) - K (Φ p v) (σ p (Φ p v)))) hin
    have hradD := hrad.comp hB hΨU
    have hradV : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
        (fun z : P × M => (⟨z.2, radialIntegral k (fun v => Real.sqrt (J z.1 v) •
          (T z.1 (Φ z.1 v)).symm (rawBundleConnLap g cov (σ z.1) (Φ z.1 v) -
            K (Φ z.1 v) (σ z.1 (Φ z.1 v)))) (Ψ z.1 z.2)⟩ :
              TotalSpace F (Trivial M F))) D :=
      by
        intro z hz
        exact contMDiffWithinAt_totalSpace.mpr
          ⟨contMDiffWithinAt_snd, by
            apply (hradD z hz).congr
            · intro q hq
              rfl
            · rfl⟩
    exact hinv.smul_totalSpace (hT.clm_bundle_apply hradV)

end DifferentialGeometry.Analysis.HeatEquation
