/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianIntegral
import RicciFlow.Analysis.Heat.Evolving.NormalResidualSupport
import RicciFlow.Analysis.Heat.Evolving.NormalResidualTwoTerm

/-!
# The actual residual operator as two genuine normal Gaussian integrals

The residual is the actual fixed-point heat operator applied to the finite
parametrix. Its integrability and two-term integral identity are derived from
actual coefficient transport, support and smoothness, not stipulated.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual finite residual applied to the earlier input against dg_s. -/
def normalResidualOperator (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M)))
    (ρ : ℝ) (N : ℕ) (s t : ℝ) (φ : M → ℝ) (x : M) : ℝ :=
  ∫ y, coefficientHeatOperator g Q (normalParametrix g ψ D ρ N s) (t, y, x) * φ y
    ∂riemannianVolumeMeasure (I := I) (M := M) (g s)

/-- The actual residual is integrable and equals its principal and annular
normal-coordinate Gaussian integrals, with the literal gap powers h^N and h^-1.
The potential remains inside the actual heat operator exactly once. -/
theorem normalResidual_integrable_and_representation
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))}
    (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J) (V : Set (ℝ × M)) {ρ : ℝ} (hρ : 0 < ρ)
    (N : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (heik : ∀ q ∈ D, (g q.1).inner q.2.2
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2)
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2) =
        4 * (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2)
    (heq0 : ∀ q ∈ D, coefficientTransportOperator g 0 (ψ 0) q = 0)
    (heq : ∀ j < N, ∀ q ∈ D, coefficientTransportOperator g (j + 1) (ψ (j + 1)) q =
      -coefficientHeatOperator g Q (ψ j) q)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    (s : ℝ) (p : ℝ × M) (hs : s < p.1) (hbase : ∀ y : M, (p.1, y) ∈ V)
    {r R : ℝ} (hRr : R < r) (hρR : 2 * ρ ≤ R)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Ψ.source = Metric.ball 0 r)
    (htgt : Ψ.target = riemannianBallOf (g p.1) p.2 r)
    (hY : Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))
    (hd : ∀ v ∈ Metric.ball (0 : E) r, riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖)
    (φ : M → ℝ) (hφ : Continuous φ) :
    Integrable (fun y => coefficientHeatOperator g Q (normalParametrix g ψ D ρ N s)
      (p.1, y, p.2) * φ y) (riemannianVolumeMeasure (I := I) (M := M) (g s)) ∧
    normalResidualOperator g Q ψ D ρ N s p.1 φ p.2 =
      (p.1 - s) ^ N * gaussianSpatialAverage (p.1 - s)
        ((Metric.closedBall (0 : E) R).indicator (fun v => normalCoordinateScalarAmplitude b e g
          (fun _ => normalPrincipalResidualAmplitude g Q ψ D ρ N) s p v *
            φ (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))) +
      (p.1 - s)⁻¹ * gaussianSpatialAverage (p.1 - s)
        ((Metric.closedBall (0 : E) R).indicator (fun v => normalCoordinateScalarAmplitude b e g
          (normalAnnularAmplitude g ψ D ρ N) s p v *
            φ (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))) := by
  let a₀ := normalPrincipalResidualAmplitude g Q ψ D ρ N
  let a₁ := normalAnnularAmplitude g ψ D ρ N s
  let G (y : M) := gaussianPhase (Module.finrank ℝ E) (p.1 - s)
    ((riemannianEDistOf (g p.1) y p.2).toReal ^ 2)
  let F₀ (y : M) := G y * a₀ (p.1, y, p.2) * φ y
  let F₁ (y : M) := G y * a₁ (p.1, y, p.2) * φ y
  have hR : 0 ≤ R := le_trans (by positivity) hρR
  have ha₀ : Continuous (fun y => a₀ (p.1, y, p.2)) :=
    (contMDiffOn_normalCutoff_heatAmplitude g hJ hg hD hDJ V ρ hS hzero Q hQ
      (hψ N le_rfl)).continuousOn.comp_continuous
      (show Continuous (fun y : M => (p.1, y, p.2)) by fun_prop) (fun y => hbase y)
  have ha₁ : Continuous (fun y => a₁ (p.1, y, p.2)) :=
    (contMDiffOn_normalAnnularAmplitude g hJ hg ψ hD hDJ
      V ρ N hS hψ hzero).continuousOn.comp_continuous
      (show Continuous (fun y : M => (s, p.1, y, p.2)) by fun_prop)
        (fun y => hbase y)
  have hz (y : M) (hy : y ∉ riemannianClosedBallOf (g p.1) p.2 R) :
      y ∉ riemannianClosedBallOf (g p.1) p.2 (2 * ρ) :=
    fun h => hy (riemannianClosedBallOf_mono (g p.1) p.2 hρR h)
  have hi₀ := normalGaussian_integrable_and_representation b e g (fun _ => a₀) s p hs hR hRr
    Ψ hsrc htgt hY hd ha₀.continuousOn
    (fun y hy => normalPrincipalResidualAmplitude_eq_zero_of_notMem_closedBall
      g Q ψ hfinite hρ N p.1 p.2 y (hz y hy)) φ hφ
  have hi₁ := normalGaussian_integrable_and_representation b e g
    (normalAnnularAmplitude g ψ D ρ N) s p hs hR hRr Ψ hsrc htgt hY hd ha₁.continuousOn
    (fun y hy => normalAnnularAmplitude_eq_zero_of_notMem_closedBall g ψ hD V hρ
      hS.continuousOn hzero hfinite N s p.1 p.2 y (hbase y) (hz y hy)) φ hφ
  have heq (y : M) : coefficientHeatOperator g Q (normalParametrix g ψ D ρ N s)
      (p.1, y, p.2) * φ y = (p.1 - s) ^ N * F₀ y + (p.1 - s)⁻¹ * F₁ y := by
    rw [normalParametrix_residual_two_terms g Q ψ hD V ρ N hS hψ heik heq0 heq hzero
      (s := s) (q := (p.1, y, p.2)) hs (hbase y)]
    dsimp only [F₀, F₁, G, a₀, a₁, normalPrincipalResidualAmplitude]
    ring
  have hi : Integrable (fun y => (p.1 - s) ^ N * F₀ y + (p.1 - s)⁻¹ * F₁ y)
      (riemannianVolumeMeasure (I := I) (M := M) (g s)) :=
    (hi₀.1.const_mul _).add (hi₁.1.const_mul _)
  refine ⟨hi.congr (Filter.Eventually.of_forall fun y => (heq y).symm), ?_⟩
  unfold normalResidualOperator
  rw [integral_congr_ae (Filter.Eventually.of_forall heq),
    integral_add (hi₀.1.const_mul _) (hi₁.1.const_mul _), integral_const_mul, integral_const_mul]
  rw [hi₀.2.2, hi₁.2.2]

end HeatParametrix
