import IndexTheory.Connection.RadialGradientDerivative
import IndexTheory.Geometry.RadialHeatCoefficient
import IndexTheory.Geometry.RadialHeatTransport
import DifferentialGeometry.Geometry.Comparison.Volume.NormalJacobianTransport

/-! # Gradient transport for the actual radial heat coefficients -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private instance tangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private instance tangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)
private instance tangentSmoothVectorBundle : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)
private abbrev actualCov (g : SmoothRiemannianMetric I M) := (LeviCivita g).alternating 2
private abbrev actualPotential (g : SmoothRiemannianMetric I M) := metricTwoFormCurvaturePotential g
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev metricTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [metricTangentContinuity (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private theorem radial_derivative_one
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hEnorm p) {v : TangentSpace I p}
    (hv : tangentSpaceModelContinuousLinearEquiv (I := I) p v ∈ B.hom.source)
    {σ : ∀ y, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (expMap g p v)) :
    (actualCov g).derivAlongWithin
      (fun s => expMap g p (s • v)) (fun s => σ (expMap g p (s • v)))
      (Icc (0 : ℝ) 1) 1 =
      (actualCov g) σ (expMap g p v)
        (gradientFun g (branchEnergy g B) (expMap g p v)) := by
  have hc : (fun s : ℝ => expMap g p (s • v)) = intrinsicGeodesic g hEnorm p v := by
    funext s
    erw [congrFun (expMap_eq_expMapIntrinsic g hEnorm p) (s • v),
      expMapIntrinsic_def, intrinsicGeodesic_smul]
  have hp : expMap g p v = intrinsicGeodesic g hEnorm p v 1 := by
    simpa only [one_smul] using congrFun hc 1
  have hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (intrinsicGeodesic g hEnorm p v 1) := by rw [← hp]; exact hσ
  have h := derivAlongWithin_intrinsicGeodesic_one B (actualCov g)
    hv hs
  rw [← hc] at h
  ext w
  have hh := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ => A w) h
  let f : M → ℝ := fun y => ((actualCov g) σ y
    (gradientFun g (branchEnergy g B) y)) (fun i => (show TangentSpace I y from w i))
  change _ = f ((fun s : ℝ => expMap g p (s • v)) 1) at hh
  have heq : ((fun s : ℝ => expMap g p (s • v)) 1) = expMap g p v := by simp only [one_smul]
  exact hh.trans (congrArg f heq)


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [metricTangentContinuity (I := I) (M := M)] in
private theorem smooth_radius (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < r →
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
        (fun y => (⟨y, radialHeatCoefficientSection g p n a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (expMap g p v) := by
  obtain ⟨U, hU, hpU, _, hs⟩ := radialHeatCoefficientSection_contMDiffOn g p n
  have he := (expMap_contMDiffAt_infty_of_norm_lt_radius g p
    (show ‖(0 : E)‖ < expMapC2Radius g p by simpa only [norm_zero] using expMapC2Radius_pos g p)).continuousAt
  have hpre : (fun v : E => expMap g p (show TangentSpace I p from v)) ⁻¹' U ∈ 𝓝 (0 : E) :=
    he.preimage_mem_nhds (by erw [expMap_zero]; exact hU.mem_nhds hpU)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r, hr, fun a v hv => ?_⟩
  exact ((hs a).contMDiffAt (hU.mem_nhds (hsub (by simpa only [Metric.mem_ball, dist_zero_right] using hv)))).of_le (by simp)

/-- Each actual finite coefficient satisfies covariant gradient transport on a
positive normal-coordinate ball. The ball is independent of the initial form;
branch membership is kept explicit, and regularity is derived from the recursion. -/
theorem radialHeatCoefficientSection_gradient_transport
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hEnorm p) (n : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < r → (v : E) ∈ B.hom.source →
      (actualCov g) (radialHeatCoefficientSection g p n a) (expMap g p v)
          (gradientFun g (branchEnergy g B) (expMap g p v)) +
        ((n : ℝ) + (laplacian (LeviCivita g) g (branchEnergy g B) (expMap g p v) -
          Module.finrank ℝ E) / 2) • radialHeatCoefficientSection g p n a (expMap g p v) =
        match n with
        | 0 => 0
        | j + 1 => rawBundleConnLap g (actualCov g)
            (radialHeatCoefficientSection g p j a) (expMap g p v) -
          actualPotential g (expMap g p v)
            (radialHeatCoefficientSection g p j a (expMap g p v)) := by
  obtain ⟨rs, hrs, hs⟩ := smooth_radius g p n
  have hrec : ∃ rr > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < rr →
      normalJacobian g p (v : E) •
        ((show TangentSpace I (expMap g p v) [⋀^Fin 2]→L[ℝ] ℝ from
          (actualCov g).derivAlongWithin
            (fun s => expMap g p (s • v))
            (fun s => radialHeatCoefficientSection g p n a (expMap g p (s • v)))
            (Icc (0 : ℝ) 1) 1) +
          (n : ℝ) • radialHeatCoefficientSection g p n a (expMap g p v)) +
        (derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E))) (Icc (0 : ℝ) 1) 1 / 2) •
          radialHeatCoefficientSection g p n a (expMap g p v) =
        normalJacobian g p (v : E) •
          (match n with
          | 0 => 0
          | j + 1 => rawBundleConnLap g (actualCov g)
              (radialHeatCoefficientSection g p j a) (expMap g p v) -
            actualPotential g (expMap g p v)
              (radialHeatCoefficientSection g p j a (expMap g p v))) := by
    cases n with
    | zero =>
      refine ⟨radialRadius g p, radialRadius_pos g p, fun a v hv => ?_⟩
      have hh := radialHeatLeadingSection_transport g p hv a (t := 1) ⟨by norm_num, le_rfl⟩
      erw [one_smul] at hh
      simp only [radialHeatCoefficientSection_zero, Nat.cast_zero]
      ext w
      have hh' := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ => A w) hh
      change normalJacobian g p v *
        (((actualCov g).derivAlongWithin (fun s => expMap g p (s • v))
          (fun s => radialHeatLeadingSection g p a (expMap g p (s • v)))
          (Icc (0 : ℝ) 1) 1) w) +
        (derivWithin (fun s : ℝ => normalJacobian g p (s • v)) (Icc (0 : ℝ) 1) 1 / 2) *
          radialHeatLeadingSection g p a (expMap g p v) w = 0 at hh'
      change normalJacobian g p v *
        ((((actualCov g).derivAlongWithin (fun s => expMap g p (s • v))
          (fun s => radialHeatLeadingSection g p a (expMap g p (s • v)))
          (Icc (0 : ℝ) 1) 1) w) + 0 * radialHeatLeadingSection g p a (expMap g p v) w) +
        (derivWithin (fun s : ℝ => normalJacobian g p (s • v)) (Icc (0 : ℝ) 1) 1 / 2) *
          radialHeatLeadingSection g p a (expMap g p v) w = normalJacobian g p v * 0
      simpa only [zero_mul, mul_zero, add_zero] using hh'

    | succ n =>
      obtain ⟨rr, hrr, h⟩ := radialHeatCoefficientSection_transport g p n
      refine ⟨rr, hrr, fun a v hv => ?_⟩
      have hh := h a v hv 1 ⟨by norm_num, le_rfl⟩
      erw [one_smul, one_smul, one_mul] at hh
      simp only [Nat.cast_add, Nat.cast_one]
      convert hh using 1
      rfl
  obtain ⟨rr, hrr, hrec⟩ := hrec
  refine ⟨min rs (min rr (expMapC2Radius g p)),
    lt_min hrs (lt_min hrr (expMapC2Radius_pos g p)), fun a v hv hB => ?_⟩
  have hvS := lt_of_lt_of_le hv (min_le_left _ _)
  have hvR := lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_left _ _))
  have hvE := lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_right _ _))
  have hd := radial_derivative_one g hEnorm p B (by change v ∈ B.hom.source; exact hB) ((hs a v hvS).mdifferentiableAt (by norm_num))
  have hj := (hasDerivAt_normalJacobian_radial_one B hvE hB).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩)
  have hexp := congrFun (expMap_eq_expMapIntrinsic g hEnorm p) (v : E)
  rw [← hexp] at hj
  have hw := hrec a v hvR
  dsimp only at hw
  erw [hd, hj] at hw
  have hJ := (normalJacobian_pos g p (mem_expMapDiffeo_source_of_norm_lt_radius g p hvE)).ne'
  apply (smul_right_injective (TangentSpace I (expMap g p v) [⋀^Fin 2]→L[ℝ] ℝ) hJ)
  cases n <;> convert hw using 1 <;> module

end IndexTheory
