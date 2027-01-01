import IndexTheory.Geometry.RadialHeatGradientTransport
import IndexTheory.Analysis.BundleGaussianResidual

/-! # The exact finite radial two-form heat parametrix residual

The conclusion is local at a fixed center and is the exact residual identity.
Uniform center estimates and a controlled comparison with the true heat kernel
are separate results.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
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

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [metricTangentContinuity (I := I) (M := M)] in
private theorem finite_smooth_radius (g : SmoothRiemannianMetric I M) (p : M) (N : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < r → ∀ k ≤ N,
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
        (fun y => (⟨y, radialHeatCoefficientSection g p k a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (expMap g p v) := by
  have hsingle (n : ℕ) : ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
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
  induction N with
  | zero =>
    obtain ⟨r, hr, h⟩ := hsingle 0
    exact ⟨r, hr, fun a v hv k hk => by simpa only [Nat.le_zero.mp hk] using h a v hv⟩
  | succ N ih =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨s, hs, hh⟩ := hsingle (N + 1)
    refine ⟨min r s, lt_min hr hs, fun a v hv k hk => ?_⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · exact hh a v (lt_of_lt_of_le hv (min_le_right _ _))
    · exact h a v (lt_of_lt_of_le hv (min_le_left _ _)) k (Nat.le_of_lt_succ hk)

/-- For the actual recursive two-form coefficients, the finite Gaussian
parametrix has exactly its last coefficient source as residual. No transport,
eikonal, or coefficient-regularity premise is supplied by the caller. -/
theorem radialHeatCoefficientSection_finite_parametrix_residual
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hEnorm p) (N : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < r → (v : E) ∈ B.hom.source →
      ∀ t > 0,
      let q := expMap g p v
      let A := fun j => radialHeatCoefficientSection g p j a
      let P := bundleGaussianPolynomial (Module.finrank ℝ E) (branchEnergy g B) A N
      deriv (fun s => P s q) t -
        (rawBundleConnLap g (actualCov g) (P t) q -
          actualPotential g q (P t q)) =
        (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g B q / (2 * t))) * t ^ N) •
          (rawBundleConnLap g (actualCov g) (A N) q -
            actualPotential g q (A N q)) := by
  have htransport : ∀ n : ℕ, ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < r → (v : E) ∈ B.hom.source → ∀ k ≤ n,
      (actualCov g) (radialHeatCoefficientSection g p k a) (expMap g p v)
          (gradientFun g (branchEnergy g B) (expMap g p v)) +
        ((k : ℝ) + (laplacian (LeviCivita g) g (branchEnergy g B) (expMap g p v) -
          Module.finrank ℝ E) / 2) • radialHeatCoefficientSection g p k a (expMap g p v) =
        match k with
        | 0 => 0
        | j + 1 => rawBundleConnLap g (actualCov g)
            (radialHeatCoefficientSection g p j a) (expMap g p v) -
          actualPotential g (expMap g p v)
            (radialHeatCoefficientSection g p j a (expMap g p v)) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨r, hr, h⟩ := radialHeatCoefficientSection_gradient_transport g hEnorm p B 0
      refine ⟨r, hr, fun a v hv hB k hk => ?_⟩
      have hk0 := Nat.le_zero.mp hk
      subst k
      exact h a v hv hB
    | succ n ih =>
      obtain ⟨r, hr, h⟩ := ih
      obtain ⟨s, hs, hh⟩ := radialHeatCoefficientSection_gradient_transport g hEnorm p B (n + 1)
      refine ⟨min r s, lt_min hr hs, fun a v hv hB k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact hh a v (lt_of_lt_of_le hv (min_le_right _ _)) hB
      · exact h a v (lt_of_lt_of_le hv (min_le_left _ _)) hB k (Nat.le_of_lt_succ hk)
  obtain ⟨rt, hrt, ht⟩ := htransport N
  obtain ⟨rs, hrs, hs⟩ := finite_smooth_radius g p N
  refine ⟨min rt rs, lt_min hrt hrs, fun a v hv hB t ht0 => ?_⟩
  dsimp only
  have hq : expMap g p v ∈ B.dom := by
    have heq : expMap g p (show TangentSpace I p from v) = B.hom v :=
      (congrFun (expMap_eq_expMapIntrinsic g hEnorm p)
        (show TangentSpace I p from v)).trans (B.hom_eq hB)
    exact heq.symm ▸ B.hom.map_source hB
  have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (branchEnergy g B) (expMap g p v) :=
    ((contMDiffOn_branchEnergy B (expMap g p v) hq).contMDiffAt
      (B.hom.open_target.mem_nhds hq)).of_le (by simp)
  exact bundleGaussianPolynomial_residual_of_transport g (actualCov g)
    (fun q => actualPotential g q) (Module.finrank ℝ E) (branchEnergy g B)
    (fun j => radialHeatCoefficientSection g p j a) N he
    (hs a v (lt_of_lt_of_le hv (min_le_right _ _))) (branchEnergy_eikonal B hq)
    (ht a v (lt_of_lt_of_le hv (min_le_left _ _)) hB) ht0

end IndexTheory
