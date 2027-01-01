import Continuation.SignatureFiniteParametrix.GradientTransport
import Continuation.DiracGaussianResidual.Residual

/-! Exact finite Gaussian residual for the original radial two-form coefficients. -/
noncomputable section
open DifferentialGeometry.Analysis.HeatEquation
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Variation
open TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem phase_inner (g : SmoothRiemannianMetric I M) (p : M)
    (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∀ q ∈ riemannianExp I M p '' U,
      inner ℝ (mgradient I (normalPhase p U) q) (mgradient I (normalPhase p U) q) =
        2 * normalPhase p U q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU q hq
  rw [real_inner_self_eq_norm_sq]
  exact norm_mgradient_normalPhase_sq hU hq

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private abbrev actualCov (g : SmoothRiemannianMetric I M) := (LeviCivita g).alternating 2
private abbrev actualPotential (g : SmoothRiemannianMetric I M) := metricTwoFormCurvaturePotential g

private theorem finite_smooth_radius (g : SmoothRiemannianMetric I M) (p : M) (N : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < r → ∀ k ≤ N,
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
        (fun y => (⟨y, radialHeatCoefficientSection g p k a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (expMap g p v) := by
  have hsingle (n : ℕ) : ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < r →
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
        (fun y => (⟨y, radialHeatCoefficientSection g p n a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (expMap g p v) := by
    obtain ⟨U, hU, hpU, _, hs⟩ := radialHeatCoefficientSection_contMDiffOn g p n
    have he := (expMap_contMDiffAt_infty_of_norm_lt_radius g p
      (show ‖(0 : E)‖ < expMapC2Radius g p by
        simpa only [norm_zero] using expMapC2Radius_pos g p)).continuousAt
    have hpre : (fun v : E => expMap g p (show TangentSpace I p from v)) ⁻¹' U ∈ 𝓝 (0 : E) :=
      he.preimage_mem_nhds (by erw [expMap_zero]; exact hU.mem_nhds hpU)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨r, hr, fun a v hv => ?_⟩
    exact ((hs a).contMDiffAt (hU.mem_nhds
      (hsub (by simpa only [Metric.mem_ball, dist_zero_right] using hv)))).of_le (by simp)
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
    (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) (N : ℕ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U →
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < r →
      ∀ t > 0,
      let q := expMap g p v
      let A := fun j => radialHeatCoefficientSection g p j a
      let P := bundleGaussianPolynomial (Module.finrank ℝ E) (normalPhase p U) A N
      deriv (fun s => P s q) t -
        (rawBundleConnLap g (actualCov g) (P t) q -
          actualPotential g q (P t q)) =
        (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-normalPhase p U q / (2 * t))) * t ^ N) •
          (rawBundleConnLap g (actualCov g) (A N) q -
            actualPotential g q (A N q)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
  have htransport : ∀ n : ℕ, ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖(v : E)‖ < r → ∀ k ≤ n,
      (actualCov g) (radialHeatCoefficientSection g p k a) (expMap g p v)
          (mgradient I (normalPhase p U) (expMap g p v)) +
        ((k : ℝ) + (laplaceBeltrami I (normalPhase p U) (expMap g p v) -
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
      obtain ⟨r, hr, h⟩ := radialHeatCoefficientSection_gradient_transport g p U 0 hU
      refine ⟨r, hr, fun a v hv k hk => ?_⟩
      have hk0 := Nat.le_zero.mp hk
      subst k
      exact h a v hv
    | succ n ih =>
      obtain ⟨r, hr, h⟩ := ih
      obtain ⟨s, hs, hh⟩ := radialHeatCoefficientSection_gradient_transport g p U (n + 1) hU
      refine ⟨min r s, lt_min hr hs, fun a v hv k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact hh a v (lt_of_lt_of_le hv (min_le_right _ _))
      · exact h a v (lt_of_lt_of_le hv (min_le_left _ _)) k (Nat.le_of_lt_succ hk)
  obtain ⟨rt, hrt, ht⟩ := htransport N
  obtain ⟨rs, hrs, hs⟩ := finite_smooth_radius g p N
  let C : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
  have hpre : C ⁻¹' U ∈ 𝓝 (0 : E) := by
    apply C.continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact hU.isOpen.mem_nhds hU.zero_mem
  obtain ⟨ru, hru, hu⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min rt (min rs ru), lt_min hrt (lt_min hrs hru), fun a v hv t ht0 => ?_⟩
  have hvU : (show TangentSpace I p from v) ∈ U :=
    hu (by simpa only [Metric.mem_ball, dist_zero_right] using
      (lt_min_iff.mp (lt_min_iff.mp hv).2).2)
  have hq : expMap g p v ∈ riemannianExp I M p '' U := by
    rw [expMap_eq_riemannianExp]
    exact mem_image_of_mem _ hvU
  have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (normalPhase p U) (expMap g p v) :=
    ((contMDiffOn_normalPhase hU).contMDiffAt (hU.isOpen_image.mem_nhds hq)).of_le (by simp)
  have heik := phase_inner g p U hU (expMap g p v) hq
  exact bundleGaussianPolynomial_residual_of_transport g (actualCov g)
    (fun q => actualPotential g q) (Module.finrank ℝ E) (normalPhase p U)
    (fun j => radialHeatCoefficientSection g p j a) N he
    (hs a v (lt_min_iff.mp (lt_min_iff.mp hv).2).1) heik
    (ht a v (lt_min_iff.mp hv).1) ht0

end IndexTheory
