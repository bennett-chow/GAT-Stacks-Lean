import Continuation.SignatureFiniteParametrix.LeadingTransport
import Continuation.SignatureRadialRecursion.All
import Continuation.SignatureDensityDivergence.All
import Continuation.DiracNormalPhase.Radial

/-! Gradient transport for the actual radial coefficients and the same metric phase. -/
noncomputable section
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

private theorem radial_derivative_one
    (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∀ (v : TangentSpace I p), v ∈ U →
      ‖(v : E)‖ < expMapC2Radius g p →
      ∀ (σ : ∀ y, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
        (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (expMap g p v) →
      ((LeviCivita g).alternating 2).derivAlongWithin
        (fun s => expMap g p (s • v)) (fun s => σ (expMap g p (s • v)))
        (Icc (0 : ℝ) 1) 1 =
      ((LeviCivita g).alternating 2) σ (expMap g p v)
        (mgradient I (normalPhase p U) (expMap g p v)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU v hv hvE σ hσ
  let γ := fun s : ℝ => expMap g p (s • v)
  have hc : γ = fun s : ℝ => riemannianExp I M p (s • v) := by
    funext s
    exact congrFun (expMap_eq_riemannianExp g p) (s • v)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 1 :=
    (radialCurve_contMDiffAt2 g p (v : E) 1 (by
      change ‖(1 : ℝ) • (v : E)‖ < _
      rw [one_smul]
      exact hvE)).mdifferentiableAt
      (by norm_num)
  have hp : γ 1 = expMap g p v := by dsimp only [γ]; rw [one_smul]
  have hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (γ 1) := by
    rw [hp]
    exact hσ
  have hgrad := mgradient_normalPhase_radial hU v (t := 1) (by rw [one_smul]; exact hv)
  change mgradient I (normalPhase p U)
      ((fun s : ℝ => riemannianExp I M p (s • v)) 1) =
    (1 : ℝ) • TauCeti.Manifold.curveVelocity I
      (fun s : ℝ => riemannianExp I M p (s • v)) 1 at hgrad
  rw [← hc, one_smul] at hgrad
  erw [one_smul] at hgrad
  have h := ((LeviCivita g).alternating 2).derivAlongWithin_section
    (J := Icc (0 : ℝ) 1) hγ.mdifferentiableWithinAt hs
  rw [mfderivWithin_eq_mfderiv
    ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 (by norm_num)).uniqueMDiffWithinAt) hγ] at h
  have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 1 ((NormedSpace.fromTangentSpace (1 : ℝ)).symm 1) =
      mgradient I (normalPhase p U) (γ 1) := by
    rw [hgrad]
    simp only [TauCeti.Manifold.curveVelocity, TauCeti.Manifold.curveVelocityWithin,
      mfderivWithin_univ]
    rfl
  rw [hvel] at h
  ext w
  have hh := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ => A w) h
  let f : M → ℝ := fun y => (((LeviCivita g).alternating 2) σ y
    (mgradient I (normalPhase p U) y)) (fun i => (show TangentSpace I y from w i))
  change _ = f (γ 1) at hh
  exact hh.trans (congrArg f hp)

private theorem smooth_radius (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖v‖ < r →
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
        (fun y => (⟨y, radialHeatCoefficientSection g p n a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (expMap g p v) := by
  obtain ⟨U, hU, hpU, -, hs⟩ := radialHeatCoefficientSection_contMDiffOn g p n
  have he := (expMap_contMDiffAt_infty_of_norm_lt_radius g p
    (show ‖(0 : E)‖ < expMapC2Radius g p by
      simpa only [norm_zero] using expMapC2Radius_pos g p)).continuousAt
  have hpre : (fun v : E => expMap g p (show TangentSpace I p from v)) ⁻¹' U ∈ 𝓝 (0 : E) :=
    he.preimage_mem_nhds (by erw [expMap_zero]; exact hU.mem_nhds hpU)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r, hr, fun a v hv => ?_⟩
  exact ((hs a).contMDiffAt (hU.mem_nhds
    (hsub (by simpa only [Metric.mem_ball, dist_zero_right] using hv)))).of_le (by simp)

/-- The actual recursive coefficient satisfies spatial gradient transport on a
positive normal-coordinate ball independent of its initial form. All regularity,
normal-domain membership and Jacobian derivatives are derived from the geometry. -/
theorem radialHeatCoefficientSection_gradient_transport
    (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) (n : ℕ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U →
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : E), ‖v‖ < r →
      (actualCov g) (radialHeatCoefficientSection g p n a) (expMap g p v)
          (mgradient I (normalPhase p U) (expMap g p v)) +
        ((n : ℝ) + (laplaceBeltrami I (normalPhase p U) (expMap g p v) -
          Module.finrank ℝ E) / 2) • radialHeatCoefficientSection g p n a (expMap g p v) =
        match n with
        | 0 => 0
        | j + 1 => rawBundleConnLap g (actualCov g)
            (radialHeatCoefficientSection g p j a) (expMap g p v) -
          actualPotential g (expMap g p v)
            (radialHeatCoefficientSection g p j a (expMap g p v)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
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
  obtain ⟨rj, hrj, hj⟩ := exists_hasDerivAt_normalJacobian_radial_one g p U hU
  let A : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
  have hpre : A ⁻¹' U ∈ 𝓝 (0 : E) := by
    apply A.continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact hU.isOpen.mem_nhds hU.zero_mem
  obtain ⟨ru, hru, hu⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min rs (min rr (min rj (min ru (expMapC2Radius g p)))),
    lt_min hrs (lt_min hrr (lt_min hrj (lt_min hru (expMapC2Radius_pos g p)))),
    fun a v hv => ?_⟩
  have hvS := (lt_min_iff.mp hv).1
  have hvR := (lt_min_iff.mp (lt_min_iff.mp hv).2).1
  have hvJ := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hv).2).2).1
  have hvUE := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hv).2).2).2
  have hvE := (lt_min_iff.mp hvUE).2
  have hvU : (show TangentSpace I p from v) ∈ U :=
    hu (by simpa only [Metric.mem_ball, dist_zero_right] using (lt_min_iff.mp hvUE).1)
  have hd := radial_derivative_one g p U hU v hvU hvE
    (radialHeatCoefficientSection g p n a) ((hs a v hvS).mdifferentiableAt (by norm_num))
  have hj1 := (hj v hvJ).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩)
  have hw := hrec a v hvR
  dsimp only at hw
  erw [hd, hj1] at hw
  have hJ := (normalJacobian_pos g p (mem_expMapDiffeo_source_of_norm_lt_radius g p hvE)).ne'
  apply (smul_right_injective (TangentSpace I (expMap g p v) [⋀^Fin 2]→L[ℝ] ℝ) hJ)
  cases n <;> convert hw using 1 <;> module

end IndexTheory
