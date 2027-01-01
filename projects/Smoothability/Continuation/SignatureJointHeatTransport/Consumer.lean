import Continuation.SignatureJointHeatTransport.All
/-! Consumers for actual inverse coordinates, original center recursion and endpoint transport. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Integral.Measure IndexTheory
open scoped Manifold ContDiff Topology

section Inverse
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace 𝕜 (V q)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

-- The same actual inverse frame handles differences of two independent smooth sections.
example {b : P → M} {T : ∀ p, F ≃L[𝕜] V (b p)} {σ τ : ∀ p, V (b p)}
    {D : Set P} {n : ℕ∞ω}
    (hσ : ContMDiffOn IP (I.prod 𝓘(𝕜, F)) n
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V)) D)
    (hτ : ContMDiffOn IP (I.prod 𝓘(𝕜, F)) n
      (fun p => (⟨b p, τ p⟩ : TotalSpace F V)) D)
    (hT : ∀ a : F, ContMDiffOn IP (I.prod 𝓘(𝕜, F)) n
      (fun p => (⟨b p, T p a⟩ : TotalSpace F V)) D) :
    ContMDiffOn IP 𝓘(𝕜, F) n (fun p => (T p).symm (σ p - τ p)) D ∧
      ∀ p, T p ((T p).symm (σ p) - (T p).symm (τ p)) = σ p - τ p := by
  refine ⟨?_, fun p => ?_⟩
  · simpa only [map_sub] using
      (hσ.equiv_bundle_symm_apply_of_pointwise hT).sub
        (hτ.equiv_bundle_symm_apply_of_pointwise hT)
  · rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
end Inverse

section Original
private theorem transport_at_zero {A : Type*} [AddCommGroup A] [Module ℝ A]
    {j d : ℝ} {n : ℕ} {D U S : A} (hj : j = 1)
    (h : j • ((0 : ℝ) • D + ((n : ℝ) + 1) • U) + ((0 : ℝ) * d / 2) • U = j • S) :
    ((n : ℝ) + 1) • U = S := by
  simpa only [hj, zero_smul, zero_add, zero_mul, zero_div, add_zero, one_smul] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

-- At the center, the joint transport equation recovers the unchanged original recursion.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ ∀ x ∈ S, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ,
      ((n : ℝ) + 1) • radialHeatCoefficientSection g x (n + 1) (f.symmL ℝ x a) x =
        rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatCoefficientSection g x n (f.symmL ℝ x a)) x -
          metricTwoFormCurvaturePotential g x
            (radialHeatCoefficientSection g x n (f.symmL ℝ x a) x) := by
  obtain ⟨S, hS, hcS, -, r, hr, χ, -, -, -, -, -, -, -, -, hz, -, -, hJzero, T, -, -, hC,
    hagree, -, htrans⟩ := exists_joint_radial_twoForm_heat_coefficients_transport g e f hc hcf
  refine ⟨S, hS, hcS, ?_⟩
  intro x hx a n
  let Φ : E → M := fun v => expMap g x (e.symmL ℝ x v)
  let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (x, y)).2)
    (normalizedParamDensity g Φ) (T x) a
  have h := (htrans x hx 0 (Metric.mem_ball_self (mul_pos (by norm_num) hr)) a).2 n 0
    (left_mem_Icc.mpr zero_le_one)
  have hcenter : ((n : ℝ) + 1) • C (n + 1) x =
      rawBundleConnLap g ((LeviCivita g).alternating 2) (C n) x -
        metricTwoFormCurvaturePotential g x (C n x) := by
    have hstep := transport_at_zero
      (by simpa only [zero_smul] using hJzero x hx) h
    change ((n : ℝ) + 1) • C (n + 1) (Φ ((0 : ℝ) • (0 : E))) =
      rawBundleConnLap g ((LeviCivita g).alternating 2) (C n) (Φ ((0 : ℝ) • (0 : E))) -
        metricTwoFormCurvaturePotential g (Φ ((0 : ℝ) • (0 : E)))
          (C n (Φ ((0 : ℝ) • (0 : E)))) at hstep
    have hzero : Φ ((0 : ℝ) • (0 : E)) = x := by simp only [Φ, zero_smul, map_zero, expMap_zero]
    erw [hzero] at hstep
    exact hstep
  let U : Set M := {q | (x, q) ∈ χ.target}
  have hU : IsOpen U := χ.open_target.preimage (continuous_const.prodMk continuous_id)
  have hxU : x ∈ U := (hz x hx).1
  have hlocal : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun q => (⟨q, C n q⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U :=
    (hC n).comp ((contMDiff_const (c := (x, a))).prodMk contMDiff_id).contMDiffOn
      (fun q hq => (show (x, q) ∈ χ.target from hq))
  have hΔ := rawBundleConnLap_congr_of_eventuallyEq g ((LeviCivita g).alternating 2)
    inferInstance ((hlocal.contMDiffAt (hU.mem_nhds hxU)).of_le (by simp)) (hagree x hx a n)
  have hval (j : ℕ) : C j x = radialHeatCoefficientSection g x j (f.symmL ℝ x a) x :=
    (hagree x hx a j).self_of_nhds
  rw [hΔ, hval n, hval (n + 1)] at hcenter
  exact hcenter
end Original

section Endpoint
private theorem cancel_density {A : Type*} [AddCommGroup A] [Module ℝ A]
    (j d : ℝ) (n : ℕ) (D U S : A) (hj : j ≠ 0)
    (h : j • ((1 : ℝ) • D + ((n : ℝ) + 1) • U) + ((1 : ℝ) * d / 2) • U = j • S) :
    D + ((n : ℝ) + 1 + d / (2 * j)) • U = S := by
  apply smul_right_injective A hj
  change j • (D + ((n : ℝ) + 1 + d / (2 * j)) • U) = j • S
  have hnum : j * ((n : ℝ) + 1 + d / (2 * j)) = j * ((n : ℝ) + 1) + d / 2 := by
    field_simp [hj]
  rw [smul_add, smul_smul, hnum, add_smul]
  simpa only [one_smul, one_mul, smul_add, smul_smul, add_assoc] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : CompleteSpace F := FiniteDimensional.complete ℝ F
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

-- Positivity permits a genuine density cancellation at time one in the actual recursion.
example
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
    : let C := bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a
    cov.derivAlongWithin (fun s => Φ (s • v)) (fun s => C (n + 1) (Φ (s • v))) (Icc 0 1) 1 +
      ((n : ℝ) + 1 + derivWithin (fun s : ℝ => J (s • v)) (Icc 0 1) 1 / (2 * J ((1 : ℝ) • v))) •
        C (n + 1) (Φ ((1 : ℝ) • v)) =
      rawBundleConnLap g cov (C n) (Φ ((1 : ℝ) • v)) -
        K (Φ ((1 : ℝ) • v)) (C n (Φ ((1 : ℝ) • v))) := by
  dsimp only
  have h := bundleHeatCoefficientInCoordinates_transport g cov K Φ Ψ J T a n
    hU hstar hΨ hJ hpos hsource hv hT hpar (right_mem_Icc.mpr zero_le_one)
  exact cancel_density (J ((1 : ℝ) • v))
    (derivWithin (fun s : ℝ => J (s • v)) (Icc 0 1) 1) n _ _ _
    (hpos _ (hstar.smul_mem hv zero_le_one le_rfl)).ne' h
end Endpoint
