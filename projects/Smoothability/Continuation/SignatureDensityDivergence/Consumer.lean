import Continuation.SignatureDensityDivergence.All
/-! Consumers of the original metric, phase, center normalization and radial endpoints. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure
open TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

-- The phase Laplacian at the original center equals the dimension, including dimension zero.
example (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → laplaceBeltrami I (normalPhase p U) p = Module.finrank ℝ E := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
  obtain ⟨r, hr, h⟩ := exists_normalJacobian_radial_phase_equation g p U hU
  have h0 := h 0 (by simpa only [norm_zero] using hr)
  rw [map_zero, normalJacobian_zero, mul_one] at h0
  erw [expMap_zero] at h0
  linarith

-- Radial scaling gives the original quadratic metric energy, without replacing the model norm.
example (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∀ v ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      normalPhase p U (expMap g p (t • v)) =
        t ^ 2 * ((1 / 2 : ℝ) * g.inner p v v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU v hv t ht
  rw [normalPhase_expMap g p U hU (t • v) (hU.smul_mem hv ht.1 ht.2)]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

-- The unrestricted radial derivative gives the derivative within the complete closed segment.
example (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∃ r > 0, ∀ v : E, ‖v‖ < r →
      derivWithin (fun t : ℝ => normalJacobian g p (t • v)) (Icc (0 : ℝ) 1) 1 =
        (laplaceBeltrami I (normalPhase p U) (expMap g p v) -
          (Module.finrank ℝ E : ℝ)) * normalJacobian g p v := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_normalJacobian_radial_one g p U hU
  exact ⟨r, hr, fun v hv => (h v hv).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 (by norm_num))⟩

-- The sign of the actual Jacobian's radial derivative is controlled by the phase Laplacian.
example (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∃ r > 0, ∀ v : E, ‖v‖ < r →
      (Module.finrank ℝ E : ℝ) ≤ laplaceBeltrami I (normalPhase p U) (expMap g p v) →
        0 ≤ fderiv ℝ (normalJacobian g p) v v := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
  obtain ⟨r, hr, h⟩ := exists_normalJacobian_radial_phase_equation g p U hU
  refine ⟨min r (expMapC2Radius g p), lt_min hr (expMapC2Radius_pos g p), fun v hv hL => ?_⟩
  rw [h v (lt_of_lt_of_le hv (min_le_left _ _))]
  exact mul_nonneg (sub_nonneg.mpr hL) (normalJacobian_pos g p
    (mem_expMapDiffeo_source_of_norm_lt_radius g p
      (lt_of_lt_of_le hv (min_le_right _ _)))).le

-- The normalized density engine gives the dimension law at any admissible parameter origin.
example (g : SmoothRiemannianMetric I M) (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 2)
    (h0 : (0 : E) ∈ Φ.source) (Y : ∀ y : M, TangentSpace I y)
    (hY : ∀ w ∈ Φ.source, Y (Φ w) = mfderiv 𝓘(ℝ, E) I Φ w w) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    divergence I Y (Φ 0) = Module.finrank ℝ E := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let ψ := Φ.toOpenPartialHomeomorph
  have h := fderiv_normalizedParamDensity_radial g ψ Φ.contMDiffOn_toFun
    (Φ.contMDiffOn_invFun.of_le (by norm_num)) Y hY h0
  have hp : 0 < paramDensity g ψ 0 :=
    paramDensity_pos_of_injective g ψ
      ((Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) I 2 h0).mfderivToContinuousLinearEquiv
        (by norm_num)).injective
  dsimp only at h ⊢
  rw [map_zero, normalizedParamDensity_zero g ψ hp.ne', mul_one] at h
  exact sub_eq_zero.mp h.symm
end General
