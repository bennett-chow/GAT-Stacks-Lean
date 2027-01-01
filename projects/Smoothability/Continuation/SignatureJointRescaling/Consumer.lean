import Continuation.SignatureJointRescaling.All
/-! Consumers of actual joint radial rescaling and its weighted leading coefficient. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open IndexTheory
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

-- The constant radial path has the identity fundamental operator at every time.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let κ := extChartAt I c
    let γ : (E × E) → ℝ → M := fun p t =>
      expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) (t • p.2))
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      ∃ A : (E × E) → ℝ → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ),
        (∀ p ∈ Ω, A p 0 = ContinuousLinearMap.id ℝ (E [⋀^Fin k]→L[ℝ] ℝ)) ∧
        (∀ p ∈ Ω, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Ioo (-1 : ℝ) 2,
          ((LeviCivita g).alternating k).derivAlongWithin (γ p)
            (fun s => f.symmL ℝ (γ p s) (A p s a)) (Ioo (-1 : ℝ) 2) t = 0) ∧
        ∀ u : E, (u, 0) ∈ Ω → ∀ t ∈ Icc (0 : ℝ) 1,
          A (u, 0) t = ContinuousLinearMap.id ℝ (E [⋀^Fin k]→L[ℝ] ℝ) := by
  dsimp only
  obtain ⟨Ω, hΩ, hcΩ, -, -, -, -, A, -, hinit, -, -, -, hpar, -, hscale⟩ :=
    exists_joint_radial_alternating_fundamental_rescaling g e k f hc hcf
  refine ⟨Ω, hΩ, hcΩ, A, hinit, hpar, ?_⟩
  intro u hu t ht
  have h := hscale (u, 0) hu 0 (left_mem_Icc.mpr zero_le_one)
    (by simpa only [smul_zero] using hu) t ht
  simpa only [smul_zero, zero_mul, hinit (u, 0) hu] using h

-- Repeated radial contractions have the same actual parallel fundamental operator.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let κ := extChartAt I c
    let γ : (E × E) → ℝ → M := fun p t =>
      expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) (t • p.2))
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      ∃ A : (E × E) → ℝ → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ),
        (∀ p ∈ Ω, A p 0 = ContinuousLinearMap.id ℝ (E [⋀^Fin k]→L[ℝ] ℝ)) ∧
        (∀ p ∈ Ω, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Ioo (-1 : ℝ) 2,
          ((LeviCivita g).alternating k).derivAlongWithin (γ p)
            (fun s => f.symmL ℝ (γ p s) (A p s a)) (Ioo (-1 : ℝ) 2) t = 0) ∧
        ∀ p ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          (p.1, s • p.2) ∈ Ω → (p.1, t • p.2) ∈ Ω →
            A (p.1, s • p.2) t = A (p.1, t • p.2) s := by
  dsimp only
  obtain ⟨Ω, hΩ, hcΩ, -, -, -, -, A, -, hinit, -, -, -, hpar, -, hscale⟩ :=
    exists_joint_radial_alternating_fundamental_rescaling g e k f hc hcf
  refine ⟨Ω, hΩ, hcΩ, A, hinit, hpar, ?_⟩
  intro p hp s hs t ht hps hpt
  rw [hscale p hp s hs hps t ht, hscale p hp t ht hpt s hs, mul_comm s t]

-- The same normalized frame is parallel at both ends of the retained closed-ball margin.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ ∃ r > 0,
      ∃ T : M → ∀ q, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ),
        (∀ x ∈ S, ∀ a, T x x a = f.symmL ℝ x a) ∧
        ∀ x ∈ S, ∀ v ∈ Metric.closedBall (0 : E) r, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
          ∀ t ∈ ({0, 1} : Set ℝ),
            ((LeviCivita g).alternating k).derivAlongWithin
              (fun s : ℝ => expMap g x (e.symmL ℝ x (s • v)))
              (fun s => T x (expMap g x (e.symmL ℝ x (s • v))) a) (Icc 0 1) t = 0 := by
  obtain ⟨S, hS, hcS, -, r, hr, χ, -, -, -, -, -, -, -, -, -, -, -, -, T, -, hgerm, hpar⟩ :=
    exists_joint_radial_alternating_parallel_frame_chart g e k f hc hcf
  refine ⟨S, hS, hcS, r, hr, T, ?_, ?_⟩
  · intro x hx a
    have h := (hgerm x hx).self_of_nhds a
    rwa [radialTransportAlternatingSection_center] at h
  · intro x hx v hv a t ht
    have hv' : v ∈ Metric.ball (0 : E) (2 * r) :=
      Metric.closedBall_subset_ball (by linarith) hv
    apply (hpar x hx v hv' a).2 t
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact left_mem_Icc.mpr zero_le_one
    · have ht1 : t = 1 := mem_singleton_iff.mp ht
      rw [ht1]
      exact right_mem_Icc.mpr zero_le_one

-- The actual zeroth coefficient satisfies the weighted transport equation on the whole chart.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧
        (∀ z ∈ χ.source, χ z = (z.1, Φ z.1 z.2)) ∧
        ∃ T : M → ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
            (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x ∈ S, ∀ a n, ∀ᶠ q in 𝓝 x,
            bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
              (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
              (normalizedParamDensity g (Φ x)) (T x) a n q =
                radialHeatCoefficientSection g x n (f.symmL ℝ x a) q) ∧
          ∀ x ∈ S, ∀ v ∈ Metric.ball (0 : E) (2 * r), ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
            ((LeviCivita g).alternating 2).derivAlongWithin (fun s : ℝ => Φ x (s • v))
              (fun s => Real.sqrt (normalizedParamDensity g (Φ x) (s • v)) •
                bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                  (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
                  (normalizedParamDensity g (Φ x)) (T x) a 0 (Φ x (s • v))) (Icc 0 1) t = 0 := by
  dsimp only
  let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
  obtain ⟨S, hS, hcS, -, r, hr, χ, hs, hf, -, -, -, -, -, -, -, hpos, -, -, T, -, -, -,
    hagree, hpar⟩ := exists_joint_radial_twoForm_heat_coefficients_parallel g e f hc hcf
  refine ⟨S, hS, hcS, r, hr, χ, hs, hf, T, hagree, ?_⟩
  intro x hx v hv a t ht
  have hstar := (convex_ball (0 : E) (2 * r)).starConvex
    (Metric.mem_ball_self (mul_pos (by norm_num) hr))
  have hsrc (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) : (x, s • v) ∈ χ.source := by
    rw [hs]
    exact ⟨hx, hstar.smul_mem hv hs'.1 hs'.2⟩
  have heq (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) :
      Real.sqrt (normalizedParamDensity g (Φ x) (s • v)) •
        bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
          (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
          (normalizedParamDensity g (Φ x)) (T x) a 0 (Φ x (s • v)) = T x (Φ x (s • v)) a := by
    have hi : χ.symm (x, Φ x (s • v)) = (x, s • v) := by
      rw [← hf (x, s • v) (hsrc s hs')]
      exact χ.left_inv (hsrc s hs')
    have hpositive : 0 < normalizedParamDensity g (Φ x) (s • v) :=
      hpos (x, s • v) (hsrc s hs')
    simp only [bundleHeatCoefficientInCoordinates, hi, smul_smul]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpositive).ne', one_smul]
  rw [((LeviCivita g).alternating 2).derivAlongWithin_congr heq (heq t ht)]
  exact (hpar x hx v hv a).2 t ht
