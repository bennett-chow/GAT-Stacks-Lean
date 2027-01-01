import Continuation.SignatureJointTransport.All
/-! Consumers for the genuine chart frame, radial normalization and inverse germ recovery. -/
noncomputable section
open Bundle Manifold Set Function Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology

section General
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

-- Coordinate recovery and inverse recovery both use the same supplied operator.
example (f : Trivialization F (π F V)) [MemTrivializationAtlas f]
    {b : P → M} {D : Set P} (hb : ContMDiffOn IP I n b D) (he : MapsTo b D f.baseSet)
    {A : P → F →L[𝕜] F} (hA : ContMDiffOn IP 𝓘(𝕜, F →L[𝕜] F) n A D)
    (hinv : ∀ p ∈ D, (A p).IsInvertible) :
    ∃ T : ∀ p, F ≃L[𝕜] V (b p), ∀ p ∈ D, ∀ a : F,
      f.continuousLinearMapAt 𝕜 (b p) (T p a) = A p a ∧
      (T p).symm (f.symmL 𝕜 (b p) (A p a)) = a := by
  obtain ⟨T, hT, -, -⟩ := f.exists_contMDiffOn_linearFrame hb he hA hinv
  refine ⟨T, ?_⟩
  intro p hp a
  constructor
  · rw [hT p hp, f.continuousLinearMapAt_symmL (he hp)]
  · rw [← hT p hp, (T p).symm_apply_apply]
end General

section Alternating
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

-- Every center in the produced parameter neighborhood has the actual chart normalization.
example
    (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let κ := extChartAt I c
    let b : E × E → M := fun p => expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) p.2)
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      ∃ T : ∀ p, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I (b p) [⋀^Fin k]→L[ℝ] ℝ),
        ∀ u : E, (u, 0) ∈ Ω → ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
          T (u, 0) a = f.symmL ℝ (κ.symm u) a := by
  dsimp only
  obtain ⟨Ω, hΩ, hcΩ, -, T, -, -, hEq, -⟩ :=
    exists_joint_radial_alternating_frame g e k f hc hcf
  refine ⟨Ω, hΩ, hcΩ, T, ?_⟩
  intro u hu a
  have h := hEq (u, 0) hu a (by
    rw [map_zero]
    change ‖(0 : E)‖ < radialRadius g ((extChartAt I c).symm u)
    rw [norm_zero]
    exact radialRadius_pos g _)
  dsimp only at h
  erw [map_zero, expMap_zero, radialTransportAlternatingSection_center] at h
  exact h

-- A positive ball in each center fiber gives inverse recovery for all initial forms at once.
example
    (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let κ := extChartAt I c
    let b : E × E → M := fun p => expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) p.2)
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      ∃ T : ∀ p, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I (b p) [⋀^Fin k]→L[ℝ] ℝ),
        ∀ u : E, (u, 0) ∈ Ω → ∃ ε > 0, ∀ v : E, ‖v‖ < ε →
          (u, v) ∈ Ω ∧ ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
            (T (u, v)).symm (radialTransportAlternatingSection g (κ.symm u)
              (f.symmL ℝ (κ.symm u) a) (b (u, v))) = a := by
  dsimp only
  obtain ⟨Ω, hΩ, hcΩ, -, T, -, -, -, hG⟩ :=
    exists_joint_radial_alternating_frame g e k f hc hcf
  refine ⟨Ω, hΩ, hcΩ, T, ?_⟩
  intro u hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hG u hu)
  refine ⟨ε, hε, ?_⟩
  intro v hv
  have h := hball (show v ∈ Metric.ball 0 ε by simpa only [Metric.mem_ball, dist_zero_right])
  refine ⟨h.1, ?_⟩
  intro a
  rw [← h.2 a, (T (u, v)).symm_apply_apply]

-- The actual frame acts smoothly on a smoothly varying initial form, jointly in both parameters.
example
    (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let κ := extChartAt I c
    let b : E × E → M := fun p => expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) p.2)
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      ∃ T : ∀ p, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I (b p) [⋀^Fin k]→L[ℝ] ℝ),
        ∀ a : E × E → E [⋀^Fin k]→L[ℝ] ℝ, ContDiff ℝ ∞ a →
          ContMDiffOn 𝓘(ℝ, E × E) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
            (fun p => (⟨b p, T p (a p)⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) Ω := by
  dsimp only
  obtain ⟨Ω, hΩ, hcΩ, -, T, hT, -, -, -⟩ :=
    exists_joint_radial_alternating_frame g e k f hc hcf
  refine ⟨Ω, hΩ, hcΩ, T, ?_⟩
  intro a ha
  exact hT.comp (contDiff_id.prodMk ha).contMDiff.contMDiffOn
    (fun _ hp => ⟨hp, mem_univ _⟩)
end Alternating
