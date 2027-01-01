import Continuation.SignatureJointDensity.All
/-! Consumers retain local map germs, actual inverse coordinates and quantitative positivity. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- Arbitrary changes outside an open set leave the actual normalized density unchanged inside.
example (g : SmoothRiemannianMetric I M) (Φ Ψ : E → M)
    {U : Set E} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) (h₀ : (0 : E) ∈ U) {v : E} (hv : v ∈ U) :
    normalizedParamDensity g (U.piecewise Φ Ψ) v = normalizedParamDensity g Φ v := by
  apply normalizedParamDensity_congr_of_eventuallyEq g
  · filter_upwards [hU.mem_nhds hv] with w hw using piecewise_eq_of_mem U Φ Ψ hw
  · filter_upwards [hU.mem_nhds h₀] with w hw using piecewise_eq_of_mem U Φ Ψ hw

variable [I.Boundaryless] [T2Space M]

-- The actual inverse coordinates give a positive smooth density on an open diagonal neighborhood.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet) :
    ∃ χ : OpenPartialHomeomorph (M × E) (M × M), (c, c) ∈ χ.target ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q => normalizedParamDensity g
          (fun v => expMap g (χ.symm q).1 (e.symmL ℝ (χ.symm q).1 v)) (χ.symm q).2)
        χ.target ∧
      ∀ q ∈ χ.target, 0 < normalizedParamDensity g
        (fun v => expMap g (χ.symm q).1 (e.symmL ℝ (χ.symm q).1 v)) (χ.symm q).2 := by
  obtain ⟨S, -, hcS, -, r, -, χ, -, -, -, -, hi, -, -, -, hz, -, hp, hj, -⟩ :=
    exists_expMap_trivialization_density_chart g e hc isOpen_univ (mem_univ _)
  exact ⟨χ, (hz c hcS).1, hj.comp hi (fun _ hq => χ.map_target hq),
    fun q hq => hp _ (χ.map_target hq)⟩

-- Positivity holds along the whole radial segment, including the true normalized center.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet) :
    ∃ S : Set M, c ∈ S ∧ ∃ r > 0, ∀ x ∈ S, ∀ v : E, ‖v‖ ≤ r →
      normalizedParamDensity g (fun w => expMap g x (e.symmL ℝ x w)) 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        0 < normalizedParamDensity g (fun w => expMap g x (e.symmL ℝ x w)) (t • v) := by
  obtain ⟨S, -, hcS, -, r, hr, χ, -, -, -, -, -, hm, -, -, -, -, hp, -, hz⟩ :=
    exists_expMap_trivialization_density_chart g e hc isOpen_univ (mem_univ _)
  refine ⟨S, hcS, r, hr, ?_⟩
  intro x hx v hv
  refine ⟨hz x hx, fun t ht => hp (x, t • v) (hm ⟨hx, ?_⟩)⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv

-- One joint neighborhood controls the normalized density above and below numerically.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet) :
    ∃ U : Set (M × E), IsOpen U ∧ (c, 0) ∈ U ∧ ∀ p ∈ U,
      (1 / 2 : ℝ) < normalizedParamDensity g (fun v => expMap g p.1 (e.symmL ℝ p.1 v)) p.2 ∧
      normalizedParamDensity g (fun v => expMap g p.1 (e.symmL ℝ p.1 v)) p.2 < 2 := by
  obtain ⟨S, -, hcS, -, r, hr, χ, hs, -, -, -, -, -, -, -, -, -, -, hj, hz⟩ :=
    exists_expMap_trivialization_density_chart g e hc isOpen_univ (mem_univ _)
  let J : M × E → ℝ := fun p =>
    normalizedParamDensity g (fun v => expMap g p.1 (e.symmL ℝ p.1 v)) p.2
  refine ⟨χ.source ∩ J ⁻¹' Ioo (1 / 2) 2,
    hj.continuousOn.isOpen_inter_preimage χ.open_source isOpen_Ioo, ?_, fun p hp => hp.2⟩
  constructor
  · rw [hs]
    exact ⟨hcS, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩
  · change 1 / 2 < J (c, 0) ∧ J (c, 0) < 2
    have h : J (c, 0) = 1 := hz c hcS
    rw [h]
    constructor <;> norm_num
