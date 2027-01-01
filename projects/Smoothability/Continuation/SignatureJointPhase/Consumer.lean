import Continuation.SignatureJointPhase.All
import Continuation.SignatureJointHeatTransport.Coefficients
/-! Consumers for nonorthonormal phase positivity, center normalization
and actual heat transport. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open TauCeti.Manifold Smoothability
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation IndexTheory
open scoped Manifold ContDiff Topology

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

-- No orthonormal frame or positive dimension is needed for strict off-center phase positivity.
example (p : M) (Φ : OpenPartialHomeomorph F M) (L : F ≃L[ℝ] TangentSpace I p)
    (hzero : (0 : F) ∈ Φ.source) (hstar : StarConvex ℝ 0 Φ.source)
    (hΦ : ContMDiffOn 𝓘(ℝ, F) I ∞ Φ Φ.source)
    (hinv : ContMDiffOn I 𝓘(ℝ, F) ∞ Φ.symm Φ.target)
    (hdom : ∀ v ∈ Φ.source, L v ∈ TauCeti.Manifold.expDomain I M p)
    (heq : ∀ v ∈ Φ.source, Φ v = riemannianExp I M p (L v)) :
    (∀ q ∈ Φ.target, riemannianLog I M p (L '' Φ.source) q = L (Φ.symm q)) ∧
      ∀ v ∈ Φ.source, v ≠ 0 → 0 < normalPhase p (L '' Φ.source) (Φ v) := by
  have hn := isNormalDomain_image_of_exponential_chart p Φ L hzero hstar hΦ hinv hdom heq
  refine ⟨fun q hq => riemannianLog_eq_exponential_chart_inverse hn Φ L
    (fun v hv => ⟨v, hv, rfl⟩) heq hq, ?_⟩
  intro v hv hne
  rw [heq v hv, normalPhase_riemannianExp hn ⟨v, hv, rfl⟩]
  have hLv : L v ≠ 0 := by
    intro h
    apply hne
    apply L.injective
    simpa only [map_zero] using h
  exact mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hLv) _)
end General

section Original
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

-- The density derivative recovers the metric dimension at every center of one common chart.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    {c : M} (hc : c ∈ e.baseSet) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ ∃ r > 0, ∀ x ∈ S,
      laplaceBeltrami I (normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))) x =
        (Module.finrank ℝ E : ℝ) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨S, hS, hcS, hSe, r, hr, χ, hs, -, hf, hχ, hi, -, hd, -, -, -, -, -, hJzero⟩ :=
    exists_expMap_trivialization_density_chart g e hc isOpen_univ (mem_univ _)
  have h0 : (0 : E) ∈ Metric.ball 0 (2 * r) := Metric.mem_ball_self (mul_pos (by norm_num) hr)
  have hstar := (convex_ball (0 : E) (2 * r)).starConvex h0
  refine ⟨S, hS, hcS, r, hr, fun x hx => ?_⟩
  have h := (radial_normalPhase_of_expMap_product_chart g e χ hs hSe h0 hstar hf hχ hi hd
    x hx 0 h0).2.2.2
  let Φ : E → M := fun v => expMap g x (e.symmL ℝ x v)
  have hz : HasDerivAt (fun t : ℝ => normalizedParamDensity g Φ (t • (0 : E))) 0 1 := by
    simpa only [smul_zero] using hasDerivAt_const (1 : ℝ) (normalizedParamDensity g Φ 0)
  have heq := h.unique hz
  have hscalar : laplaceBeltrami I
      (normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))) x -
        (Module.finrank ℝ E : ℝ) = 0 := by
    simpa only [map_zero, expMap_zero, hJzero x hx, mul_one] using heq
  exact sub_eq_zero.mp hscalar

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

-- Replace the endpoint density derivative in the actual heat recursion.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧
        ∃ T : M → ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
            (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x ∈ S, ∀ᶠ q in 𝓝 x, ∀ a,
            T x q a = radialTransportAlternatingSection g x (f.symmL ℝ x a) q) ∧
          ∀ x ∈ S, ∀ v ∈ Metric.ball (0 : E) (2 * r), ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
            let Φ : E → M := fun w => expMap g x (e.symmL ℝ x w)
            let J := normalizedParamDensity g Φ
            let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
              (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (x, y)).2) J (T x) a
            let φ := normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))
            J ((1 : ℝ) • v) • ((LeviCivita g).alternating 2).derivAlongWithin
                (fun t => Φ (t • v)) (fun t => C 0 (Φ (t • v))) (Icc 0 1) 1 +
              (((laplaceBeltrami I φ (Φ v) - (Module.finrank ℝ E : ℝ)) * J v) / 2) •
                C 0 (Φ ((1 : ℝ) • v)) = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, -, hd, -, -, -, -, -, -, T, -, hgerm,
    -, -, -, htrans⟩ := exists_joint_radial_twoForm_heat_coefficients_transport g e f hc hcf
  have h0 : (0 : E) ∈ Metric.ball 0 (2 * r) := Metric.mem_ball_self (mul_pos (by norm_num) hr)
  have hstar := (convex_ball (0 : E) (2 * r)).starConvex h0
  refine ⟨S, hS, hcS, r, hr, χ, hs, T, hgerm, fun x hx v hv a => ?_⟩
  have h := (htrans x hx v hv a).1 1 ⟨zero_le_one, le_rfl⟩
  have hD := (radial_normalPhase_of_expMap_product_chart g e χ hs
    (fun x hx => (hSef hx).1) h0 hstar hf hχ hi hd x hx v hv).2.2.2
  have hwithin := hD.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one (1 : ℝ) ⟨zero_le_one, le_rfl⟩)
  rw [hwithin] at h
  exact h
end Original
