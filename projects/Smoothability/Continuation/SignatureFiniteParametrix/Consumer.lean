import Continuation.SignatureFiniteParametrix.All
/-! Consumers for phase normalization, residual signs and the exact finite diagonal trace. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Variation
open TauCeti.Manifold Smoothability IndexTheory CurvatureCoordinates4
open scoped Manifold ContDiff BigOperators

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- The exponent has the original metric normalization -g(v,v)/(4t).
example (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∀ v ∈ U, ∀ t : ℝ,
      Real.exp (-normalPhase p U (expMap g p v) / (2 * t)) =
        Real.exp (-g.inner p v v / (4 * t)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU v hv t
  rw [normalPhase_expMap g p U hU v hv]
  congr 1
  ring

-- The zeroth gradient equation has the negative half-divergence correction.
example (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∃ r > 0,
      ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (v : E), ‖v‖ < r →
      ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a) (expMap g p v)
        (mgradient I (normalPhase p U) (expMap g p v)) =
      (-((laplaceBeltrami I (normalPhase p U) (expMap g p v) - Module.finrank ℝ E) / 2)) •
        radialHeatLeadingSection g p a (expMap g p v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
  obtain ⟨r, hr, h⟩ := radialHeatCoefficientSection_gradient_transport g p U 0 hU
  refine ⟨r, hr, fun a v hv => ?_⟩
  have hh := h a v hv
  simp only [radialHeatCoefficientSection_zero, Nat.cast_zero, zero_add] at hh
  have hfinal := eq_neg_of_add_eq_zero_left hh
  erw [← neg_smul] at hfinal
  exact hfinal

-- At order zero the residual is minus the leading coefficient's actual source.
example (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∃ r > 0,
      ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (v : E), ‖v‖ < r → ∀ t > 0,
      let q := expMap g p v
      let P := bundleGaussianPolynomial (Module.finrank ℝ E) (normalPhase p U)
        (fun j => radialHeatCoefficientSection g p j a) 0
      deriv (fun s => P s q) t -
        (rawBundleConnLap g ((LeviCivita g).alternating 2) (P t) q -
          metricTwoFormCurvaturePotential g q (P t q)) =
      (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-normalPhase p U q / (2 * t)))) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a) q -
          metricTwoFormCurvaturePotential g q (radialHeatLeadingSection g p a q)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
  obtain ⟨r, hr, h⟩ := radialHeatCoefficientSection_finite_parametrix_residual g p U 0 hU
  refine ⟨r, hr, fun a v hv t ht => ?_⟩
  simpa only [pow_zero, mul_one, radialHeatCoefficientSection_zero] using h a v hv t ht

-- If the final source vanishes, the actual finite polynomial solves the heat equation there.
example (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) (N : ℕ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∃ r > 0,
      ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (v : E), ‖v‖ < r →
      let q := expMap g p v
      let A := fun j => radialHeatCoefficientSection g p j a
      rawBundleConnLap g ((LeviCivita g).alternating 2) (A N) q =
        metricTwoFormCurvaturePotential g q (A N q) → ∀ t > 0,
      let P := bundleGaussianPolynomial (Module.finrank ℝ E) (normalPhase p U) A N
      deriv (fun s => P s q) t =
        rawBundleConnLap g ((LeviCivita g).alternating 2) (P t) q -
          metricTwoFormCurvaturePotential g q (P t q) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
  obtain ⟨r, hr, h⟩ := radialHeatCoefficientSection_finite_parametrix_residual g p U N hU
  refine ⟨r, hr, fun a v hv hsource t ht => ?_⟩
  have hh := h a v hv t ht
  dsimp only at hh
  rw [hsource, sub_self, smul_zero] at hh
  exact sub_eq_zero.mp hh
end General

section Four
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- The order-two diagonal trace is independent of positive time before taking a limit.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (U : Set (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    IsNormalDomain 𝓘(ℝ, Euclidean4) M p U → ∀ s > 0, ∀ t > 0,
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (bundleGaussianPolynomial 4 (normalPhase p U)
        (fun j => radialHeatCoefficientSection g p j
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) 2 s p)
      ![b (pairLeft i), b (pairRight i)]) =
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (bundleGaussianPolynomial 4 (normalPhase p U)
        (fun j => radialHeatCoefficientSection g p j
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) 2 t p)
      ![b (pairLeft i), b (pairRight i)]) := by
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU s hs t ht
  rw [radialHeatCoefficientSection_gaussian_two_hodgeStar_trace g o p U b hON hpos hU s hs,
    radialHeatCoefficientSection_gaussian_two_hodgeStar_trace g o p U b hON hpos hU t ht]
end Four
