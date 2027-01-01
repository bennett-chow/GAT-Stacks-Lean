import Continuation.SignatureJointResidual.All
import Continuation.SignatureFiniteParametrix.Diagonal
/-! Nonlinear within-set chain rules and the original diagonal signature density. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open TauCeti.Manifold Smoothability IndexTheory ContinuousAlternatingMap
open scoped Manifold ContDiff Topology BigOperators

section Chain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

-- A nonlinear reparameterization gives its actual factor, including zero velocity at the center.
example (cov : CovariantDerivative I F V) {Φ : G → M} {v : G} {J : Set ℝ} {t : ℝ}
    {σ : ∀ q, V q} (hJ : UniqueDiffWithinAt ℝ J t)
    (hΦ : MDifferentiableAt 𝓘(ℝ, G) I Φ (t ^ 2 • v))
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun q => (⟨q, σ q⟩ : TotalSpace F V)) (Φ (t ^ 2 • v))) :
    cov.derivAlongWithin (fun s => Φ (s ^ 2 • v)) (fun s => σ (Φ (s ^ 2 • v))) J t =
      (2 * t) • cov σ (Φ (t ^ 2 • v)) (mfderiv 𝓘(ℝ, G) I Φ (t ^ 2 • v)
        ((NormedSpace.fromTangentSpace (t ^ 2 • v)).symm v)) := by
  have hρ : HasDerivWithinAt (fun s : ℝ => s ^ 2 • v) ((2 * t) • v) J t := by
    have h := ((hasDerivAt_id t).pow 2).smul_const v
    change HasDerivAt (fun s : ℝ => s ^ 2 • v) (((2 : ℝ) * t ^ (2 - 1) * 1) • v) t at h
    norm_num only [Nat.reduceSub, pow_one, mul_one] at h
    exact h.hasDerivWithinAt
  have h := cov.derivAlongWithin_comp_section hρ hJ hΦ hσ
  simpa only [map_smul] using h
end Chain

section Signature
open CurvatureCoordinates4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

-- The same joint parametrix recovers the original order-two diagonal signature curvature density.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (e : Trivialization Euclidean4
      (π Euclidean4 (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _))) [MemTrivializationAtlas e]
    (f : Trivialization (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
      (π (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × Euclidean4) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧
        ∃ T : M → ∀ q, (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
            (TangentSpace 𝓘(ℝ, Euclidean4) q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x ∈ S, ∀ᶠ q in 𝓝 x, ∀ a,
            T x q a = radialTransportAlternatingSection g x (f.symmL ℝ x a) q) ∧
          ∀ x ∈ S, ∀ b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x),
            (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
            b.orientation = o.orientation x → ∀ t > 0,
            let Φ : Euclidean4 → M := fun v => expMap g x (e.symmL ℝ x v)
            let C := fun a => bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
              (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (x, y)).2)
              (normalizedParamDensity g Φ) (T x) a
            let φ := normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))
            (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o x
              (bundleGaussianPolynomial 4 φ
                (C (f.continuousLinearMapAt ℝ x
                  (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))) 2 t x)
              ![b (pairLeft i), b (pairRight i)]) = metricSignatureDensity4 g o x := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, -, -, -, -, -, -, -, -, -, -, -, T, -, hgerm,
    -, hagree, hnorm, -, -⟩ := exists_joint_radial_twoForm_heat_parametrix g e f hc hcf
  refine ⟨S, hS, hcS, r, hr, χ, hs, T, hgerm, fun x hx b hON hpos t ht => ?_⟩
  let Φ : Euclidean4 → M := fun v => expMap g x (e.symmL ℝ x v)
  let C := fun a => bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (x, y)).2)
    (normalizedParamDensity g Φ) (T x) a
  let φ := normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))
  let α := fun i : Fin 6 => elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  have hval (i : Fin 6) (k : ℕ) :
      C (f.continuousLinearMapAt ℝ x (α i)) k x = radialHeatCoefficientSection g x k (α i) x := by
    have h := (hagree x hx (f.continuousLinearMapAt ℝ x (α i)) k).self_of_nhds
    rw [f.symmL_continuousLinearMapAt (hSef hx).2] at h
    exact h
  have hpoly (i : Fin 6) : bundleGaussianPolynomial 4 φ
      (C (f.continuousLinearMapAt ℝ x (α i))) 2 t x =
        bundleGaussianPolynomial 4 φ (fun j => radialHeatCoefficientSection g x j (α i)) 2 t x := by
    simp only [bundleGaussianPolynomial]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [hval i k]
  have hsum : (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o x
      (bundleGaussianPolynomial 4 φ (C (f.continuousLinearMapAt ℝ x (α i))) 2 t x)
      ![b (pairLeft i), b (pairRight i)]) =
      ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o x
        (bundleGaussianPolynomial 4 φ (fun j => radialHeatCoefficientSection g x j (α i)) 2 t x)
        ![b (pairLeft i), b (pairRight i)] := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hpoly i]
  exact hsum.trans (radialHeatCoefficientSection_gaussian_two_hodgeStar_trace g o x
    ((e.symmL ℝ x) '' Metric.ball 0 (2 * r)) b hON hpos (hnorm x hx) t ht)
end Signature
