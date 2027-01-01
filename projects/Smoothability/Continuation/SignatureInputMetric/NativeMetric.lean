import Continuation.SignatureInputMetric.FrameComparison
import Continuation.SignatureCutoffResidual.NativeBound
import Continuation.SignatureCutoffResidual.GlobalBound
import Continuation.DiracGaussianDecay.PhasePositivity
import Continuation.DiracNormalPhase.Gradient

/-! Global residual bounds for bounded actual initial two-form metric energy. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The actual original signature coefficients admit a globally smooth cutoff near the
compact set of chosen centers. Its literal order-six residual has uniform squared bounds
`t^8`, `t^4`, and `1` through the second heat-operator power, over every endpoint and bounded
actual initial metric sublevel. The bound uses the original ordered tensor metric at both
ends; no coordinate-unit assumption is imposed on the initial form. -/
theorem exists_joint_cutoff_twoForm_heat_parametrix_metric_bound (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet)
    (hdim : Module.finrank ℝ E = 4) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∩ f.baseSet ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧
        (∀ z ∈ χ.source, χ z = (z.1, Φ z.1 z.2)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ χ χ.source ∧
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ χ.symm χ.target ∧
        (S ×ˢ Metric.closedBall 0 r ⊆ χ.source) ∧
        (∀ z ∈ χ.source, e.symmL ℝ z.1 z.2 ∈ expDomain g z.1) ∧
        (∀ q ∈ χ.target, (χ.symm q).1 = q.1) ∧
        (∀ q ∈ χ.target, q.2 ∈ f.baseSet) ∧
        (∀ x ∈ S, (x, x) ∈ χ.target ∧ χ.symm (x, x) = (x, 0)) ∧
        (∀ z ∈ χ.source, 0 < normalizedParamDensity g (Φ z.1) z.2) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun z => normalizedParamDensity g (Φ z.1) z.2) χ.source ∧
        (∀ x ∈ S, normalizedParamDensity g (Φ x) 0 = 1) ∧
        ∃ T : M → ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
            (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
          ContMDiffOn ((I.prod I).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
            (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun z => (⟨z.1.2, T z.1.1 z.1.2 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (χ.target ×ˢ univ) ∧
          (∀ x ∈ S, ∀ᶠ q in 𝓝 x, ∀ a,
            T x q a = radialTransportAlternatingSection g x (f.symmL ℝ x a) q) ∧
          (∀ n : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
            (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
              (⟨z.2, bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                (metricTwoFormCurvaturePotential g) (Φ z.1.1)
                (fun q => (χ.symm (z.1.1, q)).2) (normalizedParamDensity g (Φ z.1.1))
                (T z.1.1) z.1.2 n z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
                  (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
            {z | (z.1.1, z.2) ∈ χ.target}) ∧
          (∀ x ∈ S, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ, ∀ᶠ q in 𝓝 x,
            bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
              (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
              (normalizedParamDensity g (Φ x)) (T x) a n q =
            radialHeatCoefficientSection g x n (f.symmL ℝ x a) q) ∧
          (∀ x ∈ S, IsNormalDomain I M x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))) ∧
          ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
            (fun q : M × M => normalPhase q.1 ((e.symmL ℝ q.1) '' Metric.ball 0 (2 * r)) q.2)
            χ.target ∧
          (∀ K : Set (M × M), IsCompact K → K ⊆ χ.target → ∀ R T₀ : ℝ, ∀ N m : ℕ,
            ∃ A ≥ 0, ∀ z ∈ K, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ R →
            ∀ t ∈ Ioc 0 T₀, ∀ j ≤ m,
              let φ := normalPhase z.1 ((e.symmL ℝ z.1) '' Metric.ball 0 (2 * r))
              let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                (metricTwoFormCurvaturePotential g) (Φ z.1) (fun y => (χ.symm (z.1, y)).2)
                (normalizedParamDensity g (Φ z.1)) (T z.1) a
              let P := bundleGaussianPolynomial (Module.finrank ℝ E) φ C N
              let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
                metricTwoFormCurvaturePotential g x (ψ x)
              let v := ((L^[j]) (fun x => deriv (fun s => P s x) t - L (P t) x)) z.2
              (twoFormMetricData g z.2).inner v v ≤
                A * t ^ (2 * N - (Module.finrank ℝ E : ℝ) - 4 * j) * Real.exp (-φ z.2 / t)) ∧
          (∀ x ∈ S, ∀ v ∈ Metric.ball (0 : E) (2 * r), ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
            let φ := normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))
            let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
              (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
              (normalizedParamDensity g (Φ x)) (T x) a
            (∀ k : ℕ,
              ((LeviCivita g).alternating 2) (C k) (Φ x v) (mgradient I φ (Φ x v)) +
                ((k : ℝ) + (laplaceBeltrami I φ (Φ x v) - Module.finrank ℝ E) / 2) •
                  C k (Φ x v) =
                match k with
                | 0 => 0
                | j + 1 => rawBundleConnLap g ((LeviCivita g).alternating 2) (C j) (Φ x v) -
                  metricTwoFormCurvaturePotential g (Φ x v) (C j (Φ x v))) ∧
            ∀ N : ℕ, ∀ t > 0,
              let P := bundleGaussianPolynomial (Module.finrank ℝ E) φ C N
              deriv (fun s => P s (Φ x v)) t -
                  (rawBundleConnLap g ((LeviCivita g).alternating 2) (P t) (Φ x v) -
                    metricTwoFormCurvaturePotential g (Φ x v) (P t (Φ x v))) =
                (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                  Real.exp (-φ (Φ x v) / (2 * t))) * t ^ N) •
                  (rawBundleConnLap g ((LeviCivita g).alternating 2) (C N) (Φ x v) -
                    metricTwoFormCurvaturePotential g (Φ x v) (C N (Φ x v)))) ∧
          ∀ C₀ : Set M, IsCompact C₀ → C₀ ⊆ S →
            ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
              (∀ᶠ q in 𝓝ˢ ((fun x : M => (x, x)) '' C₀), η q = 1) ∧ tsupport η ⊆ χ.target ∧
              (∀ q, η q ∈ Icc 0 1) ∧
              (∀ n : ℕ, ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
                (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
                (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
                  TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
                    (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2
                    (η (z.1.1, z.2) • bundleHeatCoefficientInCoordinates g
                      ((LeviCivita g).alternating 2) (metricTwoFormCurvaturePotential g)
                      (Φ z.1.1) (fun q => (χ.symm (z.1.1, q)).2)
                      (normalizedParamDensity g (Φ z.1.1)) (T z.1.1) z.1.2 n z.2))) ∧
              (∀ N : ℕ, ∀ t : ℝ,
                ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
                  (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
                  (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
                    TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
                      (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2
                      (η (z.1.1, z.2) • bundleGaussianPolynomial (Module.finrank ℝ E)
                        (normalPhase z.1.1 ((e.symmL ℝ z.1.1) '' Metric.ball 0 (2 * r)))
                        (bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                          (metricTwoFormCurvaturePotential g) (Φ z.1.1)
                          (fun q => (χ.symm (z.1.1, q)).2)
                          (normalizedParamDensity g (Φ z.1.1)) (T z.1.1) z.1.2) N t z.2))) ∧
              ∀ r₀ : ℝ, ∃ A ≥ 0, ∀ x ∈ C₀,
                ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
                  (twoFormMetricData g x).inner a a ≤ r₀ →
                ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q : M, ∀ j ≤ 2,
                  let φ := normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))
                  let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                    (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
                    (normalizedParamDensity g (Φ x)) (T x) (f.continuousLinearMapAt ℝ x a)
                  let L := fun ψ y => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ y -
                    metricTwoFormCurvaturePotential g y (ψ y)
                  let Q := fun u y => η (x, y) •
                    bundleGaussianPolynomial (Module.finrank ℝ E) φ C 6 u y
                  let v := ((L^[j]) (fun y => deriv (fun u => Q u y) t - L (Q t) y)) q
                  (twoFormMetricData g q).inner v v ≤ A * t ^ (8 - 4 * j) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hbound, hformula, hcut⟩ :=
    exists_joint_cutoff_twoForm_heat_parametrix_global_bound g e f hc hcf hdim
  refine ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hbound, hformula, ?_⟩
  intro C₀ hC₀ hC₀S
  obtain ⟨η, hηone, hηsupp, hηrange, hηcoeff, hηgauss, hglobal⟩ := hcut C₀ hC₀ hC₀S
  refine ⟨η, hηone, hηsupp, hηrange, hηcoeff, hηgauss, ?_⟩
  intro r₀
  obtain ⟨R, _, hR⟩ := exists_compact_twoForm_sublevel_chart_bound g f hC₀
    (fun x hx => (hSef (hC₀S hx)).2) r₀
  obtain ⟨A, hA, h⟩ := hglobal R
  refine ⟨A, hA, ?_⟩
  intro x hx a ha t ht q j hj
  exact h x hx (f.continuousLinearMapAt ℝ x a) (hR x hx a ha) t ht q j hj

end IndexTheory
