import Continuation.SignatureJointBounds.GaussianBound
import Continuation.SignatureJointResidual.Parametrix

/-! Uniform compact-family residual bounds for the actual common-chart signature parametrix. -/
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
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The actual joint signature parametrix has uniform residual bounds on each compact
subset of its common chart and each bounded set of initial model forms. The bound retains
its exact dimensional time exponent and exponential phase, and all original geometric data. -/
theorem exists_joint_radial_twoForm_heat_parametrix_bound (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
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
          (∀ K : Set (M × M), IsCompact K → K ⊆ χ.target → ∀ R : ℝ, ∀ N : ℕ,
            ∃ A ≥ 0, ∀ z ∈ K, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ R → ∀ t > 0,
              let φ := normalPhase z.1 ((e.symmL ℝ z.1) '' Metric.ball 0 (2 * r))
              let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                (metricTwoFormCurvaturePotential g) (Φ z.1) (fun y => (χ.symm (z.1, y)).2)
                (normalizedParamDensity g (Φ z.1)) (T z.1) a
              let P := bundleGaussianPolynomial (Module.finrank ℝ E) φ C N
              let v := deriv (fun s => P s z.2) t -
                (rawBundleConnLap g ((LeviCivita g).alternating 2) (P t) z.2 -
                  metricTwoFormCurvaturePotential g z.2 (P t z.2))
              (twoFormMetricData g z.2).inner v v ≤
                A * t ^ (2 * N - (Module.finrank ℝ E : ℝ)) * Real.exp (-φ z.2 / t)) ∧
          ∀ x ∈ S, ∀ v ∈ Metric.ball (0 : E) (2 * r), ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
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
                    metricTwoFormCurvaturePotential g (Φ x v) (C N (Φ x v))) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hformula⟩ :=
    exists_joint_radial_twoForm_heat_parametrix g e f hc hcf
  refine ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, ?_, hformula⟩
  intro K hK hKD R N
  let D : Set ((M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M) := {z | (z.1.1, z.2) ∈ χ.target}
  let F : ((M × M) × (E [⋀^Fin 2]→L[ℝ] ℝ)) → (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M :=
    fun z => ((z.1.1, z.2), z.1.2)
  let K' := F '' (K ×ˢ Metric.closedBall 0 R)
  have hD : IsOpen D := χ.open_target.preimage (continuous_fst.fst.prodMk continuous_snd)
  have hK' : IsCompact K' := (hK.prod (isCompact_closedBall 0 R)).image
    ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  have hsub : K' ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKD hz.1
  let C := fun (p : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) =>
    bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
      (metricTwoFormCurvaturePotential g) (Φ p.1) (fun y => (χ.symm (p.1, y)).2)
      (normalizedParamDensity g (Φ p.1)) (T p.1) p.2 N
  let φ := fun (p : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) =>
    normalPhase p.1 ((e.symmL ℝ p.1) '' Metric.ball 0 (2 * r))
  obtain ⟨A, hA, hbound⟩ := exists_compact_bound_twoForm_gaussian_source g hD
    (σ := C) (hC N) hK' hsub φ N
  refine ⟨A, hA, ?_⟩
  rintro ⟨x, q⟩ hxq a ha t ht
  have htarget := hKD hxq
  have hinv := χ.map_target htarget
  have hbase := hb (x, q) htarget
  have he : χ.symm (x, q) = (x, (χ.symm (x, q)).2) := Prod.ext hbase rfl
  have hsrc : (x, (χ.symm (x, q)).2) ∈ χ.source := by
    rw [← he]
    exact hinv
  have hpair := hs ▸ hsrc
  have hforward : Φ x (χ.symm (x, q)).2 = q := by
    have h := χ.right_inv htarget
    rw [he, hf _ hsrc] at h
    exact congrArg Prod.snd h
  have hres := (hformula x hpair.1 (χ.symm (x, q)).2 hpair.2 a).2 N t ht
  have hbound' := hbound ((x, a), q)
    ⟨((x, q), a), ⟨hxq, mem_closedBall_zero_iff.mpr ha⟩, rfl⟩ t ht
  dsimp only
  dsimp only [C, φ] at hbound'
  have hh : ∀ y : M, y = q →
      let C' := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
        (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
        (normalizedParamDensity g (Φ x)) (T x) a
      let φ' := normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))
      let P := bundleGaussianPolynomial (Module.finrank ℝ E) φ' C' N
      (deriv (fun s => P s y) t -
        (rawBundleConnLap g ((LeviCivita g).alternating 2) (P t) y -
          metricTwoFormCurvaturePotential g y (P t y)) =
        (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-φ' y / (2 * t))) * t ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C' N) y -
            metricTwoFormCurvaturePotential g y (C' N y))) →
      (twoFormMetricData g q).inner
        (deriv (fun s => P s q) t -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (P t) q -
            metricTwoFormCurvaturePotential g q (P t q)))
        (deriv (fun s => P s q) t -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (P t) q -
            metricTwoFormCurvaturePotential g q (P t q))) ≤
        A * t ^ (2 * N - (Module.finrank ℝ E : ℝ)) * Real.exp (-φ' q / t) := by
    intro y hy
    dsimp only
    intro h
    subst y
    rw [h]
    exact hbound'
  exact hh _ hforward hres

end IndexTheory
