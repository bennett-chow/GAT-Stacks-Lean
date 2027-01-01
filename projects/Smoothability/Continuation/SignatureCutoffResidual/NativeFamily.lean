import Continuation.SignatureResidualIteration.Parametrix
import Continuation.DiracGaussianCutoff.CutoffExists
import Continuation.DiracGaussianCutoff.BundleSupport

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
  [CompactSpace M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

omit [T2Space M] [CompactSpace M] [I.Boundaryless]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem drop_middle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContMDiff ((I.prod 𝓘(ℝ, F)).prod I) (I.prod I) ∞
      (fun z : (M × F) × M => (z.1.1, z.2)) :=
  contMDiff_fst.fst.prodMk contMDiff_snd

/-- The same actual local signature parametrix admits smooth cutoffs equal to one near
any closed set inside its common target. All cut-off coefficient families and every finite
time-slice Gaussian polynomial are globally smooth. All original germs and local bounds remain. -/
theorem exists_joint_cutoff_twoForm_heat_parametrix (g : SmoothRiemannianMetric I M)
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
          ∀ K₀ : Set (M × M), IsClosed K₀ → K₀ ⊆ χ.target →
            ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
              (∀ᶠ q in 𝓝ˢ K₀, η q = 1) ∧ tsupport η ⊆ χ.target ∧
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
              ∀ N : ℕ, ∀ t : ℝ,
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
                          (normalizedParamDensity g (Φ z.1.1)) (T z.1.1) z.1.2) N t z.2)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hbound, hformula⟩ :=
    exists_joint_radial_twoForm_heat_parametrix_iterate_bound g e f hc hcf
  refine ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hbound, hformula, ?_⟩
  intro K₀ hK₀ hKχ
  obtain ⟨η, hηone, hηsupp, hηrange⟩ :=
    exists_contMDiffMap_one_nhds_tsupport_subset (I.prod I) hK₀ χ.open_target hKχ
      (n := (⊤ : ℕ∞))
  let D : Set ((M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M) := {z | (z.1.1, z.2) ∈ χ.target}
  have hp : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) (I.prod I) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) := drop_middle
  have hD : IsOpen D := χ.open_target.preimage hp.continuous
  have hη : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => η (z.1.1, z.2)) :=
    η.contMDiff.comp hp
  have hsupport : tsupport
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => η (z.1.1, z.2)) ⊆ D := by
    intro z hz
    by_contra hzD
    have hzη : (z.1.1, z.2) ∉ tsupport η := fun h => hzD (hηsupp h)
    have heq := (notMem_tsupport_iff_eventuallyEq.mp hzη).comp_tendsto
      (hp.continuous.continuousAt (x := z))
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hz
  refine ⟨η, hηone, hηsupp, hηrange, ?_, ?_⟩
  · intro n
    exact hη.contMDiffOn.smul_totalSpace_of_tsupport (hC n) hD hsupport contMDiff_snd
  · intro N t
    have he : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
          normalPhase z.1.1 ((e.symmL ℝ z.1.1) '' Metric.ball 0 (2 * r)) z.2) D :=
      hphase.comp (f := fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2))
        hp.contMDiffOn (fun _ hz => hz)
    have hsum := (contMDiff_snd.contMDiffOn (s := D)).sum_bundle
      (V := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (Finset.range (N + 1))
      (fun k _ => (contMDiffOn_const (c := t ^ k)).smul_totalSpace (hC k))
    have hG := (contMDiffOn_const (c := (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mul
      (Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * t)))
    have hgauss := hG.smul_totalSpace hsum
    exact hη.contMDiffOn.smul_totalSpace_of_tsupport hgauss hD hsupport contMDiff_snd

end IndexTheory
