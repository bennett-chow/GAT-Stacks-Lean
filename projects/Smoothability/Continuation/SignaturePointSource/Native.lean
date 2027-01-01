import Continuation.SignatureResidualGraphDuhamel.Single
import Continuation.SignaturePointSource.Centers
import Continuation.SignaturePointSource.Pairing

/-! Fixed-test initial mass and graph error for the very same order-six column. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory
open IndexTheory.Analysis
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E4)).finiteDimensional_of_finite

open MeasureTheory
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The native order-six Gaussian, its fixed-test mass and its shifted-square graph
correction for a single coefficient sequence and a single source vector. -/
def TwoFormPointSourceColumn (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (B : ℝ) (c : M) (η φ : M → ℝ) (C : ℕ → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∃ P : ℝ → DifferentialForm I M 2,
    (∀ t y, P t y = η y •
      bundleGaussianPolynomial (Module.finrank ℝ E4) φ C 6 t y) ∧
    (∀ ζ : DifferentialForm I M 2,
      Tendsto (fun t : ℝ => ∫ y, (twoFormMetricData g y).inner (ζ y) (P t y)
        ∂riemannianVolumeMeasure I M g) (𝓝[>] 0)
        (𝓝 ((twoFormMetricData g c).inner (ζ c) a))) ∧
    let A := Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal)
    let j := smoothFormToAlternatingL2 g 2
    let b := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
    ∀ ε t : ℝ, 0 < ε → ε ≤ t → t ≤ 1 →
      ∃ z : (tensorL2AlternatingProjection g 2).range,
        (twoFormCurvatureShiftedResolvent g ^ 2) z =
          twoFormHeatSemigroup g o (t - ε) (j (P ε)) - j (P t) ∧
        ‖z‖ ≤ (A * (1 + 2 * |b| + b ^ 2)) * (t - ε)

private theorem mass_of_normal_column (g : SmoothRiemannianMetric I M) (c : M)
    (D : Set (TangentSpace I c)) (V : Set M) (hV : IsOpen V) (η : M → ℝ)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) (hsupp : tsupport η ⊆ V)
    (a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ)
    (C : ℕ → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ k : ℕ, ContMDiffOn I (I.prod 𝓘(ℝ, E4 [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E4 [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y (C k y)) V)
    (h0 : η c • C 0 c = a) (P : ℝ → DifferentialForm I M 2) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M c D → V ⊆ riemannianExp I M c '' D →
    (∀ t y, P t y = η y • bundleGaussianPolynomial (Module.finrank ℝ E4)
      (normalPhase c D) C 6 t y) →
    ∀ ζ : DifferentialForm I M 2, Tendsto (fun t : ℝ => ∫ y,
      (twoFormMetricData g y).inner (ζ y) (P t y) ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 ((twoFormMetricData g c).inner (ζ c) a)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hn hVD hP ζ
  have hlim := tendsto_cutoffGaussian_twoForm_pairing g c D η C 6 a ζ h0
    (fun k _ => hη.contMDiffOn.smul_totalSpace_of_tsupport (hC k) hV hsupp contMDiff_id)
    hn (hsupp.trans hVD)
  apply hlim.congr'
  exact Eventually.of_forall (fun t => integral_congr_ae <| Eventually.of_forall (fun y => by
    simp only [hP, finrank_euclideanSpace_fin, Nat.cast_ofNat]))

private theorem pointSourceColumn_of_normal (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (B : ℝ) (hB : 0 ≤ B) (c : M) (D : Set (TangentSpace I c))
    {V : Set M} (hV : IsOpen V) (η : M → ℝ) (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hsupp : tsupport η ⊆ V) (a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ)
    (C : ℕ → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ k : ℕ, ContMDiffOn I (I.prod 𝓘(ℝ, E4 [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E4 [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y (C k y)) V)
    (h0 : η c • C 0 c = a) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let φ := normalPhase (I := I) c D
    let Q := fun t y => η y • bundleGaussianPolynomial (Module.finrank ℝ E4) φ C 6 t y
    IsNormalDomain I M c D → V ⊆ riemannianExp I M c '' D →
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ V →
    (∀ t : ℝ, ContMDiff I (I.prod 𝓘(ℝ, E4 [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E4 [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y (Q t y))) →
    (∀ s ∈ Ioc (0 : ℝ) 1, ∀ k ≤ 2, ∀ y,
      let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
        metricTwoFormCurvaturePotential g x (ψ x)
      let v := ((L^[k]) (fun x => deriv (fun t => Q t x) s - L (Q s) x)) y
      (twoFormMetricData g y).inner v v ≤ B * s ^ (8 - 4 * k)) →
    TwoFormPointSourceColumn g o B c η φ C a := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hn hVD hφ hQ hbound
  obtain ⟨P, _, hP, _, _, hcor⟩ := cutoff_twoFormGaussian_graph_duhamel_of_pointwise_bounds g o
    hV hφ hη hsupp C (fun k _ => hC k) hQ B hB hbound
  refine ⟨P, hP, mass_of_normal_column g c D V hV η hη hsupp a C hC h0 P hn hVD hP, ?_⟩
  dsimp only
  intro ε t hε hεt ht
  obtain ⟨z, hz, _, hnorm, _⟩ := hcor ε t hε hεt ht
  exact ⟨z, hz, hnorm⟩

/-- The selected order-six Gaussian columns recover the native point mass against every
fixed smooth test. The same columns have a uniform shifted-square graph correction. -/
theorem exists_uniform_center_twoForm_point_source_graph
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let e := fun p : M => trivializationAt E4 (TangentSpace I) p
    let f := fun p : M => trivializationAt (E4 [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) p
    ∃ B ≥ 0, ∀ c : M,
    ∃ p : M, ∃ r > 0, ∃ χ : OpenPartialHomeomorph (M × E4) (M × M),
      ∃ T : M → ∀ q, (E4 [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        let Φ := fun v => expMap g c ((e p).symmL ℝ c v)
        let C := fun a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ =>
          bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
            (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (c, y)).2)
            (normalizedParamDensity g Φ) (T c) ((f p).continuousLinearMapAt ℝ c a)
        let φ := normalPhase c (((e p).symmL ℝ c) '' Metric.ball 0 (2 * r))
        IsNormalDomain I M c (((e p).symmL ℝ c) '' Metric.ball 0 (2 * r)) ∧
        η (c, c) = 1 ∧ tsupport η ⊆ χ.target ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ, ∀ᶠ y in 𝓝 c,
          η (c, y) • C a n y = radialHeatCoefficientSection g c n a y) ∧
        ∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, (twoFormMetricData g c).inner a a ≤ 1 →
          TwoFormPointSourceColumn g o B c (fun y => η (c, y)) φ (C a) a := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨B, hB, h⟩ := exists_uniform_center_twoForm_normal_image_residual_bound
    g o.dimension_eq
  refine ⟨B, hB, ?_⟩
  intro c
  obtain ⟨p, r, hr, χ, T, η, hn, himage, hηone, hsupp, hφ, hC, hgerm, hQ, hbound⟩ := h c
  refine ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hgerm, ?_⟩
  intro a ha
  let e := trivializationAt E4 (TangentSpace I) p
  let f := trivializationAt (E4 [⋀^Fin 2]→L[ℝ] ℝ)
    (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) p
  let Φ := fun v => expMap g c (e.symmL ℝ c v)
  let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (c, y)).2)
    (normalizedParamDensity g Φ) (T c) (f.continuousLinearMapAt ℝ c a)
  have hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => η (c, y)) :=
    η.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hsupport : tsupport (fun y : M => η (c, y)) ⊆ {y | (c, y) ∈ χ.target} := by
    intro y hy
    by_contra hnot
    have hnots : (c, y) ∉ tsupport η := fun hs => hnot (hsupp hs)
    have heq := (notMem_tsupport_iff_eventuallyEq.mp hnots).comp_tendsto
      ((continuous_const.prodMk continuous_id).continuousAt (x := y))
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hy
  have hU : IsOpen {y : M | (c, y) ∈ χ.target} :=
    χ.open_target.preimage (continuous_const.prodMk continuous_id)
  have h0 : η (c, c) • C 0 c = a := by
    simpa only [radialHeatCoefficientSection_zero, radialHeatLeadingSection_center] using
      (hgerm a 0).self_of_nhds
  exact pointSourceColumn_of_normal g o B hB c ((e.symmL ℝ c) '' Metric.ball 0 (2 * r))
    hU (fun y => η (c, y)) hη hsupport a C (hC a) h0 hn himage hφ (hQ a 6)
    (fun s hs k hk y => hbound a ha s hs y k hk)

end IndexTheory
