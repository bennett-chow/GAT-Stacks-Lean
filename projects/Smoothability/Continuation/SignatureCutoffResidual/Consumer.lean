import Continuation.SignatureCutoffResidual.All
import Continuation.DiracNormalPhase.Gradient
import Continuation.DiracGaussianDecay.PhasePositivity

/-! Consumers of the actual cutoff residual bounds, smoothness and support. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open DifferentialGeometry.Tensor0SBundle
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

-- An actual center has the original coefficient germs and uniform endpoint graph bounds.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet)
    (hdim : Module.finrank ℝ E = 4) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
    ∃ r > 0, ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
      ∃ T : M → ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        η (c, c) = 1 ∧ tsupport η ⊆ χ.target ∧
        (∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ, ∀ᶠ q in 𝓝 c,
          η (c, q) • bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
            (metricTwoFormCurvaturePotential g) (Φ c) (fun y => (χ.symm (c, y)).2)
            (normalizedParamDensity g (Φ c)) (T c) a n q =
              radialHeatCoefficientSection g c n (f.symmL ℝ c a) q) ∧
        ∃ A ≥ 0, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ 1 →
          ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q : M, ∀ j ≤ 2,
            let φ := normalPhase c ((e.symmL ℝ c) '' Metric.ball 0 (2 * r))
            let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
              (metricTwoFormCurvaturePotential g) (Φ c) (fun y => (χ.symm (c, y)).2)
              (normalizedParamDensity g (Φ c)) (T c) a
            let L := fun ψ y => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ y -
              metricTwoFormCurvaturePotential g y (ψ y)
            let Q := fun u y => η (c, y) •
              bundleGaussianPolynomial (Module.finrank ℝ E) φ C 6 u y
            let v := ((L^[j]) (fun y => deriv (fun u => Q u y) t - L (Q t) y)) q
            (twoFormMetricData g q).inner v v ≤ A * t ^ (8 - 4 * j) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hbound, hformula, hcut⟩ :=
    exists_joint_cutoff_twoForm_heat_parametrix_global_bound g e f hc hcf hdim
  obtain ⟨η, hηone, hηsupp, hηrange, hηcoeff, hηgauss, hglobal⟩ :=
    hcut {c} isCompact_singleton (by intro x hx; rcases mem_singleton_iff.mp hx with rfl; exact hcS)
  have hcc : (c, c) ∈ (fun x : M => (x, x)) '' ({c} : Set M) :=
    ⟨c, mem_singleton c, rfl⟩
  have hnear : ∀ᶠ q in 𝓝 (c, c), η q = 1 :=
    hηone.filter_mono (nhds_le_nhdsSet hcc)
  refine ⟨r, hr, χ, T, η, hnear.self_of_nhds, hηsupp, ?_, ?_⟩
  · intro a n
    have hηc : ∀ᶠ q in 𝓝 c, η (c, q) = 1 :=
      (show (fun q => η q) =ᶠ[𝓝 (c, c)] (fun _ => (1 : ℝ)) from hnear).comp_tendsto
        ((continuous_const.prodMk continuous_id).continuousAt (x := c))
    filter_upwards [hηc, hagree c hcS a n] with q hq hCq
    rw [hq, one_smul, hCq]
  · obtain ⟨A, hA, h⟩ := hglobal 1
    refine ⟨A, hA, ?_⟩
    intro a ha t ht q j hj
    exact h c (mem_singleton c) a ha t ht q j hj

omit [I.Boundaryless] [CompactSpace M] in
-- Joint regularity holds across the spatial cutoff, on the entire positive-time domain.
example (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {φ η : M → ℝ} (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) (hs : tsupport η ⊆ U)
    {a : ℕ → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (N j : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x (a k x)) U) :
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      metricTwoFormCurvaturePotential g x (ψ x)
    let Q := fun t x => η x • bundleGaussianPolynomial (Module.finrank ℝ E) φ a N t x
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2
        (((L^[j]) (fun x => deriv (fun u => Q u x) z.1 - L (Q z.1) x)) z.2))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have he : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => φ z.2)
      (Ioi (0 : ℝ) ×ˢ U) := hφ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have hsupport : tsupport (fun z : ℝ × M => η z.2) ∩ (Ioi (0 : ℝ) ×ˢ univ) ⊆
      Ioi (0 : ℝ) ×ˢ U := by
    intro z hz
    refine ⟨hz.2.1, hs ?_⟩
    by_contra h
    have heq := (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
      (continuous_snd.continuousAt (x := z))
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hz.1
  exact contMDiffOn_iterate_bundleCutoffGaussianResidual_partial g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) (metricTwoFormCurvaturePotential g).contMDiff
    (Module.finrank ℝ E) (isOpen_Ioi.prod hU) (isOpen_Ioi.prod isOpen_univ)
    (e := fun _ => φ) (τ := id) he contMDiffOn_fst (fun _ hz => hz.1)
    (η := fun z => η z.2) (hη.comp contMDiff_snd).contMDiffOn hsupport
    (a := fun k _ => a k) N (fun k hk =>
      (ha k hk).comp contMDiffOn_snd (fun _ hz => hz.2)) j

omit [I.Boundaryless] [CompactSpace M] in
-- Every original residual power has exactly zero tensor energy outside cutoff support.
example (g : SmoothRiemannianMetric I M) (η : M → ℝ)
    (Q : ℝ → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (t : ℝ) (j : ℕ)
    {q : M} (hq : q ∉ tsupport η) :
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      metricTwoFormCurvaturePotential g x (ψ x)
    let R := fun x => deriv (fun u => η x • Q u x) t - L (fun y => η y • Q t y) x
    let v := ((L^[j]) R) q
    (twoFormMetricData g q).inner v v = 0 := by
  have h := iterate_bundleHeatResidual_eq_zero_of_notMem_tsupport g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) (metricTwoFormCurvaturePotential g).contMDiff η Q t j hq
  dsimp only
  rw [h]
  simp only [MetricFiberData.inner, map_zero]

end IndexTheory
