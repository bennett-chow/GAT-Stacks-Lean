import Continuation.SignatureInputMetric.All

/-! Consumers of actual initial metric bounds and compact two-form metric disks. -/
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
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ, ∀ᶠ q in 𝓝 c,
          η (c, q) • bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
            (metricTwoFormCurvaturePotential g) (Φ c) (fun y => (χ.symm (c, y)).2)
            (normalizedParamDensity g (Φ c)) (T c) (f.continuousLinearMapAt ℝ c a) n q =
              radialHeatCoefficientSection g c n a q) ∧
        ∃ A ≥ 0, ∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ,
          (twoFormMetricData g c).inner a a ≤ 1 →
          ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q : M, ∀ j ≤ 2,
            let φ := normalPhase c ((e.symmL ℝ c) '' Metric.ball 0 (2 * r))
            let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
              (metricTwoFormCurvaturePotential g) (Φ c) (fun y => (χ.symm (c, y)).2)
              (normalizedParamDensity g (Φ c)) (T c) (f.continuousLinearMapAt ℝ c a)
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
    exists_joint_cutoff_twoForm_heat_parametrix_metric_bound g e f hc hcf hdim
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
    filter_upwards [hηc, hagree c hcS (f.continuousLinearMapAt ℝ c a) n] with q hq hCq
    rw [hq, one_smul, hCq, f.symmL_continuousLinearMapAt hcf]
  · obtain ⟨A, hA, h⟩ := hglobal 1
    refine ⟨A, hA, ?_⟩
    intro a ha t ht q j hj
    exact h c (mem_singleton c) a ha t ht q j hj

omit [I.Boundaryless] in
-- Actual unit disks are compact and contain the zero form over every center.
example (g : SmoothRiemannianMetric I M) (x : M) :
    IsCompact {z : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) |
        (twoFormMetricData g z.proj).inner z.2 z.2 ≤ 1} ∧
      (twoFormMetricData g x).inner 0 0 ≤ 1 := by
  exact ⟨isCompact_twoFormMetric_sublevel g 1, by simp [MetricFiberData.inner]⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
-- The allowed real sublevel parameter does not assert existence at negative energy.
example (g : SmoothRiemannianMetric I M) {r : ℝ} (hr : r < 0) :
    {z : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) |
        (twoFormMetricData g z.proj).inner z.2 z.2 ≤ r} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact (not_le_of_gt hr) (((twoFormMetricData g z.proj).inner_nonneg z.2).trans hz)

end IndexTheory
