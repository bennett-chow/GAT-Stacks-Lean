import Continuation.SignatureUniformCenters.CompactUniform
import Continuation.SignatureInputMetric.NativeMetric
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

/-- One nonnegative constant controls the original order-six cutoff residual through its
second heat-operator power at every center and endpoint, for all actual unit-metric inputs.
The selected local parametrices retain their original coefficient germs and spatial
regularity. Selection across the finite center cover is not claimed to be jointly smooth. -/
theorem exists_uniform_center_twoForm_cutoff_residual_bound
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let e := fun p : M => trivializationAt E (TangentSpace I) p
    let f := fun p : M => trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) p
    ∃ A ≥ 0, ∀ c : M,
    ∃ p : M, ∃ r > 0, ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
      ∃ T : M → ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        let Φ := fun v => expMap g c ((e p).symmL ℝ c v)
        let C := fun a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ =>
          bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
            (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (c, y)).2)
            (normalizedParamDensity g Φ) (T c) ((f p).continuousLinearMapAt ℝ c a)
        let φ := normalPhase c (((e p).symmL ℝ c) '' Metric.ball 0 (2 * r))
        let U := {y | (c, y) ∈ χ.target}
        IsNormalDomain I M c (((e p).symmL ℝ c) '' Metric.ball 0 (2 * r)) ∧
        η (c, c) = 1 ∧ tsupport η ⊆ χ.target ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ,
          ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
              (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y (C a n y)) U) ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ, ∀ᶠ y in 𝓝 c,
          η (c, y) • C a n y = radialHeatCoefficientSection g c n a y) ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ N : ℕ, ∀ t : ℝ,
          ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
              (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y
              (η (c, y) • bundleGaussianPolynomial (Module.finrank ℝ E) φ (C a) N t y))) ∧
        ∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, (twoFormMetricData g c).inner a a ≤ 1 →
          ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q : M, ∀ j ≤ 2,
            let L := fun ψ y => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ y -
              metricTwoFormCurvaturePotential g y (ψ y)
            let Q := fun u y => η (c, y) •
              bundleGaussianPolynomial (Module.finrank ℝ E) φ (C a) 6 u y
            let v := ((L^[j]) (fun y => deriv (fun u => Q u y) t - L (Q t) y)) q
            (twoFormMetricData g q).inner v v ≤ A * t ^ (8 - 4 * j) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := fun p : M => trivializationAt E (TangentSpace I) p
  let f := fun p : M => trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
    (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) p
  let P : ℝ → M → Prop := fun A c =>
    ∃ p : M, ∃ r > 0, ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
      ∃ T : M → ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        let Φ := fun v => expMap g c ((e p).symmL ℝ c v)
        let C := fun a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ =>
          bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
            (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (c, y)).2)
            (normalizedParamDensity g Φ) (T c) ((f p).continuousLinearMapAt ℝ c a)
        let φ := normalPhase c (((e p).symmL ℝ c) '' Metric.ball 0 (2 * r))
        let U := {y | (c, y) ∈ χ.target}
        IsNormalDomain I M c (((e p).symmL ℝ c) '' Metric.ball 0 (2 * r)) ∧
        η (c, c) = 1 ∧ tsupport η ⊆ χ.target ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ,
          ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
              (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y (C a n y)) U) ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ, ∀ᶠ y in 𝓝 c,
          η (c, y) • C a n y = radialHeatCoefficientSection g c n a y) ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ N : ℕ, ∀ t : ℝ,
          ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
              (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y
              (η (c, y) • bundleGaussianPolynomial (Module.finrank ℝ E) φ (C a) N t y))) ∧
        ∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, (twoFormMetricData g c).inner a a ≤ 1 →
          ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q : M, ∀ j ≤ 2,
            let L := fun ψ y => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ y -
              metricTwoFormCurvaturePotential g y (ψ y)
            let Q := fun u y => η (c, y) •
              bundleGaussianPolynomial (Module.finrank ℝ E) φ (C a) 6 u y
            let v := ((L^[j]) (fun y => deriv (fun u => Q u y) t - L (Q t) y)) q
            (twoFormMetricData g q).inner v v ≤ A * t ^ (8 - 4 * j)
  change ∃ A ≥ 0, ∀ c : M, P A c
  apply exists_uniform_nonneg_of_eventually_monotone P
  · intro c A B hAB h
    obtain ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hC, hgerm, hQ, hbound⟩ := h
    refine ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hC, hgerm, hQ, ?_⟩
    intro a ha t ht q j hj
    exact (hbound a ha t ht q j hj).trans
      (mul_le_mul_of_nonneg_right hAB (pow_nonneg ht.1.le _))
  · intro b
    obtain ⟨S, hS, hbS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
      hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hbound, hformula, hcut⟩ :=
      exists_joint_cutoff_twoForm_heat_parametrix_metric_bound g (e b) (f b)
        (mem_baseSet_trivializationAt _ _ b) (mem_baseSet_trivializationAt _ _ b) hdim
    obtain ⟨K, hKn, hKc, hKS⟩ := exists_mem_nhds_isClosed_subset (hS.mem_nhds hbS)
    obtain ⟨η, hηone, hηsupp, hηrange, hηcoeff, hηgauss, hglobal⟩ := hcut K hKc.isCompact hKS
    obtain ⟨A, hA, hAglobal⟩ := hglobal 1
    refine ⟨A, hA, ?_⟩
    filter_upwards [hKn] with c hc
    have hdiag : (c, c) ∈ (fun x : M => (x, x)) '' K := ⟨c, hc, rfl⟩
    have hnear : (fun z => η z) =ᶠ[𝓝 (c, c)] (fun _ => (1 : ℝ)) :=
      hηone.filter_mono (nhds_le_nhdsSet hdiag)
    refine ⟨b, r, hr, χ, T, η, hnorm c (hKS hc), hnear.self_of_nhds, hηsupp, ?_,
      ?_, ?_, ?_, ?_⟩
    · exact hphase.comp (f := fun y : M => (c, y))
        (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => hy)
    · intro a n
      exact (hC n).comp (f := fun y : M => ((c, (f b).continuousLinearMapAt ℝ c a), y))
        (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => hy)
    · intro a n
      have hηc : ∀ᶠ y in 𝓝 c, η (c, y) = 1 := hnear.comp_tendsto
        ((continuous_const.prodMk continuous_id).continuousAt (x := c))
      filter_upwards [hηc, hagree c (hKS hc) ((f b).continuousLinearMapAt ℝ c a) n]
        with y hy hCy
      rw [hy, one_smul, hCy, (f b).symmL_continuousLinearMapAt (hSef (hKS hc)).2]
    · intro a N t
      exact (hηgauss N t).comp
        (f := fun y : M => ((c, (f b).continuousLinearMapAt ℝ c a), y))
        (contMDiff_const.prodMk contMDiff_id)
    · intro a ha t ht q j hj
      exact hAglobal c hc a ha t ht q j hj

end IndexTheory
