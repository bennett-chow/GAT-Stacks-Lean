/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerKernelLimit
import RicciFlow.VolumeDichotomy.KernelEmbeddedDensity
import RicciFlow.VolumeDichotomy.KernelBufferTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ChartGramContinuity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity

/-! # Compact-time tightness and distance buffers on the actual shrinker rows -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One fixed reference volume works for every model kernel and spatial
test on a measurable set. Positivity gives equality of the real densities. -/
theorem IsMinimalConjugateDensity.test_integral
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M} {k : ℝ → M → ℝ}
    {ν : ℝ → Measure M} (H : IsMinimalConjugateDensity G l h p ν k)
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) M) (s : ℝ) (hs : s ∈ Ioo l h) (w : M → ℝ)
    {C : Set M} (hC : MeasurableSet C) :
    (∫ x in C, w x ∂ν s) = ∫ x in C, w x * (k s x * riemannianVolumeDensity R (G s) x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M R := by
  let J := riemannianVolumeDensity R (G s)
  have hcont := (H.fundamental.continuous_slice hs).mul (riemannianVolumeDensity_contMDiff R
    (G s)).continuous
  let ρ := fun x => (k s x * J x).toNNReal
  have hρ (x) : (ρ x : ℝ) = k s x * J x :=
    Real.coe_toNNReal _ (mul_nonneg (H.fundamental.positive s hs x).le
      (riemannianVolumeDensity_pos R (G s) x).le)
  have he : ν s = (riemannianVolumeMeasure 𝓘(ℝ, E) M R).withDensity
      (fun x => (ρ x : ℝ≥0∞)) := by
    rw [← H.represents s hs,riemannianVolumeMeasure_eq_withDensity R (G s),
      ← withDensity_mul _
        ((riemannianVolumeDensity_contMDiff R (G s)).continuous.measurable.ennreal_ofReal)
        ((H.fundamental.continuous_slice hs).measurable.ennreal_ofReal)]
    congr 1
    funext x
    change ENNReal.ofReal (J x) * ENNReal.ofReal (k s x) = ENNReal.ofReal (k s x * J x)
    rw [mul_comm,ENNReal.ofReal_mul (H.fundamental.positive s hs x).le]
  rw [he,kernel_setIntegral_withDensity _ ρ
    ((continuous_real_toNNReal.comp hcont).measurable) w hC]
  simp only [hρ,J]

/-- The positive model kernel has a single high-mass compact and a single
relatively compact distance buffer throughout any fixed strict-past time
interval. The buffer can also contain any prescribed compact, for instance
the support of a cutoff or the image of the central chart. -/
theorem exists_canonical_pole_kernel_buffer
    [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [ConnectedSpace M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hprob : ∀ x t, IsProbabilityMeasure (μ x t)) (hmin : HasMinimalRescaledPoleKernels hn μ)
    (q h : ℝ) (hq : 0 < q) (hh : h < q) {a b : ℝ} (hb : b < h)
    (p : M) (C : Set M) (hC : IsCompact C) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ K U : Set M, IsCompact K ∧ IsOpen U ∧ IsCompact (closure U) ∧ K ⊆ U ∧ C ⊆ U ∧ p ∈ U ∧
      (∀ s ∈ Icc a b, (transportedPoleMeasure hn μ q h p s).real Kᶜ < ε) ∧
      (∀ s ∈ Icc a b, ∀ z ∈ K, ∀ y ∉ U, ENNReal.ofReal R <
        riemannianEDistOf (localSignScaledMetric hn q hq s) z y) := by
  let ν := transportedPoleMeasure hn μ q h p
  let G := localSignScaledMetric hn q hq
  let : ∀ t, IsProbabilityMeasure (ν t) := transportedPoleMeasure_probability hn μ hprob q h p
  let l := min a h - 1
  have hl : l < h := by dsimp [l]; linarith [min_le_right a h]
  have hwin : Icc a b ⊆ Ioo l h := fun t ht => ⟨by dsimp [l]; linarith [min_le_left a h,ht.1],
    ht.2.trans_lt hb⟩
  obtain ⟨k,hk⟩ := hmin q l h hq hl hh p
  have hG := scalarBlowupMetric_isSolutionOn hn hq (RealTimeInterval.infiniteOpen q 0 hq)
    (fun _ hs => hs)
  have hsub (t : ℝ) (ht : t ∈ Icc a b) : t < q := ht.2.trans_lt (hb.trans hh)
  have hmetric : tensor0SFamilyContinuousOnSet 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, E)) (G t) x) :=
    hG.smoothMetric.metricTensor_cont.mono (fun _ ht => hsub _ ht)
  have hd := riemannianVolumeDensity_family_continuousOn g G hmetric.continuousOn_chartGram
  let v (t : ℝ) (x : M) := k t x * riemannianVolumeDensity g (G t) x
  have hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) :=
    (hk.fundamental.smooth.continuousOn.mono (prod_mono hwin Subset.rfl)).mul hd
  let m := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsLocallyFiniteMeasure m := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hmass (D : Set M) (hD : IsCompact D) : ContinuousOn (fun t => (ν t).real D) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hparam : Continuous (Function.uncurry (fun (s : Icc a b) (x : M) => v s x)) :=
      hv.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
        (fun y => ⟨y.1.2,mem_univ _⟩)
    have hI := continuous_parametric_integral_of_continuous (μ := m) hparam hD
    apply hI.congr
    intro t
    have h := hk.test_integral g t (hwin t.2) (fun _ => 1) hD.measurableSet
    change (∫ x in D, k t x * riemannianVolumeDensity g (G t) x ∂m) = (ν t).real D
    simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using h.symm
  obtain ⟨i,hi⟩ := compact_exhaustion_captures_kernel_mass_uniformly ν (compactCovering M)
    (isCompact_compactCovering M) (fun _ _ h => compactCovering_subset M h)
    (iUnion_compactCovering M)
      isCompact_Icc (fun n => hmass _ (isCompact_compactCovering M n)) hε
  let K := compactCovering M i
  have hK : IsCompact K := isCompact_compactCovering M i
  obtain ⟨U,hU,hcl,hKU,hdist⟩ := exists_time_uniform_riemannian_buffer G a b hmetric
    (fun t ht => scalarBlowupMetric_complete hn hq (hsub t ht)) (K ∪ C ∪ {p})
    ((hK.union hC).union isCompact_singleton) p hR
  exact ⟨K,U,hK,hU,hcl,fun _ hz => hKU (Or.inl (Or.inl hz)),
    fun _ hz => hKU (Or.inl (Or.inr hz)),hKU (Or.inr rfl),hi,
    fun s hs z hz => hdist s hs z (Or.inl (Or.inl hz))⟩

end RicciFlow.VolumeDichotomy

