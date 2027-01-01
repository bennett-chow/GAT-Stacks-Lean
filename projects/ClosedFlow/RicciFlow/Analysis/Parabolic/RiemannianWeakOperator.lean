/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.ChartHeatAdjoint
import RicciFlow.Analysis.Parabolic.HeatAdjointCalculus
import RicciFlow.Analysis.Parabolic.WeakHeatLocality
import RicciFlow.Analysis.Integration.Measure.ChartFamily
import RicciFlow.Geometry.Coordinates.CompactTest
import RicciFlow.Analysis.Integration.Integral.CoordinateAdjoint

/-!
# From coordinate distributions to the actual evolving-volume weak inequality

The inverse Gram matrix, contracted Christoffel drift, chart density, canonical
volume measure, and heat adjoint all belong to the same smooth metric family.
No Ricci-flow equation, completeness, connectedness, positive dimension, or
regularity of the weak scalar beyond chartwise local integrability is assumed.

The proof inserts the positive density times a compact chart representative into
the coordinate inequality, proves all distributional pairings integrable, transports
them by the actual chart-density formula and Fubini, then uses finite spatial gluing.
Off the chart or outside the time set, local vanishing justifies the zero extension.
The conclusion retains almost-everywhere slice integrability explicitly.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem chart_adjoint_eq_zero_extension
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : IsOpen J)
    (hJreg : J ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u))
    (hus : tsupport (Function.uncurry u) ⊆ J ×ˢ univ)
    (a : M) {φ : ℝ × E → ℝ} (hφs : tsupport φ ⊆ J ×ˢ (extChartAt I a).target)
    (hφeq : ∀ t y, y ∈ (extChartAt I a).target → φ (t, y) = u t ((extChartAt I a).symm y))
    (c : ℝ) (p : ℝ × E) :
    let ρ := fun q : ℝ × E => chartDensityOnE (g q.1) a q.2
    let A := fun i j : Fin (Module.finrank ℝ E) =>
      fun q : ℝ × E => chartInvGramOnE (g q.1) a i j q.2
    let beta := fun k : Fin (Module.finrank ℝ E) => fun q : ℝ × E =>
      ∑ i, ∑ j, A i j q * chartChristoffel (g q.1) a i j k q.2;
    -(∑ i, ∑ j, fderiv ℝ (fderiv ℝ (fun q => A i j q * (ρ q * φ q)))
      p (0, chartModelBasis E j) (0, chartModelBasis E i)) -
      (∑ j, fderiv ℝ (fun q => beta j q * (ρ q * φ q))
        p (0, chartModelBasis E j)) -
      fderiv ℝ (fun q => ρ q * φ q) p (1, 0) - c * (ρ p * φ p) =
        (extChartAt I a).target.indicator (fun y =>
          chartDensity (g p.1) a ((extChartAt I a).symm y) *
            (heatAdjoint g u p.1 ((extChartAt I a).symm y) -
              c * u p.1 ((extChartAt I a).symm y))) p.2 := by
  classical
  intro ρ A beta
  let Ω := J ×ˢ (extChartAt I a).target
  by_cases hp : p ∈ Ω
  · have he : φ =ᶠ[𝓝 p] (fun q => u q.1 ((extChartAt I a).symm q.2)) := by
      filter_upwards [(hJ.prod (isOpen_extChartAt_target a)).mem_nhds hp] with q hq
      exact hφeq q.1 q.2 hq.2
    have hAe (i j : Fin (Module.finrank ℝ E)) :
        (fun q => A i j q * (ρ q * φ q)) =ᶠ[𝓝 p]
          (fun q => A i j q * (ρ q * u q.1 ((extChartAt I a).symm q.2))) := by
      filter_upwards [he] with q hq
      rw [hq]
    have hbe (j : Fin (Module.finrank ℝ E)) :
        (fun q => beta j q * (ρ q * φ q)) =ᶠ[𝓝 p]
          (fun q => beta j q * (ρ q * u q.1 ((extChartAt I a).symm q.2))) := by
      filter_upwards [he] with q hq
      rw [hq]
    have hte : (fun q => ρ q * φ q) =ᶠ[𝓝 p]
        (fun q => ρ q * u q.1 ((extChartAt I a).symm q.2)) := by
      filter_upwards [he] with q hq
      rw [hq]
    have ha := chart_heat_adjoint_eq hg hJ hJreg hu.contMDiffOn a hp
    change -(∑ i, ∑ j, fderiv ℝ (fderiv ℝ
      (fun q => A i j q * (ρ q * u q.1 ((extChartAt I a).symm q.2))))
        p (0, chartModelBasis E j) (0, chartModelBasis E i)) -
      (∑ j, fderiv ℝ (fun q => beta j q * (ρ q * u q.1 ((extChartAt I a).symm q.2)))
        p (0, chartModelBasis E j)) -
      fderiv ℝ (fun q => ρ q * u q.1 ((extChartAt I a).symm q.2)) p (1, 0) =
        ρ p * heatAdjoint g u p.1 ((extChartAt I a).symm p.2) at ha
    simp_rw [(fun i j => ((hAe i j).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)),
      (fun j => (hbe j).fderiv_eq (𝕜 := ℝ)), hte.fderiv_eq (𝕜 := ℝ)]
    rw [ha, indicator_of_mem hp.2, hφeq p.1 p.2 hp.2]
    change ρ p * heatAdjoint g u p.1 ((extChartAt I a).symm p.2) -
      c * (ρ p * u p.1 ((extChartAt I a).symm p.2)) =
        ρ p * (heatAdjoint g u p.1 ((extChartAt I a).symm p.2) -
          c * u p.1 ((extChartAt I a).symm p.2))
    ring
  · have hn : p ∉ tsupport φ := fun h => hp (hφs h)
    have he : φ =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hn
    have hAe (i j : Fin (Module.finrank ℝ E)) :
        (fun q => A i j q * (ρ q * φ q)) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [he] with q hq
      simp only [hq, mul_zero]
    have hbe (j : Fin (Module.finrank ℝ E)) :
        (fun q => beta j q * (ρ q * φ q)) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [he] with q hq
      simp only [hq, mul_zero]
    have hte : (fun q => ρ q * φ q) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [he] with q hq
      simp only [hq, mul_zero]
    have ha0 (i j : Fin (Module.finrank ℝ E)) :
        fderiv ℝ (fderiv ℝ (fun q => A i j q * (ρ q * φ q))) p = 0 := by
      rw [(hAe i j).fderiv.fderiv_eq]
      simp
    have hb0 (j : Fin (Module.finrank ℝ E)) :
        fderiv ℝ (fun q => beta j q * (ρ q * φ q)) p = 0 := by
      rw [(hbe j).fderiv_eq]
      simp
    have ht0 : fderiv ℝ (fun q => ρ q * φ q) p = 0 := by
      rw [hte.fderiv_eq]
      simp
    simp only [ha0, hb0, ht0, zero_apply, Finset.sum_const_zero,
      neg_zero, sub_zero, image_eq_zero_of_notMem_tsupport hn, mul_zero]
    by_cases hy : p.2 ∈ (extChartAt I a).target
    · have hnt : p.1 ∉ J := fun ht => hp ⟨ht, hy⟩
      have hnu : (p.1, (extChartAt I a).symm p.2) ∉ tsupport (Function.uncurry u) :=
        fun h => hnt (hus h).1
      have hna : (p.1, (extChartAt I a).symm p.2) ∉
          tsupport (fun q : ℝ × M => heatAdjoint g u q.1 q.2) :=
        fun h => hnu (tsupport_heatAdjoint_subset g u h)
      rw [indicator_of_mem hy, image_eq_zero_of_notMem_tsupport hna]
      have hz : u p.1 ((extChartAt I a).symm p.2) = 0 := by
        exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry u) hnu
      simp only [hz, mul_zero, sub_zero]
    · rw [indicator_of_notMem hy]


/-- A coordinate distributional subsolution for the actual metric family is a
weak subsolution against its canonical evolving volume measure. -/
theorem distribution_le_with_riemannian_volume [SigmaCompactSpace M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : IsOpen J)
    (hJreg : J ⊆ D.regular) {h : ℝ → M → ℝ} (c : ℝ)
    (hh : ∀ a : M, LocallyIntegrableOn
      (fun p : ℝ × E => h p.1 ((extChartAt I a).symm p.2))
      (J ×ˢ (extChartAt I a).target) (volume.prod (modelHaar (E := E))))
    (hcoord : ∀ (a : M) (φ : ℝ × E → ℝ),
      ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ (extChartAt I a).target → (∀ p, 0 ≤ φ p) →
      -(∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ∫ p : ℝ × E, h p.1 ((extChartAt I a).symm p.2) *
          fderiv ℝ (fderiv ℝ (fun q : ℝ × E => chartInvGramOnE (g q.1) a i j q.2 * φ q))
            p (0, chartModelBasis E j) (0, chartModelBasis E i)
          ∂(volume.prod (modelHaar (E := E)))) -
      (∑ k : Fin (Module.finrank ℝ E), ∫ p : ℝ × E,
        h p.1 ((extChartAt I a).symm p.2) * fderiv ℝ
          (fun q : ℝ × E => (∑ i, ∑ j, chartInvGramOnE (g q.1) a i j q.2 *
            chartChristoffel (g q.1) a i j k q.2) * φ q) p (0, chartModelBasis E k)
          ∂(volume.prod (modelHaar (E := E)))) -
      (∫ p : ℝ × E, h p.1 ((extChartAt I a).symm p.2) * fderiv ℝ φ p (1, 0)
        ∂(volume.prod (modelHaar (E := E)))) -
      (∫ p : ℝ × E, c * h p.1 ((extChartAt I a).symm p.2) * φ p
        ∂(volume.prod (modelHaar (E := E)))) ≤ 0)
    {ζ : ℝ → M → ℝ}
    (hζ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ))
    (hζc : HasCompactSupport (Function.uncurry ζ))
    (hζs : tsupport (Function.uncurry ζ) ⊆ J ×ˢ univ)
    (hζ0 : ∀ t x, 0 ≤ ζ t x) :
    (∀ᵐ t ∂volume, Integrable (fun x => h t x * (heatAdjoint g ζ t x - c * ζ t x))
      (riemannianVolumeMeasure (I := I) (M := M) (g t))) ∧
    Integrable (fun t => ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) volume ∧
    (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0 := by
  classical
  apply weak_heat_inequality_of_chart_tests g volume h (fun _ _ => c) J ?_ hζ hζc hζs hζ0
  intro a ζ hζ hζc hζs hζ0
  have hζext : tsupport (Function.uncurry ζ) ⊆ J ×ˢ (extChartAt I a).source := by
    simpa only [extChartAt_source] using hζs
  have hζtime : tsupport (Function.uncurry ζ) ⊆ J ×ˢ univ :=
    hζs.trans (prod_mono Subset.rfl (subset_univ _))
  obtain ⟨φ, hφ, hφc, hφs, hφeq⟩ :=
    RicciFlow.Geometry.Coordinates.exists_contDiff_compact_chart_representative a hζ hζc hζext
  let Ω := J ×ˢ (extChartAt I a).target
  have hΩ : IsOpen Ω := hJ.prod (isOpen_extChartAt_target a)
  let ρ := fun q : ℝ × E => chartDensityOnE (g q.1) a q.2
  let A := fun i j : Fin (Module.finrank ℝ E) =>
    fun q : ℝ × E => chartInvGramOnE (g q.1) a i j q.2
  let beta := fun k : Fin (Module.finrank ℝ E) => fun q : ℝ × E =>
    ∑ i, ∑ j, A i j q * chartChristoffel (g q.1) a i j k q.2
  let ψ := fun q => ρ q * φ q
  have hρ : ContDiffOn ℝ ∞ ρ Ω := chartDensityOnE_family_contDiffOn hg hJreg a
  have hA (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (A i j) Ω := by
    simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using
      hg.chartInvGramOnE_contDiffOn hJreg a i j
  have hbeta (k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (beta k) Ω := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    apply (hA i j).mul
    simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using
      hg.chartChristoffelOnE_contDiffOn hJreg hJ.uniqueDiffOn a i j k
  have hψ : ContDiff ℝ ∞ ψ :=
    (hρ.mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ (tsupport_mul_subset_right.trans hφs)
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψs : tsupport ψ ⊆ Ω := tsupport_mul_subset_right.trans hφs
  have hψ0 (p : ℝ × E) : 0 ≤ ψ p := by
    by_cases hp : p ∈ Ω
    · have hρpos : 0 < ρ p := chartDensity_pos (g p.1) a
        (extChartAt_symm_mem_trivializationAt_baseSet a hp.2)
      have hpφ : 0 ≤ φ p := by
        rw [show φ p = ζ p.1 ((extChartAt I a).symm p.2) from hφeq p.1 p.2 hp.2]
        exact hζ0 _ _
      exact mul_nonneg hρpos.le hpφ
    · rw [image_eq_zero_of_notMem_tsupport (f := ψ) (fun hs => hp (hψs hs))]
  let Q := fun p : ℝ × E =>
    -(∑ i, ∑ j, fderiv ℝ (fderiv ℝ (fun q => A i j q * ψ q))
      p (0, chartModelBasis E j) (0, chartModelBasis E i)) -
      (∑ j, fderiv ℝ (fun q => beta j q * ψ q) p (0, chartModelBasis E j)) -
      fderiv ℝ ψ p (1, 0) - c * ψ p
  have hQ := RicciFlow.Analysis.integral_parabolic_adjoint_of_compact_test hΩ (hh a)
    (fun i j => (hA i j).of_le (by simp)) (fun k => (hbeta k).of_le (by simp))
    (fun i => (0, chartModelBasis E i)) (fun j => (0, chartModelBasis E j)) (1, 0) c
    (hψ.of_le (by simp)) hψc hψs
  have hQi : Integrable (fun p : ℝ × E => h p.1 ((extChartAt I a).symm p.2) * Q p)
      (volume.prod (modelHaar (E := E))) := hQ.1
  have hQle : (∫ p : ℝ × E, h p.1 ((extChartAt I a).symm p.2) * Q p
      ∂(volume.prod (modelHaar (E := E)))) ≤ 0 :=
    hQ.2.trans_le (hcoord a ψ (hψ.of_le (by simp)) hψc hψs hψ0)
  let f : ℝ → M → ℝ := fun t x => h t x * (heatAdjoint g ζ t x - c * ζ t x)
  let K := Prod.snd '' tsupport (Function.uncurry ζ)
  have hK : IsCompact K := hζc.image continuous_snd
  have hft (t : ℝ) : tsupport (f t) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have hnu : (t, x) ∉ tsupport (Function.uncurry ζ) := fun hs => hn ⟨(t, x), hs, rfl⟩
    have hna : (t, x) ∉ tsupport (fun q : ℝ × M => heatAdjoint g ζ q.1 q.2) :=
      fun hs => hnu (tsupport_heatAdjoint_subset g ζ hs)
    apply hx
    change h t x * (heatAdjoint g ζ t x - c * ζ t x) = 0
    have hz : ζ t x = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry ζ) hnu
    rw [image_eq_zero_of_notMem_tsupport hna, hz]
    ring
  have hfc (t : ℝ) : HasCompactSupport (f t) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hft t)
  have hfs (t : ℝ) : tsupport (f t) ⊆ (extChartAt I a).source := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hft t hx
    exact (hζext hp).2
  let F : ℝ × E → ℝ := fun p => (extChartAt I a).target.indicator
    (fun y => chartDensity (g p.1) a ((extChartAt I a).symm y) *
      f p.1 ((extChartAt I a).symm y)) p.2
  have hF (p : ℝ × E) : h p.1 ((extChartAt I a).symm p.2) * Q p = F p := by
    have hq := chart_adjoint_eq_zero_extension hg hJ hJreg hζ hζtime a hφs hφeq c p
    change Q p = _ at hq
    rw [hq]
    by_cases hy : p.2 ∈ (extChartAt I a).target
    · simp only [F, indicator_of_mem hy, f]
      ring
    · simp only [F, indicator_of_notMem hy, mul_zero]
  have hFi : Integrable F (volume.prod (modelHaar (E := E))) :=
    hQi.congr (Eventually.of_forall hF)
  have hvol := RicciFlow.Analysis.integral_family_eq_chartDensity volume g a f hfc hfs hFi
  refine ⟨hvol.1, hvol.2.1, ?_⟩
  change (∫ t, ∫ x, f t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0
  rw [hvol.2.2]
  exact (integral_congr_ae (Eventually.of_forall hF)).symm.trans_le hQle

end RicciFlow.Analysis.Parabolic
