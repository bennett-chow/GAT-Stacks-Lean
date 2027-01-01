/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeFullScalarTimeTrace
import RicciFlow.Analysis.Sobolev.ScalarL2MassVariation
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability
import DifferentialGeometry.Geometry.Geodesic.Naturality.OpenSubtype

/-! # Actual moving-volume conjugate-row mass trace -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private local instance completeModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance manifoldOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

private local instance manifoldTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
private lemma restricted_laplacian (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : C^∞⟮I, M; ℝ⟯) (x : U) :
    ΔG (g.restrictOpen U)
      ⟨fun y : U => f (y : M), f.contMDiff.comp contMDiff_subtype_val⟩ x =
        ΔG g f (x : M) := by
  exact (laplacian_levi_eq (g.restrictOpen U)
    (f.contMDiff.comp contMDiff_subtype_val) x).symm.trans
    ((laplacian_restrictOpen g U f f.contMDiff x).trans
      (laplacian_levi_eq g f.contMDiff (x : M)))



omit [I.Boundaryless] in
private lemma density_restrict (q h : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (x : U) :
    riemannianVolumeDensity (q.restrictOpen U) (h.restrictOpen U) x =
      riemannianVolumeDensity q h (x : M) := by
  have hd (g : SmoothRiemannianMetric I M) :
      chartDensity (g.restrictOpen U) x x = chartDensity g (x : M) (x : M) := by
    have hg : DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (g.restrictOpen U) x x =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g (x : M) (x : M) := by
      ext i j
      exact Geometry.Riemannian.Geodesic.chartGram_open g U x x (mem_chart_source H (x : M)) i j
    unfold chartDensity
    rw [hg]
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ x (mem_chart_source H x),
    riemannianVolumeDensity_apply_of_mem_chart_source _ _ (x : M) (mem_chart_source H (x : M)),
    hd h, hd q]

omit [I.Boundaryless] in
private lemma moving_integrable_iff (q h : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (f : U → ℝ) :
    Integrable f (riemannianVolumeMeasure I U (h.restrictOpen U)) ↔
      Integrable (fun x : U => riemannianVolumeDensity q h (x : M) * f x)
        (riemannianVolumeMeasure I U (q.restrictOpen U)) := by
  simpa only [density_restrict, smul_eq_mul] using
    integrable_riemannianVolumeMeasure_iff (q.restrictOpen U) (h.restrictOpen U) f

omit [I.Boundaryless] in
private lemma moving_integral (q h : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (f : U → ℝ) :
    (∫ x : U, f x ∂riemannianVolumeMeasure I U (h.restrictOpen U)) =
      ∫ x : U, riemannianVolumeDensity q h (x : M) * f x
        ∂riemannianVolumeMeasure I U (q.restrictOpen U) := by
  simpa only [density_restrict, smul_eq_mul] using
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
      (q.restrictOpen U) (h.restrictOpen U) f

theorem exists_native_open_conjugate_row_mass_trace {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let κ : ℝ → C^∞⟮I, U; ℝ⟯ := fun t =>
      ⟨fun x : U => k (c - t) (x : M), (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
    ∃ r : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
      (∀ t ∈ Icc 0 T, ∀ v : TensorH1Compl q 0 0,
        Integrable (fun x : U => κ t x * scalarH1ToL2 q v x)
          (riemannianVolumeMeasure I U (g t)) ∧
        r.toFun t v = ∫ x : U, κ t x * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I U (g t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ v : TensorH1Compl q 0 0,
        Integrable (fun x : U => ΔG (g t) (κ t) x * scalarH1ToL2 q v x)
          (riemannianVolumeMeasure I U (g t)) ∧
        r.deriv t v = ∫ x : U, ΔG (g t) (κ t) x * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I U (g t)) ∧
      ∀ v : TensorH1Compl q 0 0,
        r.initial v = ∫ x : U, k c (x : M) * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I U q := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q g κ
  let q₀ := S.family.metric c
  let ρ : ℝ × M → ℝ := fun p => riemannianVolumeDensity q₀ (S.family.metric (c - p.1)) p.2
  let χ : ℝ × M → ℝ := fun p => ρ p * k (c - p.1) p.2
  let J : Set ℝ := {t | c - t ∈ D.regular}
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hm : MapsTo (fun p : ℝ × M => (c - p.1, p.2)) (J ×ˢ (univ : Set M))
      (D.regular ×ˢ (univ : Set M)) := fun p hp => ⟨hp.1, mem_univ _⟩
  have hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ ρ (J ×ˢ (univ : Set M)) :=
    (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := S.family) hS.smoothMetric q₀).comp hrev.contMDiffOn hm
  have hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ χ (J ×ˢ (univ : Set M)) :=
    hρ.mul (hk.comp hrev.contMDiffOn hm)
  have hχd (t : ℝ) (ht : t ∈ J) (x : M) :
      deriv (fun s => χ (s, x)) t = ρ (t, x) * ΔG (S.family.metric (c - t)) (k (c - t)) x := by
    have hv := (hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q₀ ht x).scomp t
      ((hasDerivAt_const t c).sub (hasDerivAt_id t))
    have hk' := (hheat (c - t) ht x).scomp t
      ((hasDerivAt_const t c).sub (hasDerivAt_id t))
    have hp := hv.mul hk'
    change HasDerivAt (fun s => χ (s, x)) _ t at hp
    rw [hp.deriv]
    simp only [SolutionOn.scalar, SolutionFamily.scalar, zero_sub, neg_smul, one_smul]
    dsimp [ρ]
    simp only [SolutionOn.family_metric]
    ring
  obtain ⟨r, hr, hd, h0⟩ := exists_precompact_full_scalar_time_trace
    q₀ hJ χ hχ hK U hUK hT hreg
  refine ⟨r, ?_, ?_, ?_⟩
  · intro t ht v
    have he (x : U) : χ (t, (x : M)) * scalarH1ToL2 q v x =
        riemannianVolumeDensity q₀ (S.family.metric (c - t)) (x : M) *
          (κ t x * scalarH1ToL2 q v x) := by
      dsimp [χ, ρ, κ]
      ring
    refine ⟨(moving_integrable_iff q₀ (S.family.metric (c - t)) U _).mpr
      ((hr t ht v).1.congr (Eventually.of_forall he)), ?_⟩
    rw [(hr t ht v).2, moving_integral q₀ (S.family.metric (c - t)) U]
    exact integral_congr_ae (Eventually.of_forall he)
  · filter_upwards [hd, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht htt
    intro v
    have he (x : U) : deriv (fun s => χ (s, (x : M))) t * scalarH1ToL2 q v x =
        riemannianVolumeDensity q₀ (S.family.metric (c - t)) (x : M) *
          (ΔG (g t) (κ t) x * scalarH1ToL2 q v x) := by
      rw [hχd t (hreg t htt)]
      change _ = _ * (ΔG ((S.family.metric (c - t)).restrictOpen U)
        ⟨fun y : U => k (c - t) (y : M),
          (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩ x * _)
      rw [restricted_laplacian]
      dsimp [ρ]
      ring
    refine ⟨(moving_integrable_iff q₀ (S.family.metric (c - t)) U _).mpr
      ((ht v).1.congr (Eventually.of_forall he)), ?_⟩
    rw [(ht v).2, moving_integral q₀ (S.family.metric (c - t)) U]
    exact integral_congr_ae (Eventually.of_forall he)
  · intro v
    rw [h0 v]
    apply integral_congr_ae
    filter_upwards with x
    simp only [χ, ρ, sub_zero, q₀, riemannianVolumeDensity_self, one_mul]
    rfl

end DifferentialGeometry.PDE.RicciFlow
