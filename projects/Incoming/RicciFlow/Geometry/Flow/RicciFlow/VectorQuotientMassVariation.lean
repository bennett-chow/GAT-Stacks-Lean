/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassVariation
import RicciFlow.Geometry.Metric.Family.CurvatureContinuity

/-!
# Actual conjugate-density quotient mass variation

Both scalar-curvature contributions are retained for fixed physical vector fields.
The cancellation with evolving fields is a subsequent moving-time energy step.
-/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private lemma forward_variation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x))
    {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun r => ∫ x, (S.family.metric r).inner x (U x) (V x) / k r x
      ∂riemannianVolumeMeasure I M (S.family.metric r))
      (∫ x, -2 * ricciTensor (S.family.metric t) x (U x) (V x) / k t x -
        2 * metricScalarAt (S.family.metric t) x *
          (S.family.metric t).inner x (U x) (V x) / k t x +
        ΔG (S.family.metric t) (k t) x * (S.family.metric t).inner x (U x) (V x) /
          k t x ^ 2 ∂riemannianVolumeMeasure I M (S.family.metric t)) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => (S.family.metric p.1).inner p.2 (U p.2) (V p.2))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact ((hS.smoothMetric.pairSmoothAt
      (D.regular_isOpen.mem_nhds hp.1) ![U, V]).of_le (by simp)).contMDiffWithinAt
  have hf := hm.div₀ (hk.of_le (by simp)) (fun p hp => (hpos p.1 hp.1 p.2).ne')
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    S.family.metric D.regular_isOpen
    (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn Subset.rfl α i j)
    (fun r x => (S.family.metric r).inner x (U x) (V x) / k r x) hf hU
    (fun r _ x hx => by
      have hz : U x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hz, ((S.family.metric r).inner x).map_zero₂, zero_div]) ht
  have hpde (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun r => (S.family.metric r).inner x v w)
        (-2 * ricciTensor (S.family.metric t) x v w) t := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
      metricDerivAt S hS ⟨t, ht⟩ x v w
  apply hd.congr_deriv
  apply integral_congr_ae
  filter_upwards [] with x
  have hq := (hpde x (U x) (V x)).div (hheat t ht x) (hpos t ht x).ne'
  have hqd := hq.deriv
  change deriv (fun r => (S.family.metric r).inner x (U x) (V x) / k r x) t = _ at hqd
  rw [hqd, traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.family.metric hpde x]
  field_simp [(hpos t ht x).ne']
  ring

private lemma integrable_terms
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x))
    {t : ℝ} (ht : t ∈ D.regular) :
    let g := S.family.metric t
    Integrable (fun x => g.inner x (U x) (V x) / k t x) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => 2 * ricciTensor g x (U x) (V x) / k t x +
      2 * metricScalarAt g x * g.inner x (U x) (V x) / k t x -
      ΔG g (k t) x * g.inner x (U x) (V x) / k t x ^ 2) (riemannianVolumeMeasure I M g) := by
  let g := S.family.metric t
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have slice (f : ℝ × M → ℝ) (hf : ContinuousOn f (D.regular ×ˢ (univ : Set M))) :
      Continuous (fun x => f (t, x)) := by
    exact continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hm : Continuous (fun x => g.inner x (U x) (V x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g U V
  have hr : Continuous (fun x => ricciTensor g x (U x) (V x)) :=
    slice _ (hS.smoothMetric.ricciPair_continuousOn U V)
  have hs : Continuous (metricScalarAt g) := slice _ hS.smoothMetric.metricScalar_continuousOn
  have hd : Continuous (ΔG g (k t)) := (Δ_g_contMDiff g (k t)).continuous
  have hn : Continuous (fun x => (k t x)⁻¹) :=
    (k t).contMDiff.continuous.inv₀ (fun x => (hpos t ht x).ne')
  have hcompact (f : M → ℝ) (hf : ∀ x, U x = 0 → f x = 0) : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hU
    intro x hx
    by_contra hxs
    exact hx (hf x (image_eq_zero_of_notMem_tsupport hxs))
  constructor
  · apply (hm.mul hn).integrable_of_hasCompactSupport
    apply hcompact
    intro x hx
    change g.inner x (U x) (V x) * (k t x)⁻¹ = 0
    rw [hx, (g.inner x).map_zero₂, zero_mul]
  · have hc := (((hr.const_mul 2).mul hn).add (((hs.const_mul 2).mul hm).mul hn)).sub
      ((hd.mul hm).mul (hn.pow 2))
    simp only [div_eq_mul_inv, ← inv_pow]
    apply hc.integrable_of_hasCompactSupport
    apply hcompact
    intro x hx
    change 2 * ricciTensor g x (U x) (V x) * (k t x)⁻¹ +
      2 * metricScalarAt g x * g.inner x (U x) (V x) * (k t x)⁻¹ -
      ΔG g (k t) x * g.inner x (U x) (V x) * ((k t x)⁻¹) ^ 2 = 0
    simp only [hx, ContinuousLinearMap.map_zero₂, mul_zero, zero_mul, add_zero, sub_zero]

/-- Original quotient-mass variation in the reversed clock, with both curvature terms. -/
theorem hasDerivAt_reversed_vectorQuotientPairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x))
    {c τ : ℝ} (hτ : c - τ ∈ D.regular) :
    let g := S.family.metric (c - τ)
    Integrable (fun x => g.inner x (U x) (V x) / k (c - τ) x)
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => 2 * ricciTensor g x (U x) (V x) / k (c - τ) x +
      2 * metricScalarAt g x * g.inner x (U x) (V x) / k (c - τ) x -
      ΔG g (k (c - τ)) x * g.inner x (U x) (V x) / k (c - τ) x ^ 2)
      (riemannianVolumeMeasure I M g) ∧
    HasDerivAt (fun r => ∫ x,
      (S.family.metric (c - r)).inner x (U x) (V x) / k (c - r) x
        ∂riemannianVolumeMeasure I M (S.family.metric (c - r)))
      (∫ x, 2 * ricciTensor g x (U x) (V x) / k (c - τ) x +
        2 * metricScalarAt g x * g.inner x (U x) (V x) / k (c - τ) x -
        ΔG g (k (c - τ)) x * g.inner x (U x) (V x) / k (c - τ) x ^ 2
        ∂riemannianVolumeMeasure I M g) τ := by
  dsimp only
  obtain ⟨hm, hr⟩ := integrable_terms S hS k hpos U V hU hτ
  refine ⟨hm, hr, ?_⟩
  have hf := forward_variation S hS k hk hpos hheat U V hU hτ
  have hd := hf.scomp τ ((hasDerivAt_const τ c).sub (hasDerivAt_id τ))
  apply hd.congr_deriv
  simp only [zero_sub, neg_smul, one_smul]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

end DifferentialGeometry.PDE.RicciFlow
