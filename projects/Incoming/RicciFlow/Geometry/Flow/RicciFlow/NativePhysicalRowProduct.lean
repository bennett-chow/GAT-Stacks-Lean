/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartAction

/-! # Recovering the physical density in space and time -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The product in the reference measure represents k times the volume density.
Remove exactly that factor and retain the physical scalar class on almost every slice. -/
def nativePhysicalRowProductContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a c B : ℝ), a < c → Icc a c ⊆ D.regular → 0 ≤ B →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let τ := timeMeasure (c - a)
    IsFiniteMeasure (μ a) →
    ∀ (k : ∀ s, Lp ℝ 2 (μ s)) (v : ℝ → Lp ℝ 2 (μ a)) (U : Lp ℝ 2 (τ.prod (μ a))),
      (∀ s ∈ Icc a c, (∀ᵐ x ∂μ s, 0 ≤ k s x ∧ k s x ≤ B) ∧ (∫ x, k s x ∂μ s) = 1) →
      (∀ r ∈ Icc 0 (c - a), ∀ f : M → ℝ,
        (∫ x, v r x * f x ∂μ a) = ∫ x, f x ∂nativeRowMeasure (μ (c - r)) (k (c - r))) →
      (∀ᵐ r ∂τ, (fun x => U (r, x)) =ᵐ[μ a] (v r : M → ℝ)) →
      (∀ r ∈ Icc 0 (c - a), (v r : M → ℝ) =ᵐ[μ a]
        fun x => riemannianVolumeDensity (g a) (g (c - r)) x * k (c - r) x) ∧
      ∃ W : Lp ℝ 2 (τ.prod (μ a)), (∀ᵐ p ∂τ.prod (μ a), W p ∈ Icc 0 B) ∧
        ∀ᵐ r ∂τ, (fun x => W (r, x)) =ᵐ[μ a] (k (c - r) : M → ℝ)

omit [I.Boundaryless] in
private lemma physical_weight (q g : SmoothRiemannianMetric I M)
    (hq : IsFiniteMeasure (riemannianVolumeMeasure I M q))
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (v : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hp : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ k x)
    (hm : (∫ x, k x ∂riemannianVolumeMeasure I M g) = 1)
    (he : ∀ f : M → ℝ, (∫ x, v x * f x ∂riemannianVolumeMeasure I M q) =
      ∫ x, f x ∂nativeRowMeasure (riemannianVolumeMeasure I M g) k) :
    (v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M q] fun x => riemannianVolumeDensity q g x * k x := by
  let μ := riemannianVolumeMeasure I M q
  let ρ := riemannianVolumeDensity q g
  have hi : Integrable (fun x => ρ x * k x) μ := by
    rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g] at hm
    by_contra hn
    exact one_ne_zero (hm.symm.trans (integral_undef hn))
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp v).integrable (by norm_num))
    hi ?_
  intro U hu _
  let f := U.indicator (fun _ => (1 : ℝ))
  have h : (∫ x, v x * f x ∂μ) = ∫ x, k x * f x ∂riemannianVolumeMeasure I M g := by
    rw [he f, nativeRowMeasure, integral_withDensity_eq_integral_toReal_smul₀
      (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g] at h
  rw [← integral_indicator hu, ← integral_indicator hu]
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · exact ae_of_all _ fun x => by by_cases hx : x ∈ U <;> simp [f, hx]
  exact ae_of_all _ fun x => by by_cases hx : x ∈ U <;> simp [f, hx]

omit [I.Boundaryless] in
/-- Identify the moving density first at every prescribed time. Divide a single
space-time representative by the positive volume ratio, clipping only on null sets. -/
theorem native_physical_row_product {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativePhysicalRowProductContract S := by
  intro hS a c B _ha hr hB g μ τ hμ k v U hk hv hu
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ρ := fun p : ℝ × M => riemannianVolumeDensity (g a) (g (c - p.1)) p.2
  have ht : MapsTo (fun r => c - r) (Icc 0 (c - a)) (Icc a c) :=
    fun _ h => ⟨le_sub_comm.mpr h.2, sub_le_self _ h.1⟩
  have he (r : ℝ) (h : r ∈ Icc 0 (c - a)) :
      (v r : M → ℝ) =ᵐ[μ a] fun x => ρ (r, x) * k (c - r) x :=
    physical_weight (g a) (g (c - r)) hμ _ _ ((hk _ (ht h)).1.mono fun _ hx => hx.1)
      (hk _ (ht h)).2 (hv r h)
  refine ⟨he, ?_⟩
  have hd : ContinuousOn (fun p : ℝ × M => riemannianVolumeDensity (g a) (g p.1) p.2)
      (Icc a c ×ˢ (univ : Set M)) :=
    riemannianVolumeDensity_family_continuousOn (g a) g fun β i j =>
      (hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) hr β i j).continuousOn
  have hm : AEMeasurable ρ (τ.prod (μ a)) := by
    have hρ : ContinuousOn ρ (Icc 0 (c - a) ×ˢ (univ : Set M)) :=
      hd.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
        (fun _ h => ⟨ht h.1, h.2⟩)
    unfold τ timeMeasure
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hρ.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  let w := fun p => min B (max 0 (U p / ρ p))
  have hw (p) : w p ∈ Icc 0 B :=
    ⟨le_min hB (le_max_left _ _), min_le_left _ _⟩
  have hi : MemLp w 2 (τ.prod (μ a)) := by
    have hh : AEMeasurable w (τ.prod (μ a)) := aemeasurable_const.min
      (aemeasurable_const.max ((Lp.aestronglyMeasurable U).aemeasurable.div hm))
    refine MemLp.of_bound hh.aestronglyMeasurable B (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hw p).1]
    exact (hw p).2
  refine ⟨hi.toLp w, hi.coeFn_toLp.mono fun p hp => hp ▸ hw p, ?_⟩
  have hmem : ∀ᵐ r ∂τ, r ∈ Icc 0 (c - a) := ae_restrict_mem measurableSet_Icc
  filter_upwards [Measure.ae_ae_of_ae_prod hi.coeFn_toLp, hu, hmem] with r hw' hu' hr'
  have hac : μ a ≪ μ (c - r) := by
    unfold μ
    rw [riemannianVolumeMeasure_eq_withDensity (g (c - r)) (g a)]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hw', hu', he r hr', hac.ae_le (hk _ (ht hr')).1] with x hx hy hz hb
  have hp : 0 < ρ (r, x) := riemannianVolumeDensity_pos _ _ _
  change hi.toLp w (r, x) = k (c - r) x
  change U (r, x) = _ at hy
  rw [hx]
  change min B (max 0 (U (r, x) / ρ (r, x))) = _
  rw [hy, hz, mul_div_cancel_left₀ _ hp.ne', max_eq_right hb.1, min_eq_right hb.2]

end DifferentialGeometry.PDE.RicciFlow
end
