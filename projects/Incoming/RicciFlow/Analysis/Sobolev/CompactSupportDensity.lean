/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactChartPartition
import RicciFlow.Analysis.Sobolev.CompactSupportProduct
import RicciFlow.Analysis.Sobolev.LocalChartEnergy
import RicciFlow.Analysis.Sobolev.WeakGradientLocality

/-!
# Support-preserving smooth approximation of compact weak scalar pairs

Compactly supported native weak scalar pairs admit smooth compact approximants
inside any prescribed open neighborhood of their scalar support. Both errors
use the actual Riemannian volume and the supplied metric gradient witness.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian

private lemma tsupport_sum_subset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) {V : Set X}
    (hf : ∀ i ∈ s, tsupport (f i) ⊆ V) : tsupport (∑ i ∈ s, f i) ⊆ V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (tsupport_add _ _).trans (union_subset (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma compact_raw_chart_support (α : M) {u : M → ℝ}
    (huc : HasCompactSupport u) (hus : tsupport u ⊆ (extChartAt I α).source) :
    HasCompactSupport (Chart.chartPushedRaw I α u) ∧
      tsupport (Chart.chartPushedRaw I α u) ⊆
        toEuclidean '' ((extChartAt I α) '' tsupport u) := by
  have hK : IsCompact (toEuclidean '' ((extChartAt I α) '' tsupport u)) :=
    (huc.image_of_continuousOn ((continuousOn_extChartAt (I := I) α).mono hus)).image
      (toEuclidean (E := E)).continuous
  have hs : tsupport (Chart.chartPushedRaw I α u) ⊆
      toEuclidean '' ((extChartAt I α) '' tsupport u) := by
    apply hK.isClosed.closure_subset_iff.mpr
    intro z hz
    by_contra hnot
    apply hz
    by_cases hzt : z ∈ Chart.chartTargetEuclid (I := I) α
    · exact Chart.chartPushedRaw_eq_zero_off_image_tsupport α hzt hnot
    · exact Chart.chartPushedRaw_apply_of_notMem α u hzt
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

private lemma chart_memWkp [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    Euclidean.MemWkp 1 2 (Chart.chartPushedRaw I α u) O := by
  have h := hG.chart_weakPartials_on_precompact hu hGn α hO hOc hOs
  rw [Euclidean.MemWkp.one_iff_memW1p]
  exact ⟨h.1, fun i => ⟨_, (h.2 i).1, (h.2 i).2⟩⟩

private lemma metric_error_aestronglyMeasurable [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u v : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
    AEStronglyMeasurable (fun x => Real.sqrt (g.inner x (gradFun g v x - G x)
      (gradFun g v x - G x))) (riemannianVolumeMeasure I M g) := by
  let Z := gradG g ⟨v, hv⟩
  have hZself : Continuous (fun x => g.inner x (Z x) (Z x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
  have hGself : AEStronglyMeasurable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    refine (hGn.aestronglyMeasurable.pow 2).congr (Eventually.of_forall fun x => ?_)
    apply Real.sq_sqrt
    by_cases hx : G x = 0
    · simpa only [hx, map_zero] using (le_rfl : (0 : ℝ) ≤ 0)
    · exact (g.pos x (G x) hx).le
  have hself : AEStronglyMeasurable (fun x => g.inner x (Z x - G x) (Z x - G x))
      (riemannianVolumeMeasure I M g) := by
    refine ((hZself.aestronglyMeasurable.add hGself).sub
      ((hG.pairing_aestronglyMeasurable Z).const_mul 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
    rw [g.symm x (Z x) (G x)]
    ring
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hself

omit [T2Space M] [SigmaCompactSpace M] in
private lemma sqrt_inner_sum_le (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} (s : Finset ι) (F : ι → TangentSpace I x) :
    Real.sqrt (g.inner x (∑ i ∈ s, F i) (∑ i ∈ s, F i)) ≤
      ∑ i ∈ s, Real.sqrt (g.inner x (F i) (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (sqrt_inner_add_le g x _ _).trans (add_le_add le_rfl ih)

private lemma exists_chart_local_approx [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (huc : HasCompactSupport u) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hus : tsupport u ⊆ (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)
    (hGs : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ (extChartAt I α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O → G x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧ HasCompactSupport v ∧
      tsupport v ⊆ (extChartAt I α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O ∧
      eLpNorm (fun x => v x - u x) 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal ε ∧
      eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g v x - G x)
        (gradFun g v x - G x))) 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal ε := by
  obtain ⟨C, hC, hb⟩ := exists_chartPullback_metricL2_error_bound g α hO hOc hOs
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨hfc, hfs⟩ := compact_raw_chart_support α huc (fun x hx => (hus hx).1)
  have hfO : tsupport (Chart.chartPushedRaw I α u) ⊆ O := by
    intro z hz
    obtain ⟨y, ⟨x, hx, rfl⟩, rfl⟩ := hfs hz
    exact (hus hx).2
  obtain ⟨ψ, hψ, hψc, hψs, herr⟩ :=
    Euclidean.MemWkp.exists_smooth_compactSupport_approx hO 1 2 (by norm_num)
      (by norm_num) (chart_memWkp hG hu hGn α hO hOc hOs) hfc hfO
      (ε / C) (div_pos hε hCpos)
  have hus' : tsupport u ⊆ (chartAt H α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O := by
    simpa only [extChartAt_source] using hus
  have hGs' : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ (chartAt H α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O → G x = 0 := by
    simpa only [extChartAt_source] using hGs
  obtain ⟨hv, hvc, hvs, he, heG⟩ := hb u G hG hu hGn hus' hGs' ψ hψ hψc hψs
  have hbudget : ENNReal.ofReal C *
      Euclidean.iteratedWeakSobolevNorm 1 2
        (fun z => Chart.chartPushedRaw I α u z - ψ z) O ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε / C) := mul_le_mul' le_rfl herr
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hCpos.le]
        congr 1
        field_simp
  refine ⟨Chart.chartPullback I α ψ, hv, hvc, ?_, he.trans hbudget, heG.trans hbudget⟩
  simpa only [extChartAt_source] using hvs

/-- A compactly supported native weak scalar pair has smooth compact approximants
inside any prescribed open neighborhood, with both actual-volume `L²` errors
bounded by the given positive tolerance. The supplied gradient witness is retained. -/
theorem HasWeakRiemannianGradLp.exists_smooth_compactSupport_metricL2_approx [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (huc : HasCompactSupport u) (V : Set M) (hV : IsOpen V) (huV : tsupport u ⊆ V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ V ∧
      eLpNorm (fun x => v x - u x) 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal ε ∧
      eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g v x - G x)
        (gradFun g v x - G x))) 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal ε := by
  classical
  obtain ⟨N, α, O, θ, W, hW, huW, _, hd, hsum⟩ :=
    exists_smooth_compact_chart_partition (I := I) huc hV huV
  let F (j : Fin N) (x : M) : TangentSpace I x :=
    θ j x • G x + u x • gradFun g (θ j) x
  have hscalar (x : M) : ∑ j, θ j x * u x = u x := by
    by_cases hx : x ∈ tsupport u
    · rw [← Finset.sum_mul, hsum x (huW hx), one_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero, Finset.sum_const_zero]
  have hfield : (fun x => ∑ j, F j x) =ᵐ[riemannianVolumeMeasure I M g] G := by
    filter_upwards [hG.ae_eq_zero_off_tsupport hu hGn] with x hx
    by_cases hxu : x ∈ tsupport u
    · have hev : (∑ j, θ j) =ᶠ[𝓝 x] (fun _ : M => (1 : ℝ)) := by
        filter_upwards [hW.mem_nhds (huW hxu)] with y hy
        simpa only [Finset.sum_apply] using hsum y hy
      have hz : ∑ j, gradFun g (θ j) x = 0 := by
        rw [← gradFun_finset g Finset.univ θ
          (fun j _ => (hd j).2.2.2.2.1.mdifferentiableAt (by norm_num))]
        apply gradFun_eq_zero_of_mfderiv_eq_zero
        rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_const]
        rfl
      change (∑ j, (θ j x • G x + u x • gradFun g (θ j) x)) = G x
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
        hz, smul_zero, add_zero, hsum x (huW hxu), one_smul]
    · simp only [F, hx hxu, image_eq_zero_of_notMem_tsupport hxu,
        smul_zero, zero_smul, add_zero, Finset.sum_const_zero]
      rfl
  let τ : ℝ := ε / ((N : ℝ) + 1)
  have hN : 0 < (N : ℝ) + 1 := by positivity
  have hτ : 0 < τ := div_pos hε hN
  have hlocal (j : Fin N) : ∃ v : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ V ∧
      eLpNorm (fun x => v x - θ j x * u x) 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal τ ∧
      eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g v x - F j x)
        (gradFun g v x - F j x))) 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal τ := by
    obtain ⟨hO, hOc, hOs, hDV, hθ, hθc, hθs, _⟩ := hd j
    obtain ⟨hul, hGl, hGln, hus, hulc⟩ :=
      hG.smooth_mul_witness_of_hasCompactSupport (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        hu hGn hθ hθc
    have hFs : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        x ∉ (extChartAt I (α j)).source ∩
          (fun x => toEuclidean (extChartAt I (α j) x)) ⁻¹' O j → F j x = 0 := by
      filter_upwards with x hx
      have hθz : θ j x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hθs h))
      have hdz : gradFun g (θ j) x = 0 := by
        by_contra hne
        exact hx (hθs (support_gradFun_subset g (θ j) hne))
      simp only [F, hθz, hdz, zero_smul, smul_zero, add_zero]
    obtain ⟨v, hv, hvc, hvs, he, heG⟩ :=
      exists_chart_local_approx hGl hul hGln hulc (α j) hO hOc hOs
        (hus.trans hθs) hFs τ hτ
    exact ⟨v, hv, hvc, hvs.trans hDV, he, heG⟩
  choose v hv hvc hvs he heG using hlocal
  let vtotal : M → ℝ := ∑ j, v j
  have hvt : ContMDiff I 𝓘(ℝ) ∞ vtotal := contMDiff_finsetSum' fun j _ => hv j
  have hvtc : HasCompactSupport vtotal := HasCompactSupport.finset_sum fun j _ => hvc j
  have hvts : tsupport vtotal ⊆ V := tsupport_sum_subset Finset.univ v (fun j _ => hvs j)
  have hbudget : (∑ _j : Fin N, ENNReal.ofReal τ) ≤ ENNReal.ofReal ε := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [τ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hN).mpr
    nlinarith
  refine ⟨vtotal, hvt, hvtc, hvts, ?_, ?_⟩
  · have heq : (fun x => vtotal x - u x) =
        ∑ j, (fun x => v j x - θ j x * u x) := by
      funext x
      simp only [vtotal, Finset.sum_apply, Finset.sum_sub_distrib, hscalar]
    rw [heq]
    exact (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      ((Finset.sum_le_sum fun j _ => he j).trans hbudget)
  · let err (j : Fin N) : M → ℝ := fun x =>
      Real.sqrt (g.inner x (gradFun g (v j) x - F j x) (gradFun g (v j) x - F j x))
    have hmono : eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g vtotal x - G x) (gradFun g vtotal x - G x))) 2
          (riemannianVolumeMeasure I M g) ≤
        eLpNorm (∑ j, err j) 2 (riemannianVolumeMeasure I M g) := by
      apply eLpNorm_mono_ae_real (metric_error_aestronglyMeasurable hG hGn hvt)
      filter_upwards [hfield] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hdiff : gradFun g vtotal x - G x =
          ∑ j, (gradFun g (v j) x - F j x) := by
        rw [Finset.sum_sub_distrib, hx]
        congr 1
        exact gradFun_finset g Finset.univ v
          (fun j _ => (hv j).mdifferentiableAt (by norm_num))
      rw [hdiff]
      simpa only [Finset.sum_apply, err] using
        sqrt_inner_sum_le g x Finset.univ (fun j => gradFun g (v j) x - F j x)
    exact hmono.trans ((eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      ((Finset.sum_le_sum fun j _ => heG j).trans hbudget))

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
