/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FlowEntropy
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.CompactEquivalence
import DifferentialGeometry.Geometry.Measure.MetricComparison
import DifferentialGeometry.Geometry.Operator.MetricComparison

/-! # Uniform entropy up to the initial time

For a compact time interval a continuous positive metric family has uniformly comparable
quadratic forms. This bounds its critical Sobolev constants. Combining this estimate
on an initial compact interval with entropy propagation on regular slabs handles all
basepoint times in the closed source of a finite-time blow-up.
-/

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace BryantBlueprint

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem volume_le_smul_of_equivalent {g h : SmoothRiemannianMetric I M} {L : ℝ}
    (he : MetricUniformEquivalentOn univ g h L) :
    riemannianVolumeMeasure I M h ≤
      ENNReal.ofReal (Real.sqrt (L ^ Module.finrank ℝ E)) • riemannianVolumeMeasure I M g := by
  refine Measure.le_iff.mpr fun s hs => ?_
  exact Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le g h
    (one_pos.trans_le he.1) hs (fun x _ v => (he.2 x (mem_univ _) v).2)

omit [CompactSpace M] [T2Space M] in
private theorem integral_le_of_volume_le {μ ν : Measure M} {V : ℝ} (hV : 0 ≤ V)
    (h : μ ≤ ENNReal.ofReal V • ν) {w : M → ℝ} (hw : Integrable w ν) (hp : ∀ x, 0 ≤ w x) :
    ∫ x, w x ∂μ ≤ V * ∫ x, w x ∂ν := by
  have hi := integral_mono_measure h (Filter.Eventually.of_forall hp) (hw.smul_measure
    (c := ENNReal.ofReal V) ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal hV, smul_eq_mul] using hi

/-- One critical Sobolev constant for a uniformly equivalent class of metrics
on a closed four-manifold. -/
theorem uniform_criticalSobolev_four (g₀ : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) {L : ℝ} (hL : 1 ≤ L) :
    ∃ D > 0, ∀ g : SmoothRiemannianMetric I M, MetricUniformEquivalentOn univ g₀ g L →
      ∀ {v : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ v →
      lpNorm v 4 (riemannianVolumeMeasure I M g) ^ 2 ≤ D *
        ((∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) +
          ∫ x, g.inner x (gradFun g v x) (gradFun g v x) ∂(riemannianVolumeMeasure I M g)) := by
  classical
  let V := Real.sqrt (L ^ Module.finrank ℝ E)
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  let W := (ENNReal.ofReal V ^ (1 / (4 : ℝ≥0∞)).toReal).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  obtain ⟨C, _, hS⟩ := sobolev_two_integral g₀ (by norm_num [hdim])
  let D := W ^ 2 * (2 * C ^ 2) * (V * L) + 1
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro g he v hv
  let μ₀ := riemannianVolumeMeasure I M g₀
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : IsFiniteMeasure μ₀ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  let G (k : SmoothRiemannianMetric I M) := fun x => k.inner x (gradFun k v x) (gradFun k v x)
  let A := ∫ x, v x ^ 2 ∂μ
  let B := ∫ x, G g x ∂μ
  have hG (k : SmoothRiemannianMetric I M) : Continuous (G k) :=
    (TangentBundle.continuous_g_inner_of_smooth_sections k (gradG k ⟨_, hv⟩)
      (gradG k ⟨_, hv⟩)).congr (fun _ => rfl)
  have hi {w : M → ℝ} (hw : Continuous w) : Integrable w μ :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : μ ≤ ENNReal.ofReal V • μ₀ := volume_le_smul_of_equivalent he
  have hm' : μ₀ ≤ ENNReal.ofReal V • μ :=
    volume_le_smul_of_equivalent (metricUniformEquivalentOn_symm he)
  have hfour := eLpNorm_le_of_measure_le_smul (f := v) (p := 4) hm
  have hfin : MemLp v 4 μ₀ := hv.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hnorm : lpNorm v 4 μ ≤ W * lpNorm v 4 μ₀ := by
    unfold W
    simpa only [smul_eq_mul, ENNReal.toReal_mul, toReal_eLpNorm] using
      ENNReal.toReal_mono (ne_of_lt (ENNReal.mul_lt_top (by finiteness) hfin.eLpNorm_lt_top)) hfour
  have hnormsq := mul_self_le_mul_self lpNorm_nonneg hnorm
  have hcomp : ∫ x, v x ^ 2 ∂μ₀ ≤ V * A := integral_le_of_volume_le hV hm' (hi
    (hv.continuous.pow 2)) (fun x => sq_nonneg _)
  have hgrad : ∫ x, G g₀ x ∂μ₀ ≤ V * (L * B) := by
    have h := integral_le_of_volume_le hV hm' (hi (hG g₀))
      (fun x => metric_inner_self_nonneg g₀ x _)
    apply h.trans (mul_le_mul_of_nonneg_left _ hV)
    rw [← integral_const_mul]
    exact integral_mono (hi (hG g₀)) ((hi (hG g)).const_mul L)
      (fun x => inner_gradFun_le_of_metricUniformEquivalentOn g g₀
        (metricUniformEquivalentOn_symm he) v (mem_univ x))
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x => metric_inner_self_nonneg g x _
  have htotal : (∫ x, v x ^ 2 ∂μ₀) + (∫ x, G g₀ x ∂μ₀) ≤ (V * L) * (A + B) := by
    nlinarith [mul_nonneg (mul_nonneg hV (sub_nonneg.mpr hL)) hA]
  have hraw := hS hv
  norm_num [hdim] at hraw
  have h₀ : lpNorm v 4 μ₀ ^ 2 ≤ (2 * C ^ 2) * ((V * L) * (A + B)) :=
    hraw.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  change lpNorm v 4 μ ^ 2 ≤ D * (A + B)
  calc lpNorm v 4 μ ^ 2 ≤ W ^ 2 * lpNorm v 4 μ₀ ^ 2 := by
        simpa only [← pow_two, mul_pow] using hnormsq
       _ ≤ W ^ 2 * ((2 * C ^ 2) * ((V * L) * (A + B))) :=
        mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)
       _ ≤ D * (A + B) := by dsimp [D]; nlinarith only [hA, hB]

/-- A uniform W lower bound on any compact time set in a closed four-dimensional solution,
including its initial slice. -/
theorem flowW_uniform_lower_four_on_compact [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 4) {J : Set ℝ} (hJ : IsCompact J) (hi : J ⊆ D.carrier)
    (τmax : ℝ) :
    ∃ B : ℝ, ∀ t ∈ J, ∀ τ ∈ Ioc 0 τmax, ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u →
      (∀ x, 0 < u x) → (∫ x, u x ∂(riemannianVolumeMeasure I M (S.family.metric t))) = 1 →
      B ≤ flowW S t τ u := by
  let g₀ := S.family.metric 0
  obtain ⟨L, hL, hequiv⟩ := exists_metric_uniform_equivalent_on_compact_of_metricFamilySmoothOn
    S.family.metric hS.smoothMetric hJ hi isCompact_univ g₀
  obtain ⟨C, hC, hcrit⟩ := uniform_criticalSobolev_four g₀ hdim hL
  have hR := (hJ.prod (isCompact_univ : IsCompact (univ : Set M))).image_of_continuousOn
    (hS.scalarCont.mono (Set.prod_mono_left hi))
  obtain ⟨k, hk⟩ := hR.bddBelow
  let K₀ := max 0 (-k)
  refine ⟨-τmax * K₀ - (2 * Real.log C + 2 * τmax - 2) - 2 * Real.log (4 * Real.pi) - 4, ?_⟩
  intro t ht τ hτ u hu hp hm
  have hs : S.scalar t = metricScalarAt (S.family.metric t) := by
    funext x
    rw [SolutionOn.scalar_eq_metricTrace]
    rfl
  have hlow (x : M) : -K₀ ≤ metricScalarAt (S.family.metric t) x := by
    rw [← hs]
    have hx : k ≤ S.scalar t x := hk ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩
    exact (neg_le_of_neg_le (le_max_right 0 (-k))).trans hx
  have hlog := logSobolev_four_of_critical_bound (S.family.metric t) hC τmax
    (hcrit _ (hequiv t ht))
  simpa only [flowW, hdim, hs] using w_density_lower_of_logSobolev_four (S.family.metric t)
    (le_max_left 0 (-k)) hlow hlog τ hτ hu hp hm

/-- One constant for every basepoint time and every bounded positive scale of a smooth
Ricci flow on a closed four-manifold over a finite half-open interval. -/
theorem flowW_uniform_lower_four_closedOpen [NeZero (Module.finrank ℝ E)]
    [BoundarylessManifold I M] {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 4) (τmax : ℝ) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ τ ∈ Ioc 0 τmax, ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u →
      (∀ x, 0 < u x) → (∫ x, u x ∂(riemannianVolumeMeasure I M (S.family.metric t))) = 1 →
      B ≤ flowW S t τ u := by
  have hhalf : T / 2 < T := by linarith
  have hin : Icc 0 (T / 2) ⊆ (RealTimeInterval.closedOpen 0 T hT).carrier :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hhalf⟩
  obtain ⟨B₀, h₀⟩ := flowW_uniform_lower_four_on_compact S hS hdim isCompact_Icc hin τmax
  obtain ⟨B₁, h₁⟩ := flowW_uniform_lower_four S hS hdim
    (a₀ := T / 4) (a := T / 2) (τmax := τmax + T + 1) (by linarith)
  refine ⟨min B₀ B₁, ?_⟩
  intro t ht τ hτ u hu hp hm
  by_cases hearly : t ≤ T / 2
  · exact (min_le_left _ _).trans (h₀ t ⟨ht.1, hearly⟩ τ hτ hu hp hm)
  have hr : Icc (T / 4) t ⊆ (RealTimeInterval.closedOpen 0 T hT).regular := by
    intro s hs
    exact ⟨lt_of_lt_of_le (by linarith : 0 < T / 4) hs.1, hs.2.trans_lt ht.2⟩
  exact (min_le_right _ _).trans (h₁ (le_of_not_ge hearly) hr t ⟨le_of_not_ge hearly, le_rfl⟩
    hτ.1 (by linarith [ht.2, hτ.2]) hu hp hm)

end BryantBlueprint
