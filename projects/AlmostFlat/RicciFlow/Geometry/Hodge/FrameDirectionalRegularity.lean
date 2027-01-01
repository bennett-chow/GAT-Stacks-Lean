/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameChartDirectional
import RicciFlow.Analysis.Sobolev.CompactMultiplier
import RicciFlow.Analysis.Sobolev.ChartWeakDerivative
import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartAe
import DifferentialGeometry.Analysis.Sobolev.Chart.ChartPullbackLp

/-!
# Higher regularity of actual completed coefficient derivatives

A coefficient with chart Sobolev order m+1 has actual completed directional
and frame derivatives of order m. The proof uses the actual POU-localized
coordinate identity, proves compact a.e. support of its weak partials, and
applies smooth local multiplication. The pinned a.e. cross-chart theorem
transports these actual local derivatives back to every chart.

No smoothness of the completed input is assumed. Positive model dimension is
inherited from the pinned cross-chart producer. The metric and model norm stay
separate. This is qualitative regularity for fixed smooth geometry.
-/
noncomputable section
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff BigOperators Topology
namespace DifferentialGeometry.Geometry.Hodge.Frame
open Analysis.Laplacian Integral.Measure Analysis.Sobolev.Chart
  Analysis.Sobolev.Euclidean Analysis.Sobolev.Chart.ChartTower
  Analysis.Laplacian.H1ComplWeakPartialLimit Analysis.Laplacian.H1ComplGradientH1LipschitzBound
  Analysis.Laplacian.ChartPushedWeakPartialOnVolume
  Analysis.Laplacian.H1ComplGradientChartBridge Analysis.Laplacian.ChartBilinearH1Compl
  Analysis.Laplacian.LaplacianDomainChartData
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private theorem chartPartial_ae_zero_off_pou
    (g : SmoothRiemannianMetric I M) (u : H1Compl g) {m : ℕ}
    (hu : MemWkpChart (I := I) (m + 1) 2 (H1ComplToLp g u : M → ℝ))
    (a : M) (j : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂volume.restrict (chartTargetEuclid (I := I) a),
      y ∉ chartImagePOUTsupport (I := I) a →
        (chartPushedWeakPartialLp g a j (chartPushedPartialLipschitzCanonical g a j) u
          : EuclN → ℝ) y = 0 := by
  let f : M → ℝ := H1ComplToLp g u
  let r := chartPushedRaw I a (fun x => (chartAtlasPOU I M a : M → ℝ) x * f x)
  let Ω := chartTargetEuclid (I := I) a
  have hΩ : IsOpen Ω := chartTargetEuclid_isOpen (I := I) a
  have hr : MemWkp (m + 1) 2 r Ω :=
    memWkp_chartPushedRaw_pou_mul_of_memWkpChart (by norm_num) hu a
  have hs : tsupport r ⊆ chartImagePOUTsupport (I := I) a :=
    tsupport_chartPushedRaw_pou_mul_subset a f
  have he := (chartPushedWeakPartialLp_ae_chosen_of_memW1p g a u (hu a).memW1p j).trans
    (chosenWeakPartialOrZero_ae_congr (by norm_num) hΩ
      (chartPushed_eq_chartPushedRaw_pou_ae (chartAtlasPOU I M) a f) j)
  have hz := chosenWeakPartialOrZero_ae_zero_on_sdiff_tsupport (by norm_num) hΩ hr.memW1p j
  have hz' := (ae_restrict_iff' (hΩ.sdiff (isClosed_tsupport r)).measurableSet).mp hz
  filter_upwards [he, hz'.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem hΩ.measurableSet] with y he hz hy hnot
  rw [he]
  exact hz ⟨hy, fun h => hnot (hs h)⟩

private theorem memWkpChart_of_local [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (a : M) {m : ℕ} {f : M → ℝ} {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (chartAt H a).source) (hf : Measurable f)
    (hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ K → f x = 0)
    (hmem : MemWkp m 2 (chartPushedRaw I a f) (chartTargetEuclid (I := I) a)) :
    MemWkpChart (I := I) m 2 f := by
  classical
  let fK := K.indicator f
  let K' := (fun x : M => toEuclidean (extChartAt I a x)) '' K
  have he : f =ᵐ[riemannianVolumeMeasure I M g] fK := by
    filter_upwards [hz] with x hx
    by_cases h : x ∈ K
    · exact (Set.indicator_of_mem h f).symm
    · rw [hx h, show fK x = 0 from Set.indicator_of_notMem h f]
  have hraw := chartPushedRaw_aeEq_of_ae_eq_riemannianMeasure g a hf
    (hf.indicator hK.measurableSet) he
  have hK' : IsCompact K' := chartImage_isCompact_of_compact_in_source a hK hKs
  have hzero : chartPushedRaw I a f =ᵐ[
      volume.restrict (chartTargetEuclid (I := I) a \ K')] 0 := by
    have hraw' : chartPushedRaw I a f =ᵐ[
        volume.restrict (chartTargetEuclid (I := I) a \ K')] chartPushedRaw I a fK :=
      hraw.filter_mono (ae_mono (Measure.restrict_mono_set volume Set.sdiff_subset))
    filter_upwards [hraw', ae_restrict_mem
      ((chartTargetEuclid_isOpen (I := I) a).measurableSet.diff hK'.measurableSet)]
      with y hy hys
    rw [hy, chartPushedRaw_apply_of_mem a _ hys.1]
    apply Set.indicator_of_notMem
    intro hx
    apply hys.2
    refine ⟨(extChartAt I a).symm (toEuclidean.symm y), hx, ?_⟩
    have ht : toEuclidean.symm y ∈ (extChartAt I a).target := by
      rcases hys.1 with ⟨z, hz, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    dsimp only
    rw [(extChartAt I a).right_inv ht, ContinuousLinearEquiv.apply_symm_apply]
  have hpull : f =ᵐ[riemannianVolumeMeasure I M g]
      chartPullback I a (chartPushedRaw I a f) := by
    filter_upwards [hz] with x hx
    by_cases hs : x ∈ (chartAt H a).source
    · rw [chartPullback_apply_of_mem a _ hs,
        chartPushedRaw_apply_of_mem a _
          ⟨extChartAt I a x, (extChartAt I a).map_source
            (by simpa only [extChartAt_source] using hs), rfl⟩,
        ContinuousLinearEquiv.symm_apply_apply,
        (extChartAt I a).left_inv (by simpa only [extChartAt_source] using hs)]
    · rw [chartPullback_apply_of_notMem a _ hs, hx (fun h => hs (hKs h))]
  intro b
  have hb := (crossChartAeJoint m (by norm_num) (by norm_num) b a hK hKs).choose_spec.2
    hmem hzero
  apply (MemWkp_congr_ae (by norm_num) (chartTargetEuclid_isOpen (I := I) b)
    (chartPushed_aeEq_of_ae_eq_riemannianMeasure g b hf
      (measurable_chartPullback a (chartPushedRaw_measurable a hf)) hpull)).mpr
  exact hb.1


variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

private theorem localized_memWkpChart [NeZero (Module.finrank ℝ E)]
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k m : ℕ}
    (u : FrameH1 g X k) (v : Fin k → ι)
    (hu : MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth k v (FrameH1.value g X k u) : M → ℝ))
    (a : M) : MemWkpChart (I := I) m 2
      (localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a u : M → ℝ) := by
  classical
  let c := coefficientH1 g X hframe horth k v u
  have hc : MemWkpChart (I := I) (m + 1) 2 (H1ComplToLp g c : M → ℝ) := by
    simpa only [c, coefficientH1_value] using hu
  let Ω := chartTargetEuclid (I := I) a
  have hΩ : IsOpen Ω := chartTargetEuclid_isOpen (I := I) a
  let q (j : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
    chartPushedWeakPartialLp g a j (chartPushedPartialLipschitzCanonical g a j) c
  have hm (j : Fin (Module.finrank ℝ E)) :
      MemWkp m 2 (fun y => vectorFieldInChart a Y y j * q j y) Ω := by
    apply MemWkp.mul_contDiffOn_of_ae_zero_off_compact (by norm_num) hΩ
      (chartImagePOUTsupport_isCompact (I := I) a)
      (chartImagePOUTsupport_subset_target (I := I) a)
    · exact (EuclideanSpace.proj j).contDiff.comp_contDiffOn
        (vectorFieldInChart_contDiffOn a Y)
    · exact chartPushedWeakPartialLp_memWkp g a c (hc a) j
    · exact chartPartial_ae_zero_off_pou g c hc a j
  have hsum : MemWkp m 2
      (fun y => ∑ j : Fin (Module.finrank ℝ E), vectorFieldInChart a Y y j * q j y) Ω := by
    have hall (s : Finset (Fin (Module.finrank ℝ E))) : MemWkp m 2
        (fun y => ∑ j ∈ s, vectorFieldInChart a Y y j * q j y) Ω := by
      induction s using Finset.induction_on with
      | empty => simpa using (MemWkp_zero_fun (p := 2) (by norm_num) hΩ (k := m))
      | @insert j s hj ih =>
        simpa only [Finset.sum_insert hj] using (hm j).add (by norm_num) hΩ ih
    exact hall Finset.univ
  apply memWkpChart_of_local g a
    (isClosed_tsupport (chartAtlasPOU I M a : M → ℝ)).isCompact
    (chartAtlasPOU_isSubordinate I M a) (Lp.stronglyMeasurable _).measurable
    (localizedCoefficientVectorDerivativeLp_ae_zero_off_support g X hframe horth Y u v a)
  exact (MemWkp_congr_ae (by norm_num) hΩ
    (localizedCoefficientVectorDerivativeLp_chart_ae g X hframe horth Y u v a)).mpr hsum

/-- Actual completed directional derivatives lower coefficient Sobolev order by one. -/
theorem coefficientVectorDerivativeLp_memWkpChart [NeZero (Module.finrank ℝ E)]
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k m : ℕ}
    (u : FrameH1 g X k) (v : Fin k → ι)
    (hu : MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth k v (FrameH1.value g X k u) : M → ℝ)) :
    MemWkpChart (I := I) m 2 (coefficientVectorDerivativeLp g X Y k v u : M → ℝ) := by
  let S := chartAtlasPOUFinset (I := I) (M := M)
  let z (a : M) := localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a u
  have he : (coefficientVectorDerivativeLp g X Y k v u : M → ℝ) =ᵐ[
      riemannianVolumeMeasure I M g] (fun x => ∑ a ∈ S, z a x) := by
    rw [coefficientVectorDerivativeLp_eq_sum_localized g X hframe horth Y u v]
    simpa only [Finset.sum_fn] using Lp.coeFn_finsetSum S z
  have hm : (∑ a ∈ S, (z a : M → ℝ)) ∈
      wkpChartSubmodule (I := I) (M := M) m 2 (by norm_num) := by
    apply Submodule.sum_mem
    intro a _
    exact localized_memWkpChart g X hframe horth Y u v hu a
  have hm' : MemWkpChart (I := I) m 2 (fun x => ∑ a ∈ S, z a x) := by
    change MemWkpChart (I := I) m 2 (∑ a ∈ S, (z a : M → ℝ)) at hm
    simpa only [Finset.sum_fn] using hm
  exact (MemWkpChart_congr_chartPushed_ae (by norm_num) (fun b =>
    chartPushed_aeEq_of_ae_eq_riemannianMeasure g b
      (Lp.stronglyMeasurable _).measurable
      (Finset.measurable_sum _ fun a _ => (Lp.stronglyMeasurable (z a)).measurable) he)).mpr hm'

/-- Actual completed derivatives along frame vectors have the same Sobolev loss. -/
theorem coefficientDerivativeLp_memWkpChart [NeZero (Module.finrank ℝ E)]
    {k m : ℕ} (u : FrameH1 g X k) (i : ι) (v : Fin k → ι)
    (hu : MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth k v (FrameH1.value g X k u) : M → ℝ)) :
    MemWkpChart (I := I) m 2 (coefficientDerivativeLp g X k i v u : M → ℝ) := by
  have he : coefficientDerivativeLp g X k i v u =
      coefficientVectorDerivativeLp g X (X i) k v u := by
    refine (toFrameH1_denseRange g X k).induction ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) u
    rintro _ ⟨α, rfl⟩
    rw [coefficientDerivativeLp_smooth, coefficientVectorDerivativeLp_smooth g X hframe horth]
  rw [he]
  exact coefficientVectorDerivativeLp_memWkpChart g X hframe horth (X i) u v hu

end DifferentialGeometry.Geometry.Hodge.Frame
