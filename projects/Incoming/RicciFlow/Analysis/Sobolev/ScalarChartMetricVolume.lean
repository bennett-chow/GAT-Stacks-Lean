/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarChartMetric
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Integrability

/-!
# Physical volume for local inverse-Gram fields

Transport covariant local L² data to the actual Riemannian volume inside a
precompact chart. Field assertions stay on this domain; no boundary extension
or global tangent-field norm is asserted.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal Matrix

namespace DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Eucl" => EuclideanSpace ℝ Idx

private def coord (α : M) (x : M) : Eucl := toEuclidean (extChartAt I α x)
private def invcoord (α : M) (y : Eucl) : M :=
  (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
private def dom (α : M) (O : Set Eucl) : Set M :=
  (chartAt H α).source ∩ coord (I := I) α ⁻¹' O

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma inv_target (α : M) {O : Set Eucl}
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) {y : Eucl}
    (hy : y ∈ closure O) :
    (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
  obtain ⟨z, hz, rfl⟩ := hOs hy
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma inv_source (α : M) {O : Set Eucl}
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) {y : Eucl}
    (hy : y ∈ closure O) : invcoord (I := I) α y ∈ (chartAt H α).source := by
  simpa only [invcoord, extChartAt_source_eq_chartAt_source] using
    (extChartAt I α).map_target (inv_target α hOs hy)

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma coord_inv (α : M) {O : Set Eucl}
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) {y : Eucl}
    (hy : y ∈ closure O) : coord (I := I) α (invcoord (I := I) α y) = y := by
  simp only [coord, invcoord, (extChartAt I α).right_inv (inv_target α hOs hy),
    ContinuousLinearEquiv.apply_symm_apply]

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma inv_coord (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    invcoord (I := I) α (coord (I := I) α x) = x := by
  simpa only [invcoord, coord, ContinuousLinearEquiv.symm_apply_apply] using
    (extChartAt I α).left_inv (by simpa only [extChartAt_source] using hx)

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma dom_open (α : M) {O : Set Eucl} (hO : IsOpen O) :
    IsOpen (dom (I := I) α O) := by
  have hc : ContinuousOn (coord (I := I) α) (chartAt H α).source := by
    change ContinuousOn (fun x : M => toEuclidean (extChartAt I α x)) (chartAt H α).source
    simpa only [extChartAt_source, Function.comp_def] using
      (toEuclidean (E := E)).continuous.comp_continuousOn (continuousOn_extChartAt (I := I) α)
  exact hc.isOpen_inter_preimage (chartAt H α).open_source hO

private lemma volume_on_dom (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hOc : IsCompact (closure O)) (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    (riemannianVolumeMeasure I M g).restrict (dom (I := I) α O) =
      (chartLocalMeasure g α).restrict (dom (I := I) α O) := by
  let K := invcoord (I := I) α '' closure O
  have hK : IsCompact K := hOc.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn
      (fun _ hy => inv_target α hOs hy))
  have hKs : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    exact inv_source α hOs hy
  have hWK : dom (I := I) α O ⊆ K := by
    intro x hx
    exact ⟨coord (I := I) α x, subset_closure hx.2, inv_coord α hx.1⟩
  calc
    _ = ((riemannianVolumeMeasure I M g).restrict K).restrict (dom (I := I) α O) :=
      (Measure.restrict_restrict_of_subset hWK).symm
    _ = ((chartLocalMeasure g α).restrict K).restrict (dom (I := I) α O) := by
      rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKs]
    _ = _ := Measure.restrict_restrict_of_subset hWK

private def coordOn (α : M) (O : Set Eucl) : M → Eucl :=
  (dom (I := I) α O).indicator (coord (I := I) α)

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma coordOn_measurable (α : M) {O : Set Eucl} (hO : IsOpen O) :
    Measurable (coordOn (I := I) α O) := by
  classical
  have hc : ContinuousOn (coord (I := I) α) (dom (I := I) α O) := by
    apply ContinuousOn.mono _ inter_subset_left
    change ContinuousOn (fun x : M => toEuclidean (extChartAt I α x)) (chartAt H α).source
    simpa only [extChartAt_source, Function.comp_def] using
      (toEuclidean (E := E)).continuous.comp_continuousOn (continuousOn_extChartAt (I := I) α)
  exact hc.measurable_piecewise continuousOn_const (dom_open α hO).measurableSet

omit [T2Space M] [SigmaCompactSpace M] in
private lemma density_measurable (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    AEMeasurable (fun y => ENNReal.ofReal (chartDensity g α (invcoord (I := I) α y)))
      (volume.restrict O) := by
  apply ENNReal.measurable_ofReal.comp_aemeasurable
  apply ContinuousOn.aemeasurable _ hO.measurableSet
  exact (Chart.chartDensity_symm_continuousOn_target g α).comp
    (toEuclidean (E := E)).symm.continuous.continuousOn
    (fun _ hy => inv_target α hOs (subset_closure hy))

private lemma coordOn_map (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ((riemannianVolumeMeasure I M g).restrict (dom (I := I) α O)).map
        (coordOn (I := I) α O) =
      (volume.restrict O).withDensity
        (fun y => ENNReal.ofReal (chartDensity g α (invcoord (I := I) α y))) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (coordOn_measurable α hO), volume_on_dom g α hOc hOs,
    ← lintegral_indicator (dom_open α hO).measurableSet,
    chartLocalMeasure_lintegral g α ((hf.fun_comp (coordOn_measurable α hO)).indicator
      (dom_open α hO).measurableSet)]
  let e := toEuclidean (E := E)
  let q := fun y : Eucl => ENNReal.ofReal (chartDensity g α (invcoord (I := I) α y)) * f y
  have hA : MeasurableSet (e ⁻¹' O) := hO.measurableSet.preimage e.continuous.measurable
  have hAt : e ⁻¹' O ⊆ (extChartAt I α).target := by
    intro y hy
    have ht := inv_target α hOs (subset_closure hy)
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using ht
  calc
    _ = ∫⁻ y in (extChartAt I α).target, (e ⁻¹' O).indicator (fun y => q (e y)) y
        ∂modelHaar (E := E) := by
      apply setLIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
      intro y hy
      have hs : (extChartAt I α).symm y ∈ (chartAt H α).source := by
        simpa only [extChartAt_source] using (extChartAt I α).map_target hy
      have hz : coord (I := I) α ((extChartAt I α).symm y) = e y := by
        simp only [coord, (extChartAt I α).right_inv hy, e]
      dsimp only
      by_cases hyo : e y ∈ O
      · have hw : (extChartAt I α).symm y ∈ dom (I := I) α O := by
          refine ⟨hs, ?_⟩
          change coord (I := I) α ((extChartAt I α).symm y) ∈ O
          rw [hz]
          exact hyo
        rw [indicator_of_mem hw, coordOn, indicator_of_mem hw, hz,
          indicator_of_mem (show y ∈ e ⁻¹' O from hyo)]
        simp only [q, invcoord, e, ContinuousLinearEquiv.symm_apply_apply]
      · have hw : (extChartAt I α).symm y ∉ dom (I := I) α O :=
          fun h => hyo (hz ▸ h.2)
        rw [indicator_of_notMem hw, mul_zero, indicator_of_notMem (show y ∉ e ⁻¹' O from hyo)]
    _ = ∫⁻ y in e ⁻¹' O, q (e y) ∂modelHaar (E := E) := by
      rw [lintegral_indicator hA, Measure.restrict_restrict_of_subset hAt]
    _ = ∫⁻ y in O, q y := by
      have he : MeasurePreserving e (modelHaar (E := E)) volume :=
        ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
      exact he.setLIntegral_comp_preimage_emb
        e.toHomeomorph.toMeasurableEquiv.measurableEmbedding q O
    _ = _ := (lintegral_withDensity_eq_lintegral_mul₀
      (density_measurable g α hO hOs) hf.aemeasurable).symm

private lemma ae_on_dom (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) {P : M → Prop}
    (hP : ∀ᵐ y ∂volume.restrict O, P (invcoord (I := I) α y)) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict (dom (I := I) α O), P x := by
  have hw := (withDensity_absolutelyContinuous (volume.restrict O)
    (fun y => ENNReal.ofReal (chartDensity g α (invcoord (I := I) α y)))).ae_le hP
  rw [← coordOn_map g α hO hOc hOs] at hw
  have hp := (Measure.tendsto_ae_map (coordOn_measurable α hO).aemeasurable) hw
  filter_upwards [hp, ae_restrict_mem (dom_open α hO).measurableSet] with x hx hxd
  change P (invcoord (I := I) α (coordOn (I := I) α O x)) at hx
  simpa only [coordOn, indicator_of_mem hxd, inv_coord α hxd.1] using hx

private lemma measurable_on_dom (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) {f : M → ℝ}
    (hf : AEStronglyMeasurable (fun y => f (invcoord (I := I) α y)) (volume.restrict O)) :
    AEStronglyMeasurable f ((riemannianVolumeMeasure I M g).restrict (dom (I := I) α O)) := by
  have hw := hf.mono_ac (withDensity_absolutelyContinuous (volume.restrict O)
    (fun y => ENNReal.ofReal (chartDensity g α (invcoord (I := I) α y))))
  rw [← coordOn_map g α hO hOc hOs] at hw
  refine (hw.comp_measurable (coordOn_measurable α hO)).congr ?_
  filter_upwards [ae_restrict_mem (dom_open α hO).measurableSet] with x hx
  simp only [Function.comp_apply, coordOn, indicator_of_mem hx, inv_coord α hx.1]

private lemma integral_on_dom (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) {f : M → ℝ}
    (hf : Integrable (fun y => f (invcoord (I := I) α y) *
      chartDensity g α (invcoord (I := I) α y)) (volume.restrict O)) :
    Integrable f ((riemannianVolumeMeasure I M g).restrict (dom (I := I) α O)) ∧
    (∫ x in dom (I := I) α O, f x ∂riemannianVolumeMeasure I M g) =
      ∫ y in O, f (invcoord (I := I) α y) * chartDensity g α (invcoord (I := I) α y) := by
  let ρ := fun y => ENNReal.ofReal (chartDensity g α (invcoord (I := I) α y))
  let ν := (volume.restrict O).withDensity ρ
  let μ := (riemannianVolumeMeasure I M g).restrict (dom (I := I) α O)
  let q := fun y => f (invcoord (I := I) α y)
  have hρ := density_measurable g α hO hOs
  have hfinite : ∀ᵐ y ∂volume.restrict O, ρ y < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun y => (ρ y).toReal • q y) =ᵐ[volume.restrict O]
      (fun y => q y * chartDensity g α (invcoord (I := I) α y)) := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    have hj := (Chart.chartDensity_pos_on_target g α (inv_target α hOs (subset_closure hy))).le
    simp only [ρ, invcoord, ENNReal.toReal_ofReal hj, smul_eq_mul, mul_comm]
  have hq : Integrable q ν :=
    (integrable_withDensity_iff_integrable_smul₀' hρ hfinite).mpr (hf.congr heq.symm)
  have hmap : μ.map (coordOn (I := I) α O) = ν := coordOn_map g α hO hOc hOs
  have hpres : MeasurePreserving (coordOn (I := I) α O) μ ν :=
    ⟨coordOn_measurable α hO, hmap⟩
  have hcomp : (q ∘ coordOn (I := I) α O) =ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem (dom_open α hO).measurableSet] with x hx
    simp only [Function.comp_apply, q, coordOn, indicator_of_mem hx, inv_coord α hx.1]
  refine ⟨(hpres.integrable_comp_of_integrable hq).congr hcomp, ?_⟩
  calc
    (∫ x, f x ∂μ) = ∫ x, q (coordOn (I := I) α O x) ∂μ := integral_congr_ae hcomp.symm
    _ = ∫ y, q y ∂ν := by
      rw [← hmap]
      exact (integral_map (coordOn_measurable α hO).aemeasurable
        (by simpa only [hmap] using hq.aestronglyMeasurable)).symm
    _ = ∫ y in O, (ρ y).toReal • q y :=
      integral_withDensity_eq_integral_toReal_smul₀ hρ hfinite q
    _ = _ := integral_congr_ae heq

/-- Arbitrary covariant chart L² tuples reconstruct fields with finite actual
Riemannian-volume pairing and energy on the chart domain. Constants depend only
on geometry, and the pairing transport has coefficient one. -/
theorem exists_chartMetricVector_riemannianVolume_bounds
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let z := fun x : M => toEuclidean (extChartAt I α x)
    let W := (chartAt H α).source ∩ z ⁻¹' O
    let J := fun y : Eucl => chartDensity g α (κ y)
    let A := fun y : Eucl => chartGramMatrix g α (κ y)
    let B := fun y : Eucl => chartInvGramMatrix g α (κ y)
    let νO : Measure Eucl := volume.restrict O
    let μW := (riemannianVolumeMeasure (I := I) (M := M) g).restrict W
    let V := fun (b : Idx → Eucl → ℝ) (y : Eucl) =>
      chartMetricVector g α (κ y) (fun i => b i y)
    let F := fun (b : Idx → Eucl → ℝ) (x : M) =>
      chartMetricVector g α x (fun i => b i (z x))
    IsOpen W ∧ MeasurableSet W ∧
    ∃ jMax c : ℝ, 0 < jMax ∧ 0 < c ∧
      (∀ y ∈ closure O, 0 < J y ∧ J y ≤ jMax) ∧
      (∀ y ∈ closure O, ∀ ξ : Idx → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A y *ᵥ ξ)) ∧
      ∀ β γ : Idx → Lp ℝ 2 νO,
      let b : Idx → Eucl → ℝ := fun i => β i
      let d : Idx → Eucl → ℝ := fun i => γ i
      (∀ y ∈ O, (F b (κ y) : E) = (V b y : E)) ∧
      (∀ i, AEStronglyMeasurable
        (fun x => (chartInvGramMatrix g α x *ᵥ (fun j => b j (z x))) i) μW) ∧
      (∀ i, (fun x => g.inner x (F b x) (chartBasisVecFiber (I := I) α i x))
        =ᵐ[μW] (fun x => b i (z x))) ∧
      Integrable (fun x => g.inner x (F b x) (F d x)) μW ∧
      Integrable (fun y => ((fun i => b i y) ⬝ᵥ (B y *ᵥ (fun i => d i y))) * J y) νO ∧
      (∫ x, g.inner x (F b x) (F d x) ∂μW) =
        ∫ y, ((fun i => b i y) ⬝ᵥ (B y *ᵥ (fun i => d i y))) * J y ∂νO ∧
      Integrable (fun x => g.inner x (F b x) (F b x)) μW ∧
      (∫ x, g.inner x (F b x) (F b x) ∂μW) ≤
        (jMax / c) * ∑ i, ‖β i‖ ^ 2 ∧
      Integrable (fun x => g.inner x (F b x - F d x) (F b x - F d x)) μW ∧
      (∫ x, g.inner x (F b x - F d x) (F b x - F d x) ∂μW) =
        ∫ y, g.inner (κ y) (V b y - V d y) (V b y - V d y) * J y ∂νO ∧
      (∫ x, g.inner x (F b x - F d x) (F b x - F d x) ∂μW) ≤
        (jMax / c) * ∑ i, ‖β i - γ i‖ ^ 2 ∧
      ∀ b' : Idx → Eucl → ℝ, (∀ i, b' i =ᵐ[νO] b i) →
        (fun x => (F b' x : E)) =ᵐ[μW] (fun x => (F b x : E)) := by
  dsimp only
  refine ⟨dom_open α hO, (dom_open α hO).measurableSet, ?_⟩
  obtain ⟨jMax, c, hjMax, hc, hJ, hA, hbds⟩ :=
    exists_chartMetricVector_L2_bounds g α hO hOc hOs
  refine ⟨jMax, c, hjMax, hc, hJ, hA, ?_⟩
  intro β γ
  let b : Idx → Eucl → ℝ := fun i => β i
  let d : Idx → Eucl → ℝ := fun i => γ i
  let F := fun (b : Idx → Eucl → ℝ) (x : M) =>
    chartMetricVector g α x (fun i => b i (coord (I := I) α x))
  let V := fun (b : Idx → Eucl → ℝ) (y : Eucl) =>
    chartMetricVector g α (invcoord (I := I) α y) (fun i => b i y)
  have hFV (a : Idx → Eucl → ℝ) {y : Eucl} (hy : y ∈ O) :
      F a (invcoord (I := I) α y) = V a y := by
    simp only [F, V, coord_inv α hOs (subset_closure hy)]
  obtain ⟨hcoeff, _, _, hpair, hcross, hcrossEq, hdiag, hdiff, hdiffBound, _⟩ := hbds β γ
  have hcross' : Integrable (fun y =>
      g.inner (invcoord (I := I) α y) (F b (invcoord (I := I) α y))
        (F d (invcoord (I := I) α y)) * chartDensity g α (invcoord (I := I) α y))
      (volume.restrict O) := by
    apply hcross.congr
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    simp only [F, coord, invcoord, b, d,
      (extChartAt I α).right_inv (inv_target α hOs (subset_closure hy)),
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have ht := integral_on_dom g α hO hOc hOs
    (f := fun x => g.inner x (F b x) (F d x)) hcross'
  have hcrossCov : Integrable (fun y => ((fun i => b i y) ⬝ᵥ
      (chartInvGramMatrix g α (invcoord (I := I) α y) *ᵥ (fun i => d i y))) *
      chartDensity g α (invcoord (I := I) α y)) (volume.restrict O) := by
    apply hcross.congr
    filter_upwards [hpair] with y hy
    exact congrArg (fun t => t * chartDensity g α (invcoord (I := I) α y)) hy
  have hdiagInt := (hbds β β).2.2.2.2.1
  have hdiag' : Integrable (fun y =>
      g.inner (invcoord (I := I) α y) (F b (invcoord (I := I) α y))
        (F b (invcoord (I := I) α y)) * chartDensity g α (invcoord (I := I) α y))
      (volume.restrict O) := by
    apply hdiagInt.congr
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    simp only [F, coord, invcoord, b,
      (extChartAt I α).right_inv (inv_target α hOs (subset_closure hy)),
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have htdiag := integral_on_dom g α hO hOc hOs
    (f := fun x => g.inner x (F b x) (F b x)) hdiag'
  have hdiff' : Integrable (fun y =>
      g.inner (invcoord (I := I) α y)
        (F b (invcoord (I := I) α y) - F d (invcoord (I := I) α y))
        (F b (invcoord (I := I) α y) - F d (invcoord (I := I) α y)) *
      chartDensity g α (invcoord (I := I) α y)) (volume.restrict O) := by
    apply hdiff.congr
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    simp only [F, coord, invcoord, b, d,
      (extChartAt I α).right_inv (inv_target α hOs (subset_closure hy)),
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have htdiff := integral_on_dom g α hO hOc hOs
    (f := fun x => g.inner x (F b x - F d x) (F b x - F d x)) hdiff'
  have heqCross : (∫ y in O, g.inner (invcoord (I := I) α y)
      (F b (invcoord (I := I) α y)) (F d (invcoord (I := I) α y)) *
      chartDensity g α (invcoord (I := I) α y)) =
      ∫ y in O, g.inner (invcoord (I := I) α y) (V b y) (V d y) *
        chartDensity g α (invcoord (I := I) α y) := by
    apply setIntegral_congr_fun hO.measurableSet
    intro y hy
    dsimp only
    rw [hFV b hy, hFV d hy]
  have heqDiag : (∫ y in O, g.inner (invcoord (I := I) α y)
      (F b (invcoord (I := I) α y)) (F b (invcoord (I := I) α y)) *
      chartDensity g α (invcoord (I := I) α y)) =
      ∫ y in O, g.inner (invcoord (I := I) α y) (V b y) (V b y) *
        chartDensity g α (invcoord (I := I) α y) := by
    apply setIntegral_congr_fun hO.measurableSet
    intro y hy
    dsimp only
    rw [hFV b hy]
  have heqDiff : (∫ y in O, g.inner (invcoord (I := I) α y)
      (F b (invcoord (I := I) α y) - F d (invcoord (I := I) α y))
      (F b (invcoord (I := I) α y) - F d (invcoord (I := I) α y)) *
      chartDensity g α (invcoord (I := I) α y)) =
      ∫ y in O, g.inner (invcoord (I := I) α y) (V b y - V d y) (V b y - V d y) *
        chartDensity g α (invcoord (I := I) α y) := by
    apply setIntegral_congr_fun hO.measurableSet
    intro y hy
    dsimp only
    rw [hFV b hy, hFV d hy]
  refine ⟨fun y hy => hFV b hy, ?_, ?_, ht.1, hcrossCov,
    ht.2.trans (heqCross.trans hcrossEq), htdiag.1,
    (htdiag.2.trans heqDiag).le.trans hdiag, htdiff.1, htdiff.2.trans heqDiff,
    (htdiff.2.trans heqDiff).le.trans hdiffBound, ?_⟩
  · intro i
    apply measurable_on_dom g α hO hOc hOs
    apply (hcoeff i).congr
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    simp only [invcoord,
      (extChartAt I α).right_inv (inv_target α hOs (subset_closure hy)),
      ContinuousLinearEquiv.apply_symm_apply]
  · intro i
    filter_upwards [ae_restrict_mem (dom_open α hO).measurableSet] with x hx
    exact chartMetricVector_pairing g α hx.1 _ i
  · intro b' hb'
    apply ae_on_dom g α hO hOc hOs
    filter_upwards [ae_all_iff.mpr hb', ae_restrict_mem hO.measurableSet] with y hy hyo
    change (F b' (invcoord (I := I) α y) : E) = (F b (invcoord (I := I) α y) : E)
    rw [hFV b' hyo, hFV b hyo]
    exact congrArg (chartMetricVector g α (invcoord (I := I) α y)) (funext fun i => hy i)

end DifferentialGeometry.Tensor.Coordinates
