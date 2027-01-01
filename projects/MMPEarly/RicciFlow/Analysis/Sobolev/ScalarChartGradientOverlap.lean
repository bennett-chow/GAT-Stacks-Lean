/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarChartGradientVolume
import RicciFlow.Analysis.Sobolev.ScalarChartWeakPartial

/-!
# Physical compatibility of native H¹ gradients on chart overlaps

One genuine compact-core sequence approximates the native H¹ element on both
patches. Its two physical energy limits identify the local tangent fields almost
everywhere, including arbitrary representatives and restricted subdomains.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal Matrix

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev

private lemma ae_zero_of_vanishing_domination {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℝ) (q : ℕ → X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hq : ∀ n x, 0 ≤ q n x)
    (hi : ∀ n, Integrable (q n) μ)
    (hle : ∀ n x, f x ≤ q n x)
    (hlim : Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0)) : f =ᵐ[μ] 0 := by
  let h : X → ℝ≥0∞ := fun x => ⨅ n, ENNReal.ofReal (q n x)
  have hm : AEMeasurable h μ := AEMeasurable.iInf
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aestronglyMeasurable.aemeasurable)
  have ht : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (q n x) ∂μ) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫⁻ x, ENNReal.ofReal (q n x) ∂μ) =
        ENNReal.ofReal (∫ x, q n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hq n))).symm
    simpa only [heq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  have hz : (∫⁻ x, h x ∂μ) = 0 := le_antisymm
    (ge_of_tendsto' ht (fun n => lintegral_mono (fun x => iInf_le _ n))) bot_le
  have ha := (lintegral_eq_zero_iff' hm).mp hz
  filter_upwards [ha] with x hx
  have hb : ENNReal.ofReal (f x) ≤ h x :=
    le_iInf (fun n => ENNReal.ofReal_le_ofReal (hle n x))
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm (hb.trans hx.le) bot_le)) (hf x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Eucl" => EuclideanSpace ℝ Idx

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_difference_bound (g : SmoothRiemannianMetric I M) (x : M)
    (u v w : TangentSpace I x) :
    g.inner x (v - w) (v - w) ≤
      2 * (g.inner x (u - v) (u - v) + g.inner x (u - w) (u - w)) := by
  have h := metric_inner_self_nonneg g x ((u - v) + (u - w))
  simp only [map_add, map_sub, add_apply, sub_apply]
    at h ⊢
  rw [g.symm x v u, g.symm x w u, g.symm x w v] at h ⊢
  linarith

/-- Canonical local gradient fields of the same native H¹ element agree in physical volume
on their overlap, with finite zero metric-square difference energy. -/
theorem scalarChartGradientOnDomain_overlap
    (g : SmoothRiemannianMetric I M) (α δ : M) {O P : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hP : IsOpen P) (hPc : IsCompact (closure P))
    (hPs : closure P ⊆ Chart.chartTargetEuclid (I := I) δ)
    (a : TensorH1Compl g 0 0) :
    let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
    let W' := (chartAt H δ).source ∩ (fun x => toEuclidean (extChartAt I δ x)) ⁻¹' P
    let μV := (riemannianVolumeMeasure I M g).restrict (W ∩ W')
    let F := scalarChartGradientOnDomain g α hO hOc hOs a
    let F' := scalarChartGradientOnDomain g δ hP hPc hPs a
    let q := fun x => g.inner x (F x - F' x) (F x - F' x)
    Integrable q μV ∧ (∫ x, q x ∂μV) = 0 ∧
      (fun x => (F x : E)) =ᵐ[μV] (fun x => (F' x : E)) := by
  dsimp only
  let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
  let W' := (chartAt H δ).source ∩ (fun x => toEuclidean (extChartAt I δ x)) ⁻¹' P
  let μ := riemannianVolumeMeasure I M g
  let μV := μ.restrict (W ∩ W')
  let F := scalarChartGradientOnDomain g α hO hOc hOs a
  let F' := scalarChartGradientOnDomain g δ hP hPc hPs a
  obtain ⟨S, hS, _⟩ := exists_scalarChart_core_approximation g α hO hOc hOs a
  obtain ⟨_, _, _, _, _, _, _, _, _, hA⟩ :=
    exists_scalarChartGradientOnDomain_energy_bounds g α hO hOc hOs
  obtain ⟨_, _, _, _, _, _, _, _, _, hB⟩ :=
    exists_scalarChartGradientOnDomain_energy_bounds g δ hP hPc hPs
  let G := fun n x => gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x
  let eA := fun n x => g.inner x (G n x - F x) (G n x - F x)
  let eB := fun n x => g.inner x (G n x - F' x) (G n x - F' x)
  have hμA : μV ≤ μ.restrict W := Measure.restrict_mono_set μ inter_subset_left
  have hμB : μV ≤ μ.restrict W' := Measure.restrict_mono_set μ inter_subset_right
  have hIA (n : ℕ) : Integrable (eA n) (μ.restrict W) := ((hA a).1 (S n)).1
  have hIB (n : ℕ) : Integrable (eB n) (μ.restrict W') := ((hB a).1 (S n)).1
  have hNA (n : ℕ) (x : M) : 0 ≤ eA n x := metric_inner_self_nonneg g x _
  have hNB (n : ℕ) (x : M) : 0 ≤ eB n x := metric_inner_self_nonneg g x _
  have hLA : Tendsto (fun n => ∫ x, eA n x ∂μV) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg (hNA n))
      (fun n => integral_mono_measure hμA (ae_of_all _ (hNA n)) (hIA n))
      ((hA a).2.1 S hS).2
  have hLB : Tendsto (fun n => ∫ x, eB n x ∂μV) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg (hNB n))
      (fun n => integral_mono_measure hμB (ae_of_all _ (hNB n)) (hIB n))
      ((hB a).2.1 S hS).2
  let Q := fun n x => 2 * (eA n x + eB n x)
  have hQI (n : ℕ) : Integrable (Q n) μV :=
    ((hIA n).mono_measure hμA |>.add ((hIB n).mono_measure hμB)).const_mul 2
  have hQL : Tendsto (fun n => ∫ x, Q n x ∂μV) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫ x, Q n x ∂μV) =
        2 * ((∫ x, eA n x ∂μV) + ∫ x, eB n x ∂μV) := by
      rw [show Q n = fun x => 2 * (eA n x + eB n x) from rfl, integral_const_mul,
        integral_add ((hIA n).mono_measure hμA) ((hIB n).mono_measure hμB)]
    simpa only [heq, add_zero, mul_zero] using tendsto_const_nhds.mul (hLA.add hLB)
  have hz : (fun x => g.inner x (F x - F' x) (F x - F' x)) =ᵐ[μV] 0 :=
    ae_zero_of_vanishing_domination _ Q (fun x => metric_inner_self_nonneg g x _)
      (fun n x => mul_nonneg (by norm_num) (add_nonneg (hNA n x) (hNB n x))) hQI
      (fun n x => metric_difference_bound g x (G n x) (F x) (F' x)) hQL
  refine ⟨(integrable_zero M ℝ μV).congr hz.symm, ?_, ?_⟩
  · simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hz
  · filter_upwards [hz] with x hx
    by_contra hne
    exact (ne_of_gt (g.pos x (F x - F' x) (sub_ne_zero.mpr hne))) hx

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_error_of_ae_eq (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (F F' : ∀ x : M, TangentSpace I x)
    (h : (fun x => (F x : E)) =ᵐ[μ] (fun x => (F' x : E))) :
    Integrable (fun x => g.inner x (F x - F' x) (F x - F' x)) μ ∧
      (∫ x, g.inner x (F x - F' x) (F x - F' x) ∂μ) = 0 := by
  have hz : (fun x => g.inner x (F x - F' x) (F x - F' x)) =ᵐ[μ] 0 := by
    filter_upwards [h] with x hx
    simp only [hx, sub_self, map_zero, Pi.zero_apply]
  exact ⟨(integrable_zero M ℝ μ).congr hz.symm,
    by simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hz⟩

/-- Physical overlap compatibility restricts to every measurable subdomain. -/
theorem scalarChartGradientOnDomain_overlap_restrict
    (g : SmoothRiemannianMetric I M) (α δ : M) {O P : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hP : IsOpen P) (hPc : IsCompact (closure P))
    (hPs : closure P ⊆ Chart.chartTargetEuclid (I := I) δ)
    (a : TensorH1Compl g 0 0) (D : Set M) (hD : MeasurableSet D)
    (hsub : D ⊆ ((chartAt H α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) ∩
      ((chartAt H δ).source ∩ (fun x => toEuclidean (extChartAt I δ x)) ⁻¹' P)) :
    let μD := (riemannianVolumeMeasure I M g).restrict D
    let F := scalarChartGradientOnDomain g α hO hOc hOs a
    let F' := scalarChartGradientOnDomain g δ hP hPc hPs a
    let q := fun x => g.inner x (F x - F' x) (F x - F' x)
    Integrable q μD ∧ (∫ x, q x ∂μD) = 0 ∧
      (fun x => (F x : E)) =ᵐ[μD] (fun x => (F' x : E)) := by
  dsimp only
  have h := (scalarChartGradientOnDomain_overlap g α δ hO hOc hOs hP hPc hPs a).2.2
  have hr := h.restrict (s := D)
  rw [Measure.restrict_restrict hD, inter_eq_left.mpr hsub] at hr
  exact ⟨(metric_error_of_ae_eq g _ _ _ hr).1,
    (metric_error_of_ae_eq g _ _ _ hr).2, hr⟩

/-- Arbitrary a.e.-equal raw covariant representatives give the same physical tangent field
on every measurable subdomain of the overlap. No measurability of the raw
representatives is needed. -/
theorem scalarChartGradientOnDomain_overlap_representatives
    (g : SmoothRiemannianMetric I M) (α δ : M) {O P : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hP : IsOpen P) (hPc : IsCompact (closure P))
    (hPs : closure P ⊆ Chart.chartTargetEuclid (I := I) δ)
    (a : TensorH1Compl g 0 0) (b d : Idx → Eucl → ℝ)
    (hb : ∀ i, b i =ᵐ[volume.restrict O]
      (fun y => scalarChartPartial g α hO hOc hOs i a y))
    (hd : ∀ i, d i =ᵐ[volume.restrict P]
      (fun y => scalarChartPartial g δ hP hPc hPs i a y))
    (D : Set M) (hD : MeasurableSet D)
    (hsub : D ⊆ ((chartAt H α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) ∩
      ((chartAt H δ).source ∩ (fun x => toEuclidean (extChartAt I δ x)) ⁻¹' P)) :
    let μD := (riemannianVolumeMeasure I M g).restrict D
    let Fb := fun x => chartMetricVector g α x
      (fun i => b i (toEuclidean (extChartAt I α x)))
    let Fd := fun x => chartMetricVector g δ x
      (fun i => d i (toEuclidean (extChartAt I δ x)))
    let q := fun x => g.inner x (Fb x - Fd x) (Fb x - Fd x)
    Integrable q μD ∧ (∫ x, q x ∂μD) = 0 ∧
      (fun x => (Fb x : E)) =ᵐ[μD] (fun x => (Fd x : E)) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, hA⟩ :=
    exists_scalarChartGradientOnDomain_energy_bounds g α hO hOc hOs
  obtain ⟨_, _, _, _, _, _, _, _, _, hB⟩ :=
    exists_scalarChartGradientOnDomain_energy_bounds g δ hP hPc hPs
  have hFA := ((hA a).2.2.1 b hb).filter_mono
    (ae_mono (Measure.restrict_mono_set _ (hsub.trans inter_subset_left)))
  have hFB := ((hB a).2.2.1 d hd).filter_mono
    (ae_mono (Measure.restrict_mono_set _ (hsub.trans inter_subset_right)))
  have hc := (scalarChartGradientOnDomain_overlap_restrict g α δ hO hOc hOs
    hP hPc hPs a D hD hsub).2.2
  have hr := hFA.trans (hc.trans hFB.symm)
  exact ⟨(metric_error_of_ae_eq g _ _ _ hr).1,
    (metric_error_of_ae_eq g _ _ _ hr).2, hr⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
