/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarChartGradientVolume
import RicciFlow.Analysis.Sobolev.ScalarH1Projection
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.Topology.Sequences

/-!
# Sharp finite-patch energy for native scalar H¹

Disjoint measurable pieces of controlled charts have total canonical gradient
energy at most the native H¹ norm squared minus the actual scalar L² norm squared.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma sqrt_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : X → ℝ} (hq : Integrable q μ) (hn : ∀ x, 0 ≤ q x) :
    MemLp (fun x => Real.sqrt (q x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hq.aestronglyMeasurable)).mpr
  simpa only [Real.sq_sqrt (hn _)] using hq

private lemma sqrt_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : X → ℝ} (hq : Integrable q μ) (hn : ∀ x, 0 ≤ q x) :
    ‖(sqrt_memLp hq hn).toLp (fun x => Real.sqrt (q x))‖ ^ 2 = ∫ x, q x ∂μ := by
  rw [raw_norm_sq]
  simp only [Real.sq_sqrt (hn _)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma metric_reverse_triangle (g : SmoothRiemannianMetric I M)
    (x : M) (V W : TangentSpace I x) :
    |Real.sqrt (g.inner x V V) - Real.sqrt (g.inner x W W)| ≤
      Real.sqrt (g.inner x (V - W) (V - W)) := by
  have hsym : Real.sqrt (g.inner x (W - V) (W - V)) =
      Real.sqrt (g.inner x (V - W) (V - W)) := by
    have heq : W - V = (-1 : ℝ) • (V - W) := by simp
    rw [heq, sqrt_inner_smul]
    norm_num
  have hV := sqrt_inner_add_le g x (V - W) W
  have hW := sqrt_inner_add_le g x (W - V) V
  rw [sub_add_cancel] at hV hW
  rw [hsym] at hW
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma metric_energy_tendsto [MeasurableSpace M]
    (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (V : ℕ → ∀ x : M, TangentSpace I x) (F : ∀ x : M, TangentSpace I x)
    (hV : ∀ n, Integrable (fun x => g.inner x (V n x) (V n x)) μ)
    (hF : Integrable (fun x => g.inner x (F x) (F x)) μ)
    (herr : ∀ n, Integrable (fun x => g.inner x (V n x - F x) (V n x - F x)) μ)
    (hlim : Tendsto (fun n => ∫ x, g.inner x (V n x - F x) (V n x - F x) ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g.inner x (V n x) (V n x) ∂μ) atTop
      (𝓝 (∫ x, g.inner x (F x) (F x) ∂μ)) := by
  let Nv := fun n x => Real.sqrt (g.inner x (V n x) (V n x))
  let Nf := fun x => Real.sqrt (g.inner x (F x) (F x))
  let Ne := fun n x => Real.sqrt (g.inner x (V n x - F x) (V n x - F x))
  have hv n : MemLp (Nv n) 2 μ := sqrt_memLp (hV n) (fun x => metric_inner_self_nonneg g x _)
  have hf : MemLp Nf 2 μ := sqrt_memLp hF (fun x => metric_inner_self_nonneg g x _)
  have he n : MemLp (Ne n) 2 μ := sqrt_memLp (herr n) (fun x => metric_inner_self_nonneg g x _)
  have hen : Tendsto (fun n => ‖(he n).toLp (Ne n)‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, Ne,
      ← sqrt_norm_sq (herr _) (fun x => metric_inner_self_nonneg g x _),
      Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h
  have hb n : ‖(hv n).toLp (Nv n) - hf.toLp Nf‖ ≤ ‖(he n).toLp (Ne n)‖ := by
    rw [← (hv n).toLp_sub hf]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [((hv n).sub hf).coeFn_toLp, (he n).coeFn_toLp] with x hx hy
    rw [hx, hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact metric_reverse_triangle g x _ _
  have ht : Tendsto (fun n => (hv n).toLp (Nv n)) atTop (𝓝 (hf.toLp Nf)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hb hen)
  have hsq := ht.norm.pow 2
  simpa only [Nv, Nf, sqrt_norm_sq (hV _) (fun x => metric_inner_self_nonneg g x _),
    sqrt_norm_sq hF (fun x => metric_inner_self_nonneg g x _)] using hsq

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Actual-volume assertions use the native Borel measurable structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel by definition. -/
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma exists_core_sequence (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ∃ S : ℕ → SmoothCcTensorH1 g 0 0,
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) := by
  have hd := UniformSpace.Completion.denseRange_coe
    (α := SmoothCcTensorH1 g 0 0) a
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hd
  choose S hS using hu
  refine ⟨S, hlim.congr' (Eventually.of_forall (fun n => ?_))⟩
  exact (hS n).symm

private lemma core_gradient_integrable (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    Integrable (fun x => g.inner x
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x))
      (riemannianVolumeMeasure I M g) := by
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := TensorRSField.scalar0_smooth _
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact S.toCcTensor.hasCompactSupport
    intro x hx
    apply subset_tsupport S.toCcTensor.toFun
    rw [Function.mem_support] at hx ⊢
    intro hzero
    apply hx
    unfold f TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
    change (S.toCcTensor.toFun x)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ))
      Fin.elim0 = 0
    rw [hzero]
    rfl
  let Z := gradG g ⟨f, hf⟩
  have hcont : Continuous (fun x => g.inner x (Z x) (Z x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hfc
  intro x hx
  by_contra hxnot
  have hzero : gradFun g f x = 0 := by
    by_contra hne
    exact hxnot (support_gradFun_subset g f hne)
  apply hx
  change g.inner x (gradFun g f x) (gradFun g f x) = 0
  simp only [hzero, map_zero]

private lemma core_energy_eq (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    (∫ x, g.inner x (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      ∂riemannianVolumeMeasure I M g) =
    ‖smoothToTensorH1Compl g 0 0 S‖ ^ 2 -
      ‖scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S)‖ ^ 2 := by
  rw [scalarH1ToL2_smoothToTensorH1Compl, raw_norm_sq,
    smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    ← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
  simp only [pow_two]
  ring

private lemma local_integrable (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) :
    Integrable (fun x => g.inner x
      (scalarChartGradientOnDomain g α hO hOc hOs a x)
      (scalarChartGradientOnDomain g α hO hOc hOs a x))
      ((riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hall⟩ :=
    exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs
  exact (hall (fun i => scalarChartPartial g α hO hOc hOs i a)
    (fun i => scalarChartPartial g α hO hOc hOs i a)).2.2.2.1

private lemma local_energy_tendsto (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (D : Set M) (hDW : D ⊆ (chartAt H α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)
    (S : ℕ → SmoothCcTensorH1 g 0 0) (a : TensorH1Compl g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a)) :
    Tendsto (fun n => ∫ x in D, g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x)
      ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x in D, g.inner x
        (scalarChartGradientOnDomain g α hO hOc hOs a x)
        (scalarChartGradientOnDomain g α hO hOc hOs a x)
        ∂riemannianVolumeMeasure I M g)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hall⟩ :=
    exists_scalarChartGradientOnDomain_energy_bounds g α hO hOc hOs
  have hi n := (hall a).1 (S n)
  have ht := ((hall a).2.1 S hS).2
  apply metric_energy_tendsto g _
    (fun n x => gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x)
    (scalarChartGradientOnDomain g α hO hOc hOs a)
    (fun n => (core_gradient_integrable g (S n)).restrict)
    ((local_integrable g α hO hOc hOs a).mono_measure (Measure.restrict_mono hDW le_rfl))
    (fun n => (hi n).1.mono_measure (Measure.restrict_mono hDW le_rfl))
  exact squeeze_zero
    (fun n => integral_nonneg (fun x => metric_inner_self_nonneg g x _))
    (fun n => setIntegral_mono_set (hi n).1
      (Eventually.of_forall (fun x => metric_inner_self_nonneg g x _))
      (Eventually.of_forall hDW)) ht

/-- The sum of canonical gradient energies over disjoint measurable chart pieces
is bounded sharply by native H¹ energy minus actual scalar L² energy. -/
theorem sum_scalarChartGradientOnDomain_energy_le
    (g : SmoothRiemannianMetric I M) {κ : Type*} [Fintype κ]
    (α : κ → M) (O : κ → Set Eucl)
    (hO : ∀ i, IsOpen (O i)) (hOc : ∀ i, IsCompact (closure (O i)))
    (hOs : ∀ i, closure (O i) ⊆ Chart.chartTargetEuclid (I := I) (α i))
    (D : κ → Set M) (hD : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hDW : ∀ i, D i ⊆ (chartAt H (α i)).source ∩
      (fun x => toEuclidean (extChartAt I (α i) x)) ⁻¹' O i)
    (a : TensorH1Compl g 0 0) :
    let μ := riemannianVolumeMeasure I M g
    let F := fun i => scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i)
    (∀ i, Integrable (fun x => g.inner x (F i a x) (F i a x)) (μ.restrict (D i))) ∧
    (∑ i, ∫ x in D i, g.inner x (F i a x) (F i a x) ∂μ) ≤
      ‖a‖ ^ 2 - ‖scalarH1ToL2 g a‖ ^ 2 := by
  dsimp only
  refine ⟨fun i => (local_integrable g (α i) (hO i) (hOc i) (hOs i) a).mono_measure
    (Measure.restrict_mono (hDW i) le_rfl), ?_⟩
  obtain ⟨S, hS⟩ := exists_core_sequence g a
  have ht := tendsto_finsetSum Finset.univ (fun i _ =>
    local_energy_tendsto g (α i) (hO i) (hOc i) (hOs i) (D i) (hDW i) S a hS)
  have hr := (hS.norm.pow 2).sub
    ((((scalarH1ToL2 g).continuous.tendsto a).comp hS).norm.pow 2)
  apply le_of_tendsto_of_tendsto ht hr
  apply Eventually.of_forall
  intro n
  dsimp only [Function.comp_def]
  rw [← core_energy_eq g (S n)]
  rw [← integral_iUnion_fintype hD hdisj
    (fun _ => (core_gradient_integrable g (S n)).restrict)]
  exact setIntegral_le_integral (core_gradient_integrable g (S n))
    (Eventually.of_forall (fun x => metric_inner_self_nonneg g x _))

private lemma local_sub (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarChartGradientOnDomain g α hO hOc hOs (a - b) x : E))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)]
      (fun x => (scalarChartGradientOnDomain g α hO hOc hOs a x -
        scalarChartGradientOnDomain g α hO hOc hOs b x : E)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hall⟩ :=
    exists_scalarChartGradientOnDomain_energy_bounds g α hO hOc hOs
  let β := scalarChartPartial g α hO hOc hOs
  have heq := (hall (a - b)).2.2.1
    (fun i y => β i a y - β i b y) (fun i => by
      simp only [map_sub]
      exact (Lp.coeFn_sub (β i a) (β i b)).symm)
  filter_upwards [heq] with x hx
  have hsub (v w : Fin (Module.finrank ℝ E) → ℝ) :
      chartMetricVector g α x (v - w) =
        chartMetricVector g α x v - chartMetricVector g α x w := by
    simp only [chartMetricVector, Matrix.mulVec_sub, Pi.sub_apply, sub_smul,
      Finset.sum_sub_distrib]
  change chartMetricVector g α x
    ((fun i => β i a (toEuclidean (extChartAt I α x))) -
      (fun i => β i b (toEuclidean (extChartAt I α x)))) = _ at hx
  rw [hsub] at hx
  exact hx.symm

/-- The same sharp finite-patch estimate holds for the actual difference of the
canonical local fields, with the native H¹ difference and its scalar image. -/
theorem sum_scalarChartGradientOnDomain_sub_energy_le
    (g : SmoothRiemannianMetric I M) {κ : Type*} [Fintype κ]
    (α : κ → M) (O : κ → Set Eucl)
    (hO : ∀ i, IsOpen (O i)) (hOc : ∀ i, IsCompact (closure (O i)))
    (hOs : ∀ i, closure (O i) ⊆ Chart.chartTargetEuclid (I := I) (α i))
    (D : κ → Set M) (hD : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hDW : ∀ i, D i ⊆ (chartAt H (α i)).source ∩
      (fun x => toEuclidean (extChartAt I (α i) x)) ⁻¹' O i)
    (a b : TensorH1Compl g 0 0) :
    let μ := riemannianVolumeMeasure I M g
    let F := fun i => scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i)
    (∀ i, Integrable (fun x => g.inner x (F i a x - F i b x)
      (F i a x - F i b x)) (μ.restrict (D i))) ∧
    (∑ i, ∫ x in D i, g.inner x (F i a x - F i b x) (F i a x - F i b x) ∂μ) ≤
      ‖a - b‖ ^ 2 - ‖scalarH1ToL2 g (a - b)‖ ^ 2 := by
  dsimp only
  have h := sum_scalarChartGradientOnDomain_energy_le g α O hO hOc hOs D hD hdisj hDW (a - b)
  have heq i := (local_sub g (α i) (hO i) (hOc i) (hOs i) a b).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono (hDW i) le_rfl))
  have henergy i : (fun x => g.inner x
      (scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i) (a - b) x)
      (scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i) (a - b) x))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict (D i)]
      (fun x => g.inner x
        (scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i) a x -
          scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i) b x)
        (scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i) a x -
          scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i) b x)) := by
    filter_upwards [heq i] with x hx
    rw [hx]
  refine ⟨fun i => (h.1 i).congr (henergy i), ?_⟩
  calc
    _ = ∑ i, ∫ x in D i, g.inner x
        (scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i) (a - b) x)
        (scalarChartGradientOnDomain g (α i) (hO i) (hOc i) (hOs i) (a - b) x)
        ∂riemannianVolumeMeasure I M g :=
      Finset.sum_congr rfl (fun i _ => (integral_congr_ae (henergy i)).symm)
    _ ≤ _ := h.2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
