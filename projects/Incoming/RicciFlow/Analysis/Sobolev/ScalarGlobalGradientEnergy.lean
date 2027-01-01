/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradient
import RicciFlow.Analysis.Sobolev.ScalarChartFiniteEnergy
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Global physical energy of native scalar H¹ gradients

The canonical global field has finite actual metric energy, the sharp native
scalar-plus-gradient identities, and whole-sequence recovery from the compact core.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Riemannian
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
/-- Physical integrals use the native Borel measurable structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel by definition. -/
private local instance : BorelSpace M := ⟨rfl⟩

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

private lemma global_energy_bound (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x)
      (scalarGlobalGradient g a x)) (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
      ∂riemannianVolumeMeasure I M g) ≤ ‖a‖ ^ 2 - ‖scalarH1ToL2 g a‖ ^ 2 := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let q := fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
  have hq : ∀ x, 0 ≤ q x := fun x => metric_inner_self_nonneg g x _
  by_cases hM : Nonempty M
  · obtain ⟨S, hS, hcover, hp⟩ := exists_countable_chartBall_cover (I := I) (M := M)
    let : Countable S := hS.to_subtype
    have hpoint : ∃ p ∈ S, Classical.choice hM ∈ chartBallDomain I p.1 p.2 := by
      have hx : Classical.choice hM ∈ ⋃ p ∈ S, chartBallDomain I p.1 p.2 := by
        rw [hcover]
        trivial
      obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp hx
      exact ⟨p, hp, hx⟩
    let : Nonempty S := ⟨⟨hpoint.choose, hpoint.choose_spec.1⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat S
    let W := fun n => chartBallDomain I (e n).val.1 (e n).val.2
    let D := disjointed W
    have hd (n : ℕ) := hp (e n).val (e n).property
    have hD : ∀ n, MeasurableSet (D n) :=
      MeasurableSet.disjointed (fun n => (hd n).2.2.2.2.1.measurableSet)
    have hDu : (⋃ n, D n) = univ := by
      change (⋃ n, disjointed W n) = univ
      rw [iUnion_disjointed]
      apply eq_univ_of_forall
      intro x
      have hx : x ∈ ⋃ p ∈ S, chartBallDomain I p.1 p.2 := by rw [hcover]; trivial
      obtain ⟨p, hps, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨n, hn⟩ := he ⟨p, hps⟩
      exact mem_iUnion.mpr ⟨n, by simpa only [W, hn] using hx⟩
    let F := fun n => scalarChartGradientOnDomain g (e n).val.1
      (hd n).2.1 (hd n).2.2.1 (hd n).2.2.2.1
    have hlocal n : q =ᵐ[μ.restrict (D n)] (fun x => g.inner x (F n a x) (F n a x)) := by
      have h := (scalarGlobalGradient_local g a (e n).val.1
        (hd n).2.1 (hd n).2.2.1 (hd n).2.2.2.1).filter_mono
        (MeasureTheory.ae_mono (Measure.restrict_mono (disjointed_subset W n) le_rfl))
      filter_upwards [h] with x hx
      change g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) = _
      rw [hx]
    have hfinite (s : Finset ℕ) :
        (∀ i ∈ s, Integrable q (μ.restrict (D i))) ∧
        (∑ i ∈ s, ∫ x in D i, q x ∂μ) ≤ ‖a‖ ^ 2 - ‖scalarH1ToL2 g a‖ ^ 2 := by
      have h := sum_scalarChartGradientOnDomain_energy_le g
        (fun i : s => (e i.val).val.1)
        (fun i : s => chartBall I (e i.val).val.1 (e i.val).val.2)
        (fun i => (hd i.val).2.1) (fun i => (hd i.val).2.2.1)
        (fun i => (hd i.val).2.2.2.1) (fun i => D i.val) (fun i => hD i.val)
        (fun i j hij => disjoint_disjointed W (Subtype.coe_injective.ne hij))
        (fun i => disjointed_subset W i.val) a
      refine ⟨fun i hi => (h.1 ⟨i, hi⟩).congr (hlocal i).symm, ?_⟩
      have hh := h.2
      have heq i : (∫ x in D i, g.inner x (F i a x) (F i a x) ∂μ) =
          ∫ x in D i, q x ∂μ := (integral_congr_ae (hlocal i)).symm
      change (∑ i : s, ∫ x in D i.val, g.inner x (F i.val a x) (F i.val a x) ∂μ) ≤ _ at hh
      simp_rw [heq] at hh
      simpa only [← Finset.sum_attach s (fun i => ∫ x in D i, q x ∂μ),
        Finset.attach_eq_univ] using hh
    have hi n : Integrable q (μ.restrict (D n)) :=
      (hfinite {n}).1 n (Finset.mem_singleton_self n)
    have hn : ∀ n, 0 ≤ ∫ x in D n, q x ∂μ := fun _ => integral_nonneg hq
    have hsum : Summable (fun n => ∫ x in D n, q x ∂μ) :=
      summable_of_sum_le hn (fun s => (hfinite s).2)
    have hint : Integrable q μ := by
      have hnq : (fun x => ‖q x‖) = q := funext fun x => Real.norm_of_nonneg (hq x)
      have hu := integrableOn_iUnion_of_summable_integral_norm hi
        (by simpa only [hnq] using hsum)
      simpa only [hDu, integrableOn_univ] using hu
    refine ⟨hint, ?_⟩
    have he := integral_iUnion hD (disjoint_disjointed W)
      (show IntegrableOn q (⋃ n, D n) μ by simpa only [hDu, integrableOn_univ] using hint)
    have hb := Real.tsum_le_of_sum_le hn (fun s => (hfinite s).2)
    simpa only [← he, hDu, Measure.restrict_univ] using hb
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have hz : q = 0 := funext fun x => isEmptyElim x
    change Integrable q μ ∧ (∫ x, q x ∂μ) ≤ _
    rw [hz]
    refine ⟨integrable_zero _ _ _, ?_⟩
    change (∫ x : M, (0 : ℝ) ∂μ) ≤ _
    rw [integral_zero]
    have hj := norm_scalarH1ToL2_apply_le g a
    nlinarith [norm_nonneg (scalarH1ToL2 g a), norm_nonneg a]

private lemma global_sub (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (a - b) x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarGlobalGradient g a x - scalarGlobalGradient g b x : E)) := by
  have ha := scalarGlobalGradient_add g a (-b)
  have hn := scalarGlobalGradient_smul g (-1) b
  simp only [neg_one_smul] at hn
  filter_upwards [ha, hn] with x hx hy
  simpa only [sub_eq_add_neg, hy] using hx

private lemma core_error_bound (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) (a : TensorH1Compl g 0 0) :
    let V := gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection)
    let q := fun x => g.inner x (V x -
        scalarGlobalGradient g a x)
      (V x -
        scalarGlobalGradient g a x)
    Integrable q (riemannianVolumeMeasure I M g) ∧
    (∫ x, q x ∂riemannianVolumeMeasure I M g) ≤
      ‖smoothToTensorH1Compl g 0 0 S - a‖ ^ 2 := by
  dsimp only
  have h := global_energy_bound g (smoothToTensorH1Compl g 0 0 S - a)
  have heq : (fun x => g.inner x (scalarGlobalGradient g
      (smoothToTensorH1Compl g 0 0 S - a) x) (scalarGlobalGradient g
      (smoothToTensorH1Compl g 0 0 S - a) x)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => g.inner x (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x -
        scalarGlobalGradient g a x) (gradFun g
        (TensorRSField.scalar0 S.toCcTensor.toSection) x -
        scalarGlobalGradient g a x)) := by
    filter_upwards [global_sub g (smoothToTensorH1Compl g 0 0 S) a,
      scalarGlobalGradient_apply_core g S] with x hx hy
    rw [hx, hy]
  refine ⟨h.1.congr heq, ?_⟩
  rw [← integral_congr_ae heq]
  exact h.2.trans (sub_le_self _ (sq_nonneg _))

/-- Every native H¹-convergent compact core sequence recovers the actual global
field in metric L², and the original scalar class in scalar L². -/
theorem scalarGlobalGradient_core_tendsto (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (S : ℕ → SmoothCcTensorH1 g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a)) :
    let μ := riemannianVolumeMeasure I M g
    let err := fun n x => g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x)
    (∀ n, Integrable (err n) μ ∧ MemLp (fun x => Real.sqrt (err n x)) 2 μ) ∧
    Tendsto (fun n => ∫ x, err n x ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (err n x)) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x =>
      TensorRSField.scalar0 (S n).toCcTensor.toSection x - scalarH1ToL2 g a x) 2 μ)
      atTop (𝓝 0) := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let err := fun n x => g.inner x
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x)
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x)
  have hi n : Integrable (err n) μ := (core_error_bound g (S n) a).1
  have hn n x : 0 ≤ err n x := metric_inner_self_nonneg g x _
  have hm n : MemLp (fun x => Real.sqrt (err n x)) 2 μ := sqrt_memLp (hi n) (hn n)
  have hb := ((hS.sub (tendsto_const_nhds (x := a))).norm.pow 2)
  have hz : Tendsto (fun n => ∫ x, err n x ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg (hn n))
      (fun n => (core_error_bound g (S n) a).2) (by
        simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hb)
  have hnorm : Tendsto (fun n => ‖(hm n).toLp (fun x => Real.sqrt (err n x))‖)
      atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hz
    simpa only [Function.comp_def, ← sqrt_norm_sq (hi _) (hn _),
      Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h
  have he : Tendsto (fun n => eLpNorm (fun x => Real.sqrt (err n x)) 2 μ)
      atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
    simpa only [Function.comp_def, Lp.norm_toLp,
      ENNReal.ofReal_toReal (hm _).eLpNorm_ne_top, ENNReal.ofReal_zero] using h
  refine ⟨fun n => ⟨hi n, hm n⟩, hz, he, ?_⟩
  have hj := (scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hS
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hj
  apply h.congr'
  apply Eventually.of_forall
  intro n
  apply eLpNorm_congr_ae
  have hc : (scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (S n)) : M → ℝ) =ᵐ[μ]
      TensorRSField.scalar0 (S n).toCcTensor.toSection := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    exact MemLp.coeFn_toLp _
  exact hc.sub EventuallyEq.rfl

/-- The actual global gradient has finite metric L² length and gives the exact
coefficient-one scalar-plus-gradient native H¹ norm identity. -/
theorem scalarGlobalGradient_energy (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x)
      (scalarGlobalGradient g a x)) (riemannianVolumeMeasure I M g) ∧
    MemLp (fun x => Real.sqrt (g.inner x (scalarGlobalGradient g a x)
      (scalarGlobalGradient g a x))) 2 (riemannianVolumeMeasure I M g) ∧
    ‖a‖ ^ 2 = ‖scalarH1ToL2 g a‖ ^ 2 + ∫ x,
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
      ∂riemannianVolumeMeasure I M g := by
  have hi := (global_energy_bound g a).1
  refine ⟨hi, sqrt_memLp hi (fun x => metric_inner_self_nonneg g x _), ?_⟩
  obtain ⟨S, hS⟩ := exists_core_sequence g a
  have hseq := scalarGlobalGradient_core_tendsto g a S hS
  have hE := metric_energy_tendsto g (riemannianVolumeMeasure I M g)
    (fun n => gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection))
    (scalarGlobalGradient g a) (fun n => core_gradient_integrable g (S n)) hi
    (fun n => (hseq.1 n).1) hseq.2.1
  have hN := (hS.norm.pow 2).sub
    (((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hS).norm.pow 2)
  have hcore := hN.congr' (Eventually.of_forall (fun n => (core_energy_eq g (S n)).symm))
  have heq := tendsto_nhds_unique hE hcore
  linarith

/-- Actual differences of the canonical global fields satisfy the same exact
metric-energy identity, with finite energy at every pair of H¹ elements. -/
theorem scalarGlobalGradient_sub_energy (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x - scalarGlobalGradient g b x)
      (scalarGlobalGradient g a x - scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) ∧
    MemLp (fun x => Real.sqrt (g.inner x (scalarGlobalGradient g a x - scalarGlobalGradient g b x)
      (scalarGlobalGradient g a x - scalarGlobalGradient g b x))) 2
      (riemannianVolumeMeasure I M g) ∧
    ‖a - b‖ ^ 2 = ‖scalarH1ToL2 g (a - b)‖ ^ 2 + ∫ x,
      g.inner x (scalarGlobalGradient g a x - scalarGlobalGradient g b x)
        (scalarGlobalGradient g a x - scalarGlobalGradient g b x)
      ∂riemannianVolumeMeasure I M g := by
  have h := scalarGlobalGradient_energy g (a - b)
  have heq : (fun x => g.inner x (scalarGlobalGradient g (a - b) x)
      (scalarGlobalGradient g (a - b) x)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => g.inner x (scalarGlobalGradient g a x - scalarGlobalGradient g b x)
        (scalarGlobalGradient g a x - scalarGlobalGradient g b x)) := by
    filter_upwards [global_sub g a b] with x hx
    rw [hx]
  refine ⟨h.1.congr heq, h.2.1.ae_eq (heq.fun_comp Real.sqrt), ?_⟩
  rw [← integral_congr_ae heq]
  exact h.2.2

/-- The native H¹ inner product is exactly scalar L² pairing plus the integrable
actual metric pairing of the canonical global gradients. -/
theorem scalarGlobalGradient_pairing (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) ∧
    ⟪a, b⟫_ℝ = ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ + ∫ x,
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
      ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun (c : TensorH1Compl g 0 0) x =>
    g.inner x (scalarGlobalGradient g c x) (scalarGlobalGradient g c x)
  have ha := scalarGlobalGradient_energy g a
  have hb := scalarGlobalGradient_energy g b
  have hab := scalarGlobalGradient_energy g (a + b)
  have heq : (fun x => (q (a + b) x - q a x - q b x) / 2) =ᵐ[μ]
      (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)) := by
    filter_upwards [scalarGlobalGradient_add g a b] with x hx
    dsimp only [q]
    rw [hx]
    simp only [map_add, add_apply]
    rw [g.symm x (scalarGlobalGradient g b x) (scalarGlobalGradient g a x)]
    ring
  have hi : Integrable (fun x => (q (a + b) x - q a x - q b x) / 2) μ :=
    ((hab.1.sub ha.1).sub hb.1).div_const 2
  refine ⟨hi.congr heq, ?_⟩
  have hcross : (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x) ∂μ) =
      ((∫ x, q (a + b) x ∂μ) - (∫ x, q a x ∂μ) - (∫ x, q b x ∂μ)) / 2 := by
    have hqa : Integrable (q a) μ := ha.1
    have hqb : Integrable (q b) μ := hb.1
    have hqab : Integrable (q (a + b)) μ := hab.1
    rw [← integral_congr_ae heq, integral_div]
    congr 1
    exact (integral_sub (hqab.sub hqa) hqb).trans
      (congrArg (fun t => t - ∫ x, q b x ∂μ) (integral_sub hqab hqa))
  have hna := ha.2.2
  have hnb := hb.2.2
  have hnab := hab.2.2
  rw [map_add, norm_add_sq_real, norm_add_sq_real] at hnab
  change ⟪a, b⟫_ℝ = ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ + _
  dsimp only [q, μ] at hcross
  linarith

/-- Every native scalar H¹ element admits a genuine compact smooth core sequence
with full-sequence scalar and actual metric-gradient L² recovery. -/
theorem exists_core_sequence_scalarGlobalGradient_tendsto (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    let μ := riemannianVolumeMeasure I M g
    ∃ S : ℕ → SmoothCcTensorH1 g 0 0,
    Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) ∧
    (∀ n, Integrable (fun x => g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x)) μ ∧
      MemLp (fun x => Real.sqrt (g.inner x
        (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x)
        (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x))) 2 μ) ∧
    Tendsto (fun n => ∫ x, g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x) ∂μ)
      atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        scalarGlobalGradient g a x))) 2 μ)
      atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => TensorRSField.scalar0 (S n).toCcTensor.toSection x -
      scalarH1ToL2 g a x) 2 μ) atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := exists_core_sequence g a
  exact ⟨S, hS, scalarGlobalGradient_core_tendsto g a S hS⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
