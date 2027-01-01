/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradient
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.Basic
import DifferentialGeometry.Analysis.Integration.L2Convergence
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Native weak testing of the global scalar H¹ gradient

Compact localization of physical chart energy convergence passes the native smooth
integration-by-parts formula to the canonical scalar completion representative.
No global gradient energy assumption is used.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal Matrix

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Integral.L2

private lemma finite_union_energy_limit {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (W : ι → Set X) (q : ℕ → X → ℝ)
    (hq : ∀ n x, 0 ≤ q n x) (s : Finset ι)
    (hi : ∀ i ∈ s, ∀ n, IntegrableOn (q n) (W i) μ)
    (hl : ∀ i ∈ s, Tendsto (fun n => ∫ x in W i, q n x ∂μ) atTop (𝓝 0)) :
    (∀ n, IntegrableOn (q n) (⋃ i ∈ s, W i) μ) ∧
    Tendsto (fun n => ∫ x in ⋃ i ∈ s, W i, q n x ∂μ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    obtain ⟨hI, hL⟩ := ih (fun j hj => hi j (Finset.mem_insert_of_mem hj))
      (fun j hj => hl j (Finset.mem_insert_of_mem hj))
    have hIi := hi i (Finset.mem_insert_self i s)
    have hLi := hl i (Finset.mem_insert_self i s)
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    refine ⟨fun n => (hIi n).union (hI n), ?_⟩
    apply squeeze_zero (fun n => integral_nonneg (hq n))
      (fun n => ?_) (by simpa using hLi.add hL)
    calc
      _ ≤ ∫ x, q n x ∂(μ.restrict (W i) + μ.restrict (⋃ j ∈ s, W j)) :=
        integral_mono_measure (Measure.restrict_union_le _ _) (ae_of_all _ (hq n))
          (Integrable.add_measure (hIi n) (hI n))
      _ = _ := integral_add_measure (hIi n) (hI n)

private lemma eLpNorm_two_tendsto_of_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (hl : Tendsto (fun n => ∫ x, (f n x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have heq (n : ℕ) : (eLpNorm (f n) 2 μ).toReal =
      Real.sqrt (∫ x, (f n x) ^ 2 ∂μ) := by
    have hsq : ‖(hf n).toLp (f n)‖ ^ 2 = ∫ x, (f n x) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hf n).coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← Lp.norm_toLp (f n) (hf n), ← hsq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  apply (ENNReal.tendsto_toReal_zero_iff (fun n => (hf n).eLpNorm_lt_top.ne)).mp
  simp_rw [heq]
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Eucl" => EuclideanSpace ℝ Idx

/-- Pairing the global representative with every smooth tangent section is measurable. -/
theorem scalarGlobalGradient_pairing_aestronglyMeasurable (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    AEStronglyMeasurable (fun x => g.inner x (scalarGlobalGradient g a x) (Y x))
      (riemannianVolumeMeasure I M g) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨S, hS, hc, hp⟩ := exists_countable_chartBall_cover (I := I) (M := M)
  let _ := hS.toEncodable
  have hlocal (p : S) : AEStronglyMeasurable
      (fun x => g.inner x (scalarGlobalGradient g a x) (Y x))
      (μ.restrict (chartBallDomain I p.val.1 p.val.2)) := by
    obtain ⟨_, hO, hOc, hOs, hW, _⟩ := hp p.val p.property
    have hm := (scalarGlobalGradient_coefficients g a p.val.1 hO hOc hOs).1
    have hC (i : Idx) : AEStronglyMeasurable (chartCoeff (I := I) p.val.1 Y i)
        (μ.restrict (chartBallDomain I p.val.1 p.val.2)) := by
      apply ((chartCoeff_contMDiffOn p.val.1 Y i).continuousOn.mono ?_).aestronglyMeasurable
        hW.measurableSet
      intro x hx
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
        using hx.1
    have hs := Finset.aestronglyMeasurable_fun_sum Finset.univ
      (fun i _ => (hC i).mul (hm i))
    apply hs.congr
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    have hb : x ∈ (trivializationAt E (TangentSpace I) p.val.1).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
        using hx.1
    rw [chartCoeff_recompose p.val.1 Y hb]
    simp only [map_sum, map_smul, smul_eq_mul, Pi.mul_apply]
  have hm := AEStronglyMeasurable.iUnion hlocal
  have hc' : (⋃ p : S, chartBallDomain I p.val.1 p.val.2) = univ := by
    simpa only [iUnion_subtype] using hc
  simpa only [hc', Measure.restrict_univ] using hm

private lemma compact_energy_error (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (S : ℕ → SmoothCcTensorH1 g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a))
    {K : Set M} (hK : IsCompact K) :
    let q := fun n x => g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - scalarGlobalGradient g a x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - scalarGlobalGradient g a x)
    (∀ n, IntegrableOn (q n) K (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun n => ∫ x in K, q n x ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let q := fun n x => g.inner x
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - scalarGlobalGradient g a x)
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - scalarGlobalGradient g a x)
  obtain ⟨T, _, hc, hp⟩ := exists_countable_chartBall_cover (I := I) (M := M)
  let W := fun p : T => chartBallDomain I p.val.1 p.val.2
  have hcover : K ⊆ ⋃ p : T, W p := by
    simpa only [W, iUnion_subtype, hc] using (subset_univ K)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W (fun p => (hp p.val p.property).2.2.2.2.1) hcover
  have hlocal (p : T) : (∀ n, IntegrableOn (q n) (W p) μ) ∧
      Tendsto (fun n => ∫ x in W p, q n x ∂μ) atTop (𝓝 0) := by
    obtain ⟨_, hO, hOc, hOs, _⟩ := hp p.val p.property
    obtain ⟨_, _, _, _, _, _, _, _, _, hall⟩ :=
      exists_scalarChartGradientOnDomain_energy_bounds g p.val.1 hO hOc hOs
    have heq := scalarGlobalGradient_local g a p.val.1 hO hOc hOs
    have hq (n : ℕ) : (fun x => g.inner x
        (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
          scalarChartGradientOnDomain g p.val.1 hO hOc hOs a x)
        (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
          scalarChartGradientOnDomain g p.val.1 hO hOc hOs a x)) =ᵐ[μ.restrict (W p)] q n := by
      filter_upwards [heq] with x hx
      change _ = g.inner x (_ - (scalarGlobalGradient g a x : E))
        (_ - (scalarGlobalGradient g a x : E))
      rw [hx]
    refine ⟨fun n => (((hall a).1 (S n)).1).congr (hq n), ?_⟩
    exact (((hall a).2.1 S hS).2).congr'
      (Eventually.of_forall fun n => integral_congr_ae (hq n))
  obtain ⟨hi, hl⟩ := finite_union_energy_limit μ W q
    (fun n x => metric_inner_self_nonneg g x _) t (fun p _ => (hlocal p).1)
    (fun p _ => (hlocal p).2)
  refine ⟨fun n => (hi n).mono_set ht, ?_⟩
  exact squeeze_zero (fun n => integral_nonneg (fun x => metric_inner_self_nonneg g x _))
    (fun n => integral_mono_measure (Measure.restrict_mono_set μ ht)
      (ae_of_all _ fun x => metric_inner_self_nonneg g x _) (hi n)) hl

omit [I.Boundaryless] in
private lemma core_pairing_integrable (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x => (X x : E))) :
    Integrable (fun x => g.inner x (gradFun g f x) (X x)) (riemannianVolumeMeasure I M g) := by
  have hi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (tangentSectionAction_contMDiff X hf).continuous
    (hasCompactSupport_tangentSectionAction hX f)
  apply hi.congr
  exact Eventually.of_forall fun x => (inner_gradFun g f x (X x)).symm

private lemma compact_pairing_limit (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (S : ℕ → SmoothCcTensorH1 g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x => (X x : E))) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (X x))
      (riemannianVolumeMeasure I M g) ∧
    Tendsto (fun n => ∫ x, g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x) (X x)
      ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x, g.inner x (scalarGlobalGradient g a x) (X x)
        ∂riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let K := tsupport (fun x => (X x : E))
  let ν := μ.restrict K
  let f := fun n => TensorRSField.scalar0 (S n).toCcTensor.toSection
  let F := fun n x => gradFun g (f n) x
  let G := scalarGlobalGradient g a
  let p := fun x => g.inner x (G x) (X x)
  let pn := fun n x => g.inner x (F n x) (X x)
  let q := fun n x => g.inner x (F n x - G x) (F n x - G x)
  have hK : IsCompact K := hX
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasure ν := ⟨by
    simpa only [ν, Measure.restrict_apply_univ] using hK.measure_lt_top (μ := μ)⟩
  have hp : AEStronglyMeasurable p μ := scalarGlobalGradient_pairing_aestronglyMeasurable g a X
  have hpn (n : ℕ) : Integrable (pn n) μ :=
    core_pairing_integrable g (f n) (TensorRSField.scalar0_smooth _) X hX
  have he (n : ℕ) : AEStronglyMeasurable (fun x => pn n x - p x) ν :=
    ((hpn n).aestronglyMeasurable.sub hp).restrict
  obtain ⟨hi, hl⟩ := compact_energy_error g a S hS hK
  change (∀ n, Integrable (q n) ν) at hi
  change Tendsto (fun n => ∫ x, q n x ∂ν) atTop (𝓝 0) at hl
  have hXX : Continuous (fun x => g.inner x (X x) (X x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g X X
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hXX.continuousOn
  have hb (n : ℕ) : ∀ᵐ x ∂ν, (pn n x - p x) ^ 2 ≤ C * q n x := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have heq : pn n x - p x = g.inner x (F n x - G x) (X x) := by
      simp only [pn, p, map_sub, sub_apply]
    rw [heq]
    calc
      _ ≤ q n x * g.inner x (X x) (X x) :=
        SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x _ _
      _ ≤ q n x * C := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hC x hx)) (metric_inner_self_nonneg g x _)
      _ = _ := mul_comm _ _
  have hsq (n : ℕ) : Integrable (fun x => (pn n x - p x) ^ 2) ν := by
    apply ((hi n).const_mul C).mono' ((he n).pow 2)
    filter_upwards [hb n] with x hx
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (pn n x - p x))]
      using hx
  have hm (n : ℕ) : MemLp (fun x => pn n x - p x) 2 ν :=
    (memLp_two_iff_integrable_sq (he n)).mpr (hsq n)
  have hsqL : Tendsto (fun n => ∫ x, (pn n x - p x) ^ 2 ∂ν) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun x => sq_nonneg _))
      (fun n => ?_) (by simpa only [mul_zero] using hl.const_mul C)
    calc
      _ ≤ ∫ x, C * q n x ∂ν := integral_mono_ae (hsq n) ((hi n).const_mul C) (hb n)
      _ = _ := integral_const_mul C _
  have hn2 := eLpNorm_two_tendsto_of_integral_sq hm hsqL
  have hn1 := Integration.tendsto_eLpNorm_one_of_two he hn2
  have hpI : Integrable p ν := by
    have hi0 : Integrable (fun x => pn 0 x - p x) ν := (hm 0).integrable (by norm_num)
    have h := (hpn 0).integrableOn.sub hi0
    exact Integrable.congr h (Eventually.of_forall fun x => sub_sub_cancel (pn 0 x) (p x))
  have hz (x : M) (hx : x ∉ K) : X x = 0 := by
    have hzero : (X x : E) = 0 := image_eq_zero_of_notMem_tsupport hx
    exact hzero
  have hpz (x : M) (hx : x ∉ K) : p x = 0 := by
    change g.inner x (G x) (X x) = 0
    rw [hz x hx, map_zero]
  have hpnz (n : ℕ) (x : M) (hx : x ∉ K) : pn n x = 0 := by
    change g.inner x (F n x) (X x) = 0
    rw [hz x hx, map_zero]
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero hpI hpz, ?_⟩
  have ht := tendsto_integral_of_L1' _
    (Eventually.of_forall fun n => (hpn n).integrableOn) hn1
  change Tendsto (fun n => ∫ x, pn n x ∂ν) atTop (𝓝 (∫ x, p x ∂ν)) at ht
  have hpeq : (∫ x, p x ∂ν) = ∫ x, p x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hpz
  have hpneq (n : ℕ) : (∫ x, pn n x ∂ν) = ∫ x, pn n x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hpnz n)
  simpa only [hpeq, hpneq] using ht

private lemma exists_core_sequence (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ∃ S : ℕ → SmoothCcTensorH1 g 0 0,
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) := by
  have hd := UniformSpace.Completion.denseRange_coe (α := SmoothCcTensorH1 g 0 0) a
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hd
  choose S hS using hu
  exact ⟨S, hlim.congr' (Eventually.of_forall (fun n => (hS n).symm))⟩

/-- Both native compact-test integrands are integrable, and satisfy integration by parts. -/
theorem scalarGlobalGradient_compact_test (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x => (X x : E))) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (X x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => scalarH1ToL2 g a x * divergenceG g X x)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (scalarGlobalGradient g a x) (X x) ∂riemannianVolumeMeasure I M g) =
      -(∫ x, scalarH1ToL2 g a x * divergenceG g X x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨S, hS⟩ := exists_core_sequence g a
  let f := fun n => TensorRSField.scalar0 (S n).toCcTensor.toSection
  have hf (n : ℕ) : MemLp (f n) 2 μ := SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2
  have hu : MemLp (fun x => scalarH1ToL2 g a x) 2 μ := Lp.memLp _
  have hd : MemLp (divergenceG g X) 2 μ :=
    (divergence_g_contMDiff g X).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_divergence_g g hX)
  obtain ⟨hp, hleft⟩ := compact_pairing_limit g a S hS X hX
  have hclass : Tendsto (fun n => (hf n).toLp (f n)) atTop
      (𝓝 (hu.toLp (fun x => scalarH1ToL2 g a x))) := by
    have ht := ((scalarH1ToL2 g).continuous.tendsto a).comp hS
    simpa only [Function.comp_def, scalarH1ToL2_smoothToTensorH1Compl, Lp.toLp_coeFn] using ht
  have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf _ hu).mp hclass
  have hright := (Integration.tendsto_integral_mul_of_eLpNorm_two hf hu hd hnorm).neg
  have heq (n : ℕ) : (∫ x, g.inner x (gradFun g (f n) x) (X x) ∂μ) =
      -(∫ x, f n x * divergenceG g X x ∂μ) := by
    simpa only [tangentSectionAction, inner_gradFun] using
      integral_tangentSectionAction_eq_neg_integral_smul_divergence g
        (TensorRSField.scalar0_smooth (S n).toCcTensor.toSection) X hX
  refine ⟨hp, hu.integrable_mul hd, ?_⟩
  exact tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun n => (heq n).symm))

/-- The actual global field is a native weak Riemannian gradient of the canonical
scalar representative. -/
theorem scalarGlobalGradient_hasWeakRiemannianGradLp (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    IntrinsicLp.HasWeakRiemannianGradLp g (fun x => scalarH1ToL2 g a x)
      (fun x => (scalarGlobalGradient g a x : E)) :=
  ⟨scalarGlobalGradient_pairing_aestronglyMeasurable g a,
    fun X hX => (scalarGlobalGradient_compact_test g a X hX).2.2⟩

/-- Replacing the raw scalar by any physically a.e. equal representative preserves
native weak testing. -/
theorem scalarGlobalGradient_hasWeakRiemannianGradLp_ae (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) {v : M → ℝ}
    (hv : v =ᵐ[riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g a x)) :
    IntrinsicLp.HasWeakRiemannianGradLp g v (fun x => (scalarGlobalGradient g a x : E)) ∧
    (∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      HasCompactSupport (fun x => (X x : E)) →
      Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (X x))
        (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => v x * divergenceG g X x) (riemannianVolumeMeasure I M g)) := by
  have hprod (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun x => v x * divergenceG g X x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => scalarH1ToL2 g a x * divergenceG g X x) :=
    hv.mul (EventuallyEq.refl _ _)
  refine ⟨⟨scalarGlobalGradient_pairing_aestronglyMeasurable g a, ?_⟩, ?_⟩
  · intro X hX
    rw [integral_congr_ae (hprod X)]
    exact (scalarGlobalGradient_compact_test g a X hX).2.2
  · intro X hX
    have h := scalarGlobalGradient_compact_test g a X hX
    exact ⟨h.1, h.2.1.congr (hprod X).symm⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
