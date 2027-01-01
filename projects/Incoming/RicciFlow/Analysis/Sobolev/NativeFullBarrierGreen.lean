/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.PositiveBarrierTimeTests
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype

/-! # Native Green and excess energy for a full smooth barrier -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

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

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma compact_value_bound (f : M → ℝ) (hf : Continuous f)
    {K : Set M} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, |f x| ≤ A := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max A 0, le_max_right _ _, fun x hx =>
    (show |f x| ≤ A from by simpa only [Real.norm_eq_abs] using hA x hx).trans
      (le_max_left _ _)⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma restricted_gradient (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : U) :
    gradFun (g.restrictOpen U) (fun y : U => f y) x = gradFun g f (x : M) := by
  have hh := gradFun_restrictOpen g U f x (hf.mdifferentiable (by simp)).mdifferentiableAt
  rw [mfderiv_subtype_val_apply] at hh
  exact hh

omit [SigmaCompactSpace M] in
private lemma precompact_gradient_bound (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : U,
      Real.sqrt ((g.restrictOpen U).inner x
        (gradFun (g.restrictOpen U) (fun y : U => f y) x)
        (gradFun (g.restrictOpen U) (fun y : U => f y) x)) ≤ B := by
  have hg : Continuous (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) :=
    (TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨f, hf⟩)
      (gradG g ⟨f, hf⟩)).sqrt
  obtain ⟨B, hB, hb⟩ := compact_value_bound _ hg hK
  refine ⟨B, hB, fun x => ?_⟩
  change Real.sqrt (g.inner (x : M) _ _) ≤ B
  rw [restricted_gradient g U f hf x]
  exact (le_abs_self _).trans (hb x (hUK x.property))


private lemma finite_open_volume (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) [SigmaCompactSpace U] :
    IsFiniteMeasure (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasure ((riemannianVolumeMeasure I M g).restrict U) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  have hm := map_riemannianVolumeMeasure_restrictOpen g U
  let : IsFiniteMeasure (Measure.map (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))) := hm.symm ▸ inferInstance
  exact Measure.isFiniteMeasure_of_map continuous_subtype_val.measurable.aemeasurable

private lemma smooth_compact_green (g : SmoothRiemannianMetric I M)
    {u φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hc : HasCompactSupport φ)
    (hp : Integrable (fun x => g.inner x (gradFun g u x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g)) :
    (∫ x, g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, ΔG g ⟨u, hu⟩ x * φ x ∂riemannianVolumeMeasure I M g) := by
  let X := gradG g ⟨u, hu⟩
  let Y := smoothSmul (I := I) φ hφ X
  have hy : HasCompactSupport Y := hc.smul_right
  have hzero := integral_divergence_eq_zero_of_hasCompactSupport g Y hy
  have hi : Integrable (fun x => ΔG g ⟨u, hu⟩ x * φ x)
      (riemannianVolumeMeasure I M g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((Δ_g_contMDiff g ⟨u, hu⟩).continuous.mul hφ.continuous) hc.mul_left
  have heq (x : M) : divergenceG g Y x =
      ΔG g ⟨u, hu⟩ x * φ x + g.inner x (gradFun g u x) (gradFun g φ x) := by
    rw [divergence_g_smoothSmul]
    have ha : tangentSectionAction X φ x =
        g.inner x (X x) (gradFun g φ x) :=
      tangentSectionAction_eq_inner_grad_g g ⟨φ, hφ⟩ X x
    rw [ha]
    change φ x * ΔG g ⟨u, hu⟩ x + _ = _
    rw [mul_comm (φ x)]
    rfl
  simp_rw [heq] at hzero
  rw [integral_add hi hp] at hzero
  linarith

private local instance completeModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance manifoldOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

private local instance manifoldTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
private lemma restricted_laplacian (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : C^∞⟮I, M; ℝ⟯) (x : U) :
    ΔG (g.restrictOpen U)
      ⟨fun y : U => f (y : M), f.contMDiff.comp contMDiff_subtype_val⟩ x =
        ΔG g f (x : M) := by
  exact (laplacian_levi_eq (g.restrictOpen U)
    (f.contMDiff.comp contMDiff_subtype_val) x).symm.trans
    ((laplacian_restrictOpen g U f f.contMDiff x).trans
      (laplacian_levi_eq g f.contMDiff (x : M)))


private lemma full_pair_integrable (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)] (φ : C^∞⟮I, M; ℝ⟯)
    (B : ℝ) (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) := by
  have hn := (scalarGlobalGradient_energy g a).2.1.integrable (by norm_num)
  apply (hn.mul_const B).mono' (scalarGlobalGradient_pairing_aestronglyMeasurable g a (gradG g φ))
  filter_upwards with x
  exact (g.abs_metric_inner_le_sqrt_metric_quadratic x _ _).trans
    (mul_le_mul_of_nonneg_left (hb x) (Real.sqrt_nonneg _))

private lemma full_pairing_limit (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)] (φ : C^∞⟮I, M; ℝ⟯)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) (S : ℕ → SmoothCcTensorH1 g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a)) :
    Tendsto (fun n => ∫ x, g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x, g.inner x (scalarGlobalGradient g a x) (gradFun g φ x)
        ∂riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let f := fun n => TensorRSField.scalar0 (S n).toCcTensor.toSection
  let G := scalarGlobalGradient g a
  let X := gradFun g φ
  let pn := fun n x => g.inner x (gradFun g (f n) x) (X x)
  let p := fun x => g.inner x (G x) (X x)
  let err := fun n x => g.inner x (gradFun g (f n) x - G x) (gradFun g (f n) x - G x)
  have hi : Integrable p μ := full_pair_integrable g φ B hb a
  have hpn (n : ℕ) : Integrable (pn n) μ := by
    apply (full_pair_integrable g φ B hb (smoothToTensorH1Compl g 0 0 (S n))).congr
    filter_upwards [scalarGlobalGradient_apply_core g (S n)] with x hx
    change g.inner x _ (X x) = g.inner x (gradFun g (f n) x) (X x)
    rw [hx]
  have he n : AEStronglyMeasurable (fun x => pn n x - p x) μ :=
    (hpn n).aestronglyMeasurable.sub hi.aestronglyMeasurable
  have hseq := scalarGlobalGradient_core_tendsto g a S hS
  have hpoint (n : ℕ) : ∀ᵐ x ∂μ, (pn n x - p x) ^ 2 ≤ B ^ 2 * err n x := by
    filter_upwards with x
    have heq : pn n x - p x = g.inner x (gradFun g (f n) x - G x) (X x) := by
      simp only [pn, p, map_sub, sub_apply]
    rw [heq]
    have hsq : g.inner x (X x) (X x) ≤ B ^ 2 := by
      have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) hB).mpr (hb x)
      rwa [Real.sq_sqrt (metric_inner_self_nonneg g x _)] at hh
    exact (g.metric_inner_cauchy_schwarz_sq x _ _).trans
      ((mul_le_mul_of_nonneg_left hsq (metric_inner_self_nonneg g x _)).trans_eq (mul_comm _ _))
  have hsq (n : ℕ) : Integrable (fun x => (pn n x - p x) ^ 2) μ := by
    apply ((hseq.1 n).1.const_mul (B ^ 2)).mono' ((he n).pow 2)
    filter_upwards [hpoint n] with x hx
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (pn n x - p x))] using hx
  have hm n : MemLp (fun x => pn n x - p x) 2 μ :=
    (memLp_two_iff_integrable_sq (he n)).mpr (hsq n)
  have hsqL : Tendsto (fun n => ∫ x, (pn n x - p x) ^ 2 ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun x => sq_nonneg _)) (fun n => ?_)
      (by simpa only [mul_zero] using hseq.2.1.const_mul (B ^ 2))
    exact (integral_mono_ae (hsq n) ((hseq.1 n).1.const_mul (B ^ 2)) (hpoint n)).trans_eq
      (integral_const_mul _ _)
  exact tendsto_integral_of_L1' _ (Eventually.of_forall hpn)
    (Integration.tendsto_eLpNorm_one_of_two he (eLpNorm_two_tendsto_of_integral_sq hm hsqL))

private lemma full_green (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)] (φ : C^∞⟮I, M; ℝ⟯)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hΔ : MemLp (ΔG g φ) 2 (riemannianVolumeMeasure I M g))
    (a : TensorH1Compl g 0 0) :
    (∫ x, g.inner x (scalarGlobalGradient g a x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, scalarH1ToL2 g a x * ΔG g φ x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨S, hS, _, _, _, hs⟩ := exists_core_sequence_scalarGlobalGradient_tendsto g a
  let f := fun n => TensorRSField.scalar0 (S n).toCcTensor.toSection
  have hf n : MemLp (f n) 2 μ := SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2
  have hu : MemLp (scalarH1ToL2 g a) 2 μ := Lp.memLp _
  have hright := (Integration.tendsto_integral_mul_of_eLpNorm_two hf hu hΔ hs).neg
  have hleft := full_pairing_limit g φ B hB hb a S hS
  have heq (n : ℕ) : (∫ x, g.inner x (gradFun g (f n) x) (gradFun g φ x) ∂μ) =
      -(∫ x, f n x * ΔG g φ x ∂μ) := by
    have hi : Integrable (fun x => g.inner x (gradFun g φ x) (gradFun g (f n) x)) μ := by
      apply (full_pair_integrable g φ B hb (smoothToTensorH1Compl g 0 0 (S n))).congr
      filter_upwards [scalarGlobalGradient_apply_core g (S n)] with x hx
      rw [hx]
      exact g.symm x _ _
    have hh := smooth_compact_green g φ.contMDiff (TensorRSField.scalar0_smooth _)
      (SmoothCcTensor.scalar0_hasCompactSupport g (S n).toCcTensor) hi
    calc
      _ = ∫ x, g.inner x (gradFun g φ x) (gradFun g (f n) x) ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun x => g.symm x _ _))
      _ = -(∫ x, ΔG g φ x * f n x ∂μ) := hh
      _ = _ := by
        congr 1
        exact integral_congr_ae (Eventually.of_forall (fun x => mul_comm _ _))
  exact tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun n => (heq n).symm))

theorem exists_precompact_full_barrier_green
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < φ x) {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) (hUK : (U : Set M) ⊆ K) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := g.restrictOpen U
    let ψ : C^∞⟮I, U; ℝ⟯ :=
      ⟨fun x : U => φ (x : M), φ.contMDiff.comp contMDiff_subtype_val⟩
    ∃ L : TensorH1Compl q 0 0 →L[ℝ] ℝ,
      (∀ v : TensorH1Compl q 0 0,
        Integrable (fun x => q.inner x (scalarGlobalGradient q v x) (gradFun q ψ x))
          (riemannianVolumeMeasure I U q) ∧
        Integrable (fun x => scalarH1ToL2 q v x * ΔG q ψ x)
          (riemannianVolumeMeasure I U q) ∧
        L v = (∫ x, q.inner x (scalarGlobalGradient q v x) (gradFun q ψ x)
          ∂riemannianVolumeMeasure I U q) ∧
        L v = -(∫ x, scalarH1ToL2 q v x * ΔG q ψ x
          ∂riemannianVolumeMeasure I U q)) ∧
      ∀ a : TensorH1Compl q 0 0, ∃! b : TensorH1Compl q 0 0,
        (scalarH1ToL2 q b =ᵐ[riemannianVolumeMeasure I U q]
          (fun x => max (scalarH1ToL2 q a x - ψ x) 0)) ∧
        ((fun x => (scalarGlobalGradient q b x : E)) =ᵐ[riemannianVolumeMeasure I U q]
          (fun x => if ψ x < scalarH1ToL2 q a x
            then (scalarGlobalGradient q a x - gradFun q ψ x : E) else 0)) ∧
        scalarMinimalEnergy q a b - L b = scalarMinimalEnergy q b b := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q ψ
  let μ := riemannianVolumeMeasure I U q
  let : IsFiniteMeasure μ := finite_open_volume g hK U hUK
  obtain ⟨A, hA, ha⟩ := compact_value_bound φ φ.contMDiff.continuous hK
  obtain ⟨B, hB, hb⟩ := precompact_gradient_bound g φ φ.contMDiff hK U hUK
  have hi := φ.contMDiff.inv₀ (fun x => (hpos x).ne')
  obtain ⟨Ai, hAi, hai⟩ := compact_value_bound (fun x => (φ x)⁻¹) hi.continuous hK
  obtain ⟨Bi, hBi, hbi⟩ := precompact_gradient_bound g (fun x => (φ x)⁻¹) hi hK U hUK
  obtain ⟨C, _, hc⟩ := compact_value_bound (ΔG g φ) (Δ_g_contMDiff g φ).continuous hK
  have hΔ : MemLp (ΔG q ψ) 2 μ := by
    apply (memLp_const C).mono' (Δ_g_contMDiff q ψ).continuous.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, restricted_laplacian g U φ x]
    exact hc x (hUK x.property)
  let L : TensorH1Compl q 0 0 →L[ℝ] ℝ :=
    -((innerSL ℝ (hΔ.toLp (ΔG q ψ))).comp (scalarH1ToL2 q))
  have hL (v : TensorH1Compl q 0 0) :
      L v = -(∫ x, scalarH1ToL2 q v x * ΔG q ψ x ∂μ) := by
    change -⟪hΔ.toLp (ΔG q ψ), scalarH1ToL2 q v⟫_ℝ = _
    rw [L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hΔ.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, mul_comm]
  have hgreen (v : TensorH1Compl q 0 0) :
      Integrable (fun x => q.inner x (scalarGlobalGradient q v x) (gradFun q ψ x)) μ ∧
      Integrable (fun x => scalarH1ToL2 q v x * ΔG q ψ x) μ ∧
      L v = (∫ x, q.inner x (scalarGlobalGradient q v x) (gradFun q ψ x) ∂μ) ∧
      L v = -(∫ x, scalarH1ToL2 q v x * ΔG q ψ x ∂μ) := by
    refine ⟨full_pair_integrable q ψ B hb v, (Lp.memLp _).integrable_mul hΔ,
      (hL v).trans (full_green q ψ B hB hb hΔ v).symm, hL v⟩
  refine ⟨L, hgreen, ?_⟩
  intro a
  obtain ⟨b, ⟨hbs, hbg⟩, _⟩ := exists_unique_scalarH1_positive_barrier_excess q ψ
    (fun x => hpos x) A B Ai Bi hA hB hAi hBi (fun x => ha x (hUK x.property)) hb
    (fun x => hai x (hUK x.property)) hbi a
  refine ⟨b, ⟨hbs, hbg, ?_⟩, ?_⟩
  · rw [(scalarMinimalEnergy_eq_integral_globalGradient q a b).2,
      (hgreen b).2.2.1, (scalarMinimalEnergy_eq_integral_globalGradient q b b).2,
      ← integral_sub (scalarGlobalGradient_pairing q a b).1 (hgreen b).1]
    apply integral_congr_ae
    filter_upwards [hbg] with x hx
    let ga : TangentSpace I x := scalarGlobalGradient q a x
    let gb : TangentSpace I x := scalarGlobalGradient q b x
    let gp : TangentSpace I x := gradFun q ψ x
    change gb = (if ψ x < scalarH1ToL2 q a x then ga - gp else 0) at hx
    change q.inner x ga gb - q.inner x gb gp = q.inner x gb gb
    by_cases hp : ψ x < scalarH1ToL2 q a x
    · rw [ite_eq_left hp] at hx
      rw [q.symm x ga gb, ← map_sub, ← hx]
    · rw [ite_eq_right hp] at hx
      simp only [hx, map_zero, zero_apply, sub_self]
  · intro w hw
    exact scalarH1ToL2_injective q (Lp.ext (hw.1.trans hbs.symm))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
