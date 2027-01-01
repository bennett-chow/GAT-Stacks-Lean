/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactSupportDensity
import RicciFlow.Analysis.Sobolev.ScalarH1Approximation
import RicciFlow.Analysis.Sobolev.ScalarGlobalWeakGradient
import RicciFlow.Analysis.Sobolev.ScalarH1SmoothComposition

/-!
# Smooth composition of original finite-energy weak scalar pairs

The chain rule uses the actual metric and physical volume. Only compactly localized
inputs are realized in the native completion; global native membership is not assumed.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
private lemma derivative_lipschitz (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) : LipschitzWith K F := by
  apply lipschitzWith_of_nnnorm_deriv_le (hF.differentiable (by simp))
  intro t
  change ‖deriv F t‖ ≤ (K : ℝ)
  simpa only [Real.norm_eq_abs] using hK t

private lemma raw_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) (K : ℝ≥0)
    (hb : ∀ x, ‖f x‖ ≤ (K : ℝ) * ‖h x‖) :
    ‖hf.toLp f‖ ≤ (K : ℝ) * ‖hh.toLp h‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x hx hy
  rw [hx, hy]
  exact hb x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma weak_congr {g : SmoothRiemannianMetric I M} {u v : M → ℝ}
    {G Z : ∀ x : M, TangentSpace I x} (hG : HasWeakRiemannianGradLp g u G)
    (hu : v =ᵐ[riemannianVolumeMeasure I M g] u)
    (hz : (fun x => (Z x : E)) =ᵐ[riemannianVolumeMeasure I M g] (fun x => (G x : E))) :
    HasWeakRiemannianGradLp g v Z := by
  have hp (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun x => g.inner x (Z x) (X x)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => g.inner x (G x) (X x)) := by
    filter_upwards [hz] with x hx
    rw [hx]
  refine ⟨fun X => (hG.1 X).congr (hp X).symm, ?_⟩
  intro X hX
  have hr : (fun x => v x * divergenceG g X x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => u x * divergenceG g X x) := by
    filter_upwards [hu] with x hx
    rw [hx]
  rw [integral_congr_ae (hp X), integral_congr_ae hr]
  exact hG.2 X hX

private lemma compact_pair_realization {g : SmoothRiemannianMetric I M}
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) (hc : HasCompactSupport u) :
    ∃ a : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g a x) =ᵐ[riemannianVolumeMeasure I M g] u ∧
      (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (G x : E)) := by
  have hv (n : ℕ) := hG.exists_smooth_compactSupport_metricL2_approx hu hGn hc univ isOpen_univ
    (subset_univ _) (1 / ((n : ℝ) + 1)) (by positivity)
  choose v hs hvc _ hscalar hmetric using hv
  have hε : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsl := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
    (fun _ => zero_le) hscalar
  have hml := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
    (fun _ => zero_le) hmetric
  obtain ⟨a, _, ha, _, _⟩ := hG.exists_tendsto_tensorH1Compl_of_metricL2_approx
    hu hGn v (fun n => ⟨hs n, hvc n⟩) hsl hml
  have hraw : (fun x => scalarH1ToL2 g a x) =ᵐ[riemannianVolumeMeasure I M g] u := by
    change scalarH1ToL2 g a = hu.toLp u at ha
    rw [ha]
    exact hu.coeFn_toLp
  refine ⟨a, hraw, ?_⟩
  have he := (scalarGlobalGradient_hasWeakRiemannianGradLp g a).ae_eq_on_open hG
    (Lp.memLp _) hu (scalarGlobalGradient_energy g a).2.1 hGn isOpen_univ
    (by simpa only [Measure.restrict_univ] using hraw)
  simpa only [Measure.restrict_univ] using he

private lemma compact_cutoff_near {K : Set M} (hK : IsCompact K) :
    ∃ (χ : M → ℝ) (V : Set M), ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  classical
  obtain ⟨N, _, _, θ, V, hV, hKV, _, hd, hsum⟩ :=
    exists_smooth_compact_chart_partition (I := I) hK isOpen_univ (subset_univ _)
  refine ⟨fun x => ∑ j, θ j x, V,
    contMDiff_finsetSum (fun j _ => (hd j).2.2.2.2.1), ?_, hV, hKV, hsum⟩
  convert HasCompactSupport.finset_sum (s := Finset.univ)
    (fun j _ => (hd j).2.2.2.2.2.1) using 1
  ext x
  simp

private lemma compact_composed_test (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E))) :
    Integrable (fun x => g.inner x (deriv F (u x) • G x) (X x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => F (u x) * divergenceG g X x) (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (deriv F (u x) • G x) (X x) ∂riemannianVolumeMeasure I M g) =
      -∫ x, F (u x) * divergenceG g X x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨χ, V, hχ, hχc, hV, hXV, hχone⟩ := compact_cutoff_near (I := I) hX
  let v := fun x => χ x * u x
  let Z := fun x => χ x • G x + u x • gradFun g χ x
  have hp := hG.smooth_mul_witness_of_hasCompactSupport (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hu hGn hχ hχc
  obtain ⟨a, ha, hGa⟩ := compact_pair_realization hp.2.1 hp.1 hp.2.2.1 hp.2.2.2.2
  obtain ⟨hFu, b, hb, _, hGb, _⟩ := exists_scalarH1_smooth_comp g F hF hF0 K hK a
  have hraw : (fun x => scalarH1ToL2 g b x) =ᵐ[μ] (fun x => F (v x)) := by
    rw [hb]
    exact hFu.coeFn_toLp.trans (ha.mono (fun x hx => congrArg F hx))
  have hfield : (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[μ]
      (fun x => (deriv F (v x) • Z x : E)) := by
    filter_upwards [hGb, ha, hGa] with x hbx hax hGax
    rw [hbx, hax, hGax]
  have hz (x : M) (hx : x ∈ V) : gradFun g χ x = 0 := by
    apply gradFun_eq_zero_of_mfderiv_eq_zero
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact hχone y hy
    rw [he.mfderiv_eq, mfderiv_const]
    rfl
  have hleft : (fun x => g.inner x (scalarGlobalGradient g b x) (X x)) =ᵐ[μ]
      (fun x => g.inner x (deriv F (u x) • G x) (X x)) := by
    filter_upwards [hfield] with x hx
    rw [hx]
    by_cases hxK : x ∈ tsupport (fun x : M => (X x : E))
    · simp only [v, Z, hχone x (hXV hxK), hz x (hXV hxK), one_mul, one_smul,
        smul_zero, add_zero]
    · have hx0 : X x = 0 := image_eq_zero_of_notMem_tsupport hxK
      rw [hx0]
      simp only [map_zero]
  have hright : (fun x => scalarH1ToL2 g b x * divergenceG g X x) =ᵐ[μ]
      (fun x => F (u x) * divergenceG g X x) := by
    filter_upwards [hraw] with x hx
    rw [hx]
    by_cases hxK : x ∈ tsupport (fun x : M => (X x : E))
    · simp only [v, hχone x (hXV hxK), one_mul]
    · have hx0 : divergenceG g X x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hxK (tsupport_divergence_g_subset g X h))
      rw [hx0]
      simp only [mul_zero]
  have htest := scalarGlobalGradient_compact_test g b X hX
  exact ⟨htest.1.congr hleft, htest.2.1.congr hright,
    (integral_congr_ae hleft).symm.trans (htest.2.2.trans
      (congrArg Neg.neg (integral_congr_ae hright)))⟩

/-- Smooth bounded-derivative composition of an original finite-energy weak pair. -/
theorem HasWeakRiemannianGradLp.smooth_comp {g : SmoothRiemannianMetric I M}
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) :
    HasWeakRiemannianGradLp g (fun x => F (u x)) (fun x => deriv F (u x) • G x) := by
  refine ⟨?_, fun X hX => (compact_composed_test g hG hu hGn F hF hF0 K hK X hX).2.2⟩
  intro Y
  have hm := (hF.continuous_deriv (by simp)).comp_aestronglyMeasurable hu.aestronglyMeasurable
  apply (hm.mul (hG.1 Y)).congr
  filter_upwards with x
  simp only [Pi.mul_apply, map_smul, smul_apply, smul_eq_mul]

/-- Both compact-test integrands are integrable for the literal chain-rule field. -/
theorem HasWeakRiemannianGradLp.smooth_comp_test {g : SmoothRiemannianMetric I M}
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E))) :
    Integrable (fun x => g.inner x (deriv F (u x) • G x) (X x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => F (u x) * divergenceG g X x) (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (deriv F (u x) • G x) (X x) ∂riemannianVolumeMeasure I M g) =
      -∫ x, F (u x) * divergenceG g X x ∂riemannianVolumeMeasure I M g :=
  compact_composed_test g hG hu hGn F hF hF0 K hK X hX

omit [I.Boundaryless] in
/-- Scalar and actual metric-gradient L² estimates, with the physical energy identity. -/
theorem smooth_comp_metricL2 (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) :
    let μ := riemannianVolumeMeasure I M g
    let Fu := fun x => F (u x)
    let W := fun x => deriv F (u x) • G x
    let N := fun x => Real.sqrt (g.inner x (G x) (G x))
    let NW := fun x => Real.sqrt (g.inner x (W x) (W x))
    ∃ (hFu : MemLp Fu 2 μ) (hW : MemLp NW 2 μ),
      ‖hFu.toLp Fu‖ ≤ (K : ℝ) * ‖hu.toLp u‖ ∧
      ‖hW.toLp NW‖ ≤ (K : ℝ) * ‖hGn.toLp N‖ ∧
      Integrable (fun x => (u x) ^ 2) μ ∧
      Integrable (fun x => g.inner x (G x) (G x)) μ ∧
      Integrable (fun x => (Fu x) ^ 2) μ ∧
      Integrable (fun x => g.inner x (W x) (W x)) μ ∧
      (∫ x, (Fu x) ^ 2 ∂μ) ≤ (K : ℝ) ^ 2 * ∫ x, (u x) ^ 2 ∂μ ∧
      (∫ x, g.inner x (W x) (W x) ∂μ) =
        ∫ x, (deriv F (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
      (∫ x, g.inner x (W x) (W x) ∂μ) ≤
        (K : ℝ) ^ 2 * ∫ x, g.inner x (G x) (G x) ∂μ := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let Fu := fun x => F (u x)
  let W := fun x => deriv F (u x) • G x
  let N := fun x => Real.sqrt (g.inner x (G x) (G x))
  let NW := fun x => Real.sqrt (g.inner x (W x) (W x))
  have hb (x : M) : ‖Fu x‖ ≤ (K : ℝ) * ‖u x‖ := by
    have hh := (derivative_lipschitz F hF K hK).dist_le_mul (u x) 0
    simpa only [Fu, Real.dist_eq, hF0, sub_zero, Real.norm_eq_abs] using hh
  have hFu : MemLp Fu 2 μ := (hu.norm.const_mul (K : ℝ)).mono'
    (hF.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable) (ae_of_all _ hb)
  have hNW (x : M) : NW x = |deriv F (u x)| * N x :=
    Geometry.Riemannian.sqrt_inner_smul g x _ _
  have hNb (x : M) : ‖NW x‖ ≤ (K : ℝ) * ‖N x‖ := by
    rw [hNW, Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)
  have hNm : AEStronglyMeasurable NW μ := by
    have hh := ((hF.continuous_deriv (by simp)).comp_aestronglyMeasurable
      hu.aestronglyMeasurable).norm.mul hGn.aestronglyMeasurable
    apply hh.congr
    filter_upwards with x
    exact (hNW x).symm
  have hW : MemLp NW 2 μ := (hGn.norm.const_mul (K : ℝ)).mono' hNm (ae_of_all _ hNb)
  have hGi : Integrable (fun x => g.inner x (G x) (G x)) μ := by
    simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hGn.integrable_sq
  have hWi : Integrable (fun x => g.inner x (W x) (W x)) μ := by
    simpa only [NW, Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hW.integrable_sq
  have hsq (x : M) : Fu x ^ 2 ≤ (K : ℝ) ^ 2 * u x ^ 2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr (hb x)
    simpa only [mul_pow, Real.norm_eq_abs, sq_abs] using hh
  have hinner (x : M) : g.inner x (W x) (W x) =
      deriv F (u x) ^ 2 * g.inner x (G x) (G x) := by
    simp only [W, map_smul, smul_apply, smul_eq_mul]
    ring
  have hgrad (x : M) : g.inner x (W x) (W x) ≤
      (K : ℝ) ^ 2 * g.inner x (G x) (G x) := by
    rw [hinner]
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x _)
    nlinarith [sq_nonneg (deriv F (u x)), abs_nonneg (deriv F (u x)),
      sq_abs (deriv F (u x)), hK (u x), K.coe_nonneg]
  refine ⟨hFu, hW, raw_norm_le hFu hu K hb, raw_norm_le hW hGn K hNb,
    hu.integrable_sq, hGi, hFu.integrable_sq, hWi, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∫ x, (K : ℝ) ^ 2 * u x ^ 2 ∂μ :=
        integral_mono hFu.integrable_sq (hu.integrable_sq.const_mul _) hsq
      _ = _ := integral_const_mul _ _
  · exact integral_congr_ae (ae_of_all _ hinner)
  · calc
      _ ≤ ∫ x, (K : ℝ) ^ 2 * g.inner x (G x) (G x) ∂μ :=
        integral_mono hWi (hGi.const_mul _) hgrad
      _ = _ := integral_const_mul _ _

/-- The raw scalar and tangent representatives may both be changed on null sets. -/
theorem HasWeakRiemannianGradLp.smooth_comp_ae {g : SmoothRiemannianMetric I M}
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ))
    (v : M → ℝ) (Z : ∀ x : M, TangentSpace I x)
    (hv : v =ᵐ[riemannianVolumeMeasure I M g] u)
    (hZ : (fun x => (Z x : E)) =ᵐ[riemannianVolumeMeasure I M g] (fun x => (G x : E))) :
    let μ := riemannianVolumeMeasure I M g
    let Fu := fun x => F (u x)
    let W := fun x => deriv F (u x) • G x
    HasWeakRiemannianGradLp g (fun x => F (v x)) (fun x => deriv F (v x) • Z x) ∧
    MemLp (fun x => F (v x)) 2 μ ∧
    MemLp (fun x => Real.sqrt (g.inner x (deriv F (v x) • Z x)
      (deriv F (v x) • Z x))) 2 μ ∧
    (fun x => F (v x)) =ᵐ[μ] Fu ∧
    (fun x => (deriv F (v x) • Z x : E)) =ᵐ[μ] (fun x => (W x : E)) ∧
    Integrable (fun x => (F (v x)) ^ 2) μ ∧
    Integrable (fun x => g.inner x (deriv F (v x) • Z x) (deriv F (v x) • Z x)) μ ∧
    (∫ x, (F (v x)) ^ 2 ∂μ) = ∫ x, (Fu x) ^ 2 ∂μ ∧
    (∫ x, g.inner x (deriv F (v x) • Z x) (deriv F (v x) • Z x) ∂μ) =
      ∫ x, g.inner x (W x) (W x) ∂μ := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨hFu, hW, _, _, _, _, hFi, hWi, _⟩ := smooth_comp_metricL2 g hu hGn F hF hF0 K hK
  have hf : (fun x => F (v x)) =ᵐ[μ] (fun x => F (u x)) :=
    hv.mono (fun x hx => congrArg F hx)
  have hz : (fun x => (deriv F (v x) • Z x : E)) =ᵐ[μ]
      (fun x => (deriv F (u x) • G x : E)) := by
    filter_upwards [hv, hZ] with x hx hy
    rw [hx, hy]
  have hn : (fun x => Real.sqrt (g.inner x (deriv F (v x) • Z x)
      (deriv F (v x) • Z x))) =ᵐ[μ]
      (fun x => Real.sqrt (g.inner x (deriv F (u x) • G x) (deriv F (u x) • G x))) := by
    filter_upwards [hz] with x hx
    rw [hx]
  have hsq : (fun x => F (v x) ^ 2) =ᵐ[μ] (fun x => F (u x) ^ 2) := by
    filter_upwards [hf] with x hx
    rw [hx]
  have henergy : (fun x => g.inner x (deriv F (v x) • Z x) (deriv F (v x) • Z x)) =ᵐ[μ]
      (fun x => g.inner x (deriv F (u x) • G x) (deriv F (u x) • G x)) := by
    filter_upwards [hz] with x hx
    rw [hx]
  exact ⟨weak_congr (hG.smooth_comp hu hGn F hF hF0 K hK) hf hz,
    hFu.ae_eq hf.symm, hW.ae_eq hn.symm, hf, hz, hFi.congr hsq.symm,
    hWi.congr henergy.symm, integral_congr_ae hsq, integral_congr_ae henergy⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
