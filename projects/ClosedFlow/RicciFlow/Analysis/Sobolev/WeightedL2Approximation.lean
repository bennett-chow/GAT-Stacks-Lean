/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.WeightedApproximation
import RicciFlow.MeasureTheory.Integral.L2Stability
import RicciFlow.Geometry.Operator.Gradient.Norm

/-! # Weighted smooth L2 approximation with controlled intrinsic energy -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry
namespace DifferentialGeometry
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Compact C1 gradient norms belong to every Lp under finite measures absolutely
continuous with respect to Riemannian volume. -/
lemma memLp_gradient_norm_of_contMDiff
    (g : SmoothRiemannianMetric I M) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {μ : Measure M} [IsFiniteMeasure μ] (hμ : μ ≪ riemannianVolumeMeasure I M g)
    (p : ℝ≥0∞) :
    MemLp (fun x => Real.sqrt (g.inner x (gradientFun g h x) (gradientFun g h x))) p μ := by
  obtain ⟨L, _, hL⟩ := exists_riemannian_lipschitz_of_contMDiff g hh
  have hm := Analysis.Sobolev.IntrinsicLp.grad_norm_aesm g
    (Eventually.of_forall (fun x => hh.mdifferentiable (by norm_num) x))
  apply MemLp.of_bound (hm.mono_ac hμ) (L : ℝ)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Geometry.Riemannian.grad_norm_le_lip g hL (hh.mdifferentiable (by norm_num) x)

variable [NeZero (Module.finrank ℝ E)]
/-- Smooth functions approximate a C1 function and its gradient in weighted L2. -/
theorem exists_contMDiff_eLpNorm_errors_le
    (g : SmoothRiemannianMetric I M) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {μ : Measure M} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hμ : μ ≤ c • riemannianVolumeMeasure I M g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
      eLpNorm (fun x => h x - φ x) 2 μ ≤ ENNReal.ofReal δ ∧
      eLpNorm (fun x => Real.sqrt (g.inner x (gradientFun g (fun y => h y - φ y) x)
        (gradientFun g (fun y => h y - φ y) x))) 2 μ ≤ ENNReal.ofReal δ := by
  let D : ℝ := (c ^ ((1 : ℝ) / 2)).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  let η : ℝ := δ / (D + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  have hs : D * η ≤ δ := by
    dsimp [η]
    apply (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) hη.le).trans
    rw [mul_div_cancel₀ _ (by positivity : D + 1 ≠ 0)]
  obtain ⟨L, _, hL⟩ := exists_riemannian_lipschitz_of_contMDiff g hh
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hh.continuous.nnnorm.continuousOn
  have hB' (x : M) : ‖h x‖₊ ≤ B := hB (mem_image_of_mem _ (mem_univ x))
  obtain ⟨φ, hφ, _, hv, hg⟩ := Analysis.Sobolev.IntrinsicLp.exists_smooth_support g
    hL hB' isOpen_univ (subset_univ _) hη
  have trans_bound {f : M → ℝ}
      (hb : eLpNorm f 2 (riemannianVolumeMeasure I M g) ≤ ENNReal.ofReal η) :
      eLpNorm f 2 μ ≤ ENNReal.ofReal δ := by
    have hh := lpNorm_two_le_of_dominated_eLpNorm_le hc hμ hη.le hb
    calc
      _ = ENNReal.ofReal (lpNorm f 2 μ) := (ENNReal.ofReal_toReal hh.1.eLpNorm_ne_top).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hh.2.trans hs)
  refine ⟨φ, hφ, trans_bound hv, ?_⟩
  simpa only [← Geometry.Connection.gradient_eq_gradFun] using trans_bound hg
end
end DifferentialGeometry
namespace DifferentialGeometry
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Smooth L2 approximation preserves the limiting upper intrinsic Dirichlet energy. -/
theorem exists_contMDiff_l2_energy_approximation
    (g : SmoothRiemannianMetric I M) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {μ : Measure M} [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hμ : μ ≤ c • riemannianVolumeMeasure I M g) :
    ∃ φ : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (φ n)) ∧
      Tendsto (fun n => lpNorm (fun x => φ n x - h x) 2 μ) atTop (𝓝 0) ∧
      ∀ n, (∫ x, g.inner x (gradientFun g (φ n) x) (gradientFun g (φ n) x) ∂μ) ≤
        (lpNorm (fun x => Real.sqrt (g.inner x (gradientFun g h x) (gradientFun g h x))) 2 μ +
          1 / ((n : ℝ) + 1)) ^ 2 := by
  have hex (n : ℕ) := exists_contMDiff_eLpNorm_errors_le g hh hc hμ
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose φ hφ hv he using hex
  let N : (M → ℝ) → M → ℝ := fun f x =>
    Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
  have hac := Measure.absolutelyContinuous_of_le_smul hμ
  have hmem (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 1 f) : MemLp (N f) 2 μ :=
    memLp_gradient_norm_of_contMDiff g hf hac 2
  have hval (n : ℕ) : lpNorm (fun x => φ n x - h x) 2 μ ≤ 1 / ((n : ℝ) + 1) := by
    have hh := (memLp_lpNorm_le_of_eLpNorm_le (by positivity) (hv n)).2
    have heq : lpNorm (fun x => φ n x - h x) 2 μ = lpNorm (fun x => h x - φ n x) 2 μ := by
      simpa only [Pi.sub_def] using lpNorm_sub_comm (φ n) h 2 μ
    exact heq.le.trans hh
  refine ⟨φ, hφ, ?_, ?_⟩
  · exact squeeze_zero' (Eventually.of_forall (fun n => lpNorm_nonneg))
      (Eventually.of_forall hval) tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  have hφ1 : ContMDiff I 𝓘(ℝ) 1 (φ n) := (hφ n).of_le (by simp)
  have hNh := hmem h hh
  have hNp := hmem (φ n) hφ1
  have hNd := hmem (fun x => h x - φ n x) (hh.sub hφ1)
  have herror : lpNorm (N (fun x => h x - φ n x)) 2 μ ≤ 1 / ((n : ℝ) + 1) :=
    (memLp_lpNorm_le_of_eLpNorm_le (by positivity) (he n)).2
  have hpt (x : M) : ‖N (φ n) x‖ ≤ N h x + N (fun y => h y - φ n y) x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := gradient_norm_le_add_sub g (hφ1.mdifferentiable (by norm_num) x)
      (hh.mdifferentiable (by norm_num) x)
    rw [gradient_norm_sub_comm g (hφ1.mdifferentiable (by norm_num) x)
      (hh.mdifferentiable (by norm_num) x)] at h
    exact h
  have hnorm : lpNorm (N (φ n)) 2 μ ≤ lpNorm (N h) 2 μ + 1 / ((n : ℝ) + 1) :=
    ((lpNorm_mono_real (hNh.add hNd) hpt).trans
      (lpNorm_add_le hNh (g := N (fun x => h x - φ n x)) (by norm_num))).trans
        (add_le_add_right herror _)
  have hid : (lpNorm (N (φ n)) 2 μ) ^ 2 =
      ∫ x, g.inner x (gradientFun g (φ n) x) (gradientFun g (φ n) x) ∂μ := by
    rw [lpNorm_two_sq_eq_integral_sq hNp.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    exact Real.sq_sqrt (metric_inner_self_nonneg g x _)
  rw [← hid]
  exact (sq_le_sq₀ lpNorm_nonneg (add_nonneg lpNorm_nonneg (by positivity))).mpr hnorm
end
end DifferentialGeometry
