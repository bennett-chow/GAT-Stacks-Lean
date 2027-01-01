/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ActualTraceRegularity
import RicciFlow.Analysis.Parabolic.LiYau.TimeWeightedSource
import RicciFlow.Geometry.Flow.RicciFlow.QuadraticTimeChangedComparison

/-! # Complete-manifold upper bound for the actual Perelman trace -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Flow RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A positive smooth conjugate solution on an actual complete bounded-curvature
Ricci flow has a trace upper bound at every interior positive time. No kernel,
mass, amplitude, lower Gaussian bound, or derivative curvature bound is used. -/
theorem complete_perelman_trace_bound_interior
    (g : ℝ → SmoothRiemannianMetric I M) {a b B₀ : ℝ}
    (hn : 2 ≤ Module.finrank ℝ E) (hB₀ : 0 ≤ B₀)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B₀)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioc 0 (b - a) ×ˢ univ))
    (hpos : ∀ s ∈ Ioc 0 (b - a), ∀ x, 0 < u s x)
    (hheat : ∀ s ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita (g (b - s))) (g (b - s)) (u s) x -
        metricScalarAt (g (b - s)) x * u s x) s)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - a)) (x : M) :
    τ * slicePerelmanTrace (g (b - τ)) (u τ) τ x ≤
      2 * (Module.finrank ℝ E : ℝ) ^ 2 * B₀ * τ + 16 * (Module.finrank ℝ E : ℝ) := by
  have hab : a < b := by linarith [hτ.1, hτ.2]
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  let n : ℝ := Module.finrank ℝ E
  let K := n ^ 2 * B₀
  let κ := (n - 1) * B₀
  let h := τ / 2
  let B := fun r => slicePerelmanTrace (g (b - r)) (u r) r
  let Y := fun s => B (s + h)
  let w := fun s y => s * Y s y
  let V := fun s y => gradientFun (g (b - (s + h)))
    (perelmanPotential (Module.finrank ℝ E) (s + h) (u (s + h))) y
  have hn1 : 1 ≤ Module.finrank ℝ E := by omega
  have hn0 : 0 < Module.finrank ℝ E := by omega
  have hnp : 0 < n := by
    dsimp only [n]
    exact_mod_cast hn0
  have hK : 0 ≤ K := by positivity
  have hκ : 0 ≤ κ := mul_nonneg (sub_nonneg.mpr (by dsimp only [n]; exact_mod_cast hn1)) hB₀
  have hh : 0 < h := div_pos hτ.1 (by norm_num)
  have hr (s : ℝ) (hs : s ∈ Icc 0 h) : s + h ∈ Ioo 0 (b - a) := by
    dsimp only [h] at hs ⊢
    constructor <;> linarith [hs.1, hs.2, hτ.1, hτ.2]
  have htime (s : ℝ) (hs : s ∈ Icc 0 h) : b - (s + h) ∈ Icc a b :=
    ⟨by linarith [(hr s hs).2], by linarith [(hr s hs).1]⟩
  have hBc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry B)
      (Ioc 0 (b - a) ×ˢ univ) :=
    actual_perelman_trace_contMDiffOn g hflow Set.Subset.rfl u hu hpos
  have hBi := hBc.mono (Set.prod_mono Ioo_subset_Ioc_self Set.Subset.rfl)
  have hBt (r : ℝ) (hr' : r ∈ Ioo 0 (b - a)) (y : M) :
      DifferentiableAt ℝ (fun s => B s y) r := by
    have ht := (hBi.contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr', mem_univ y⟩)).comp r
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := y)))
    exact (contMDiffAt_iff_contDiffAt.mp ht).differentiableAt (by simp)
  have hYc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Y)
      (Icc 0 h ×ˢ univ) := by
    have hshift : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1 + h, p.2)) :=
      (contMDiff_fst.add (contMDiff_const (c := h))).prodMk contMDiff_snd
    exact hBc.comp (f := fun p : ℝ × M => (p.1 + h, p.2)) hshift.contMDiffOn
      (fun p hp => ⟨Ioo_subset_Ioc_self (hr p.1 hp.1), hp.2⟩)
  have hYs (s : ℝ) (hs : s ∈ Icc 0 h) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Y s) :=
    hYc.comp_contMDiff (f := fun y : M => (s, y))
      ((contMDiff_const (c := s)).prodMk contMDiff_id) (fun y => ⟨hs, mem_univ y⟩)
  have hYt (s : ℝ) (hs : s ∈ Icc 0 h) (y : M) :
      DifferentiableAt ℝ (fun r => Y r y) s :=
    (hBt (s + h) (hr s hs) y).comp s (differentiableAt_id.add_const h)
  have hwc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w)
      (Icc 0 h ×ˢ univ) := contMDiffOn_fst.mul hYc
  have hbound := quadratic_subsolution_le_time_change_at_regular_top S hS
    (fun s => b - (s + h)) (continuous_const.sub (continuous_id.add continuous_const))
    hh.le hn hκ (show 0 ≤ 2 * K * h by positivity)
    (fun s hs => htime s hs)
    (fun s hs => show b - (s + h) ∈ Ioo a b from
      ⟨by linarith [(hr s ⟨hs.1.le, hs.2⟩).2], by linarith [(hr s ⟨hs.1.le, hs.2⟩).1]⟩)
    (fun s _ => (differentiableAt_id.add_const h).const_sub b)
    (fun s _ => by
      have hd := ((hasDerivAt_id s).add_const h).const_sub b
      change HasDerivAt (fun r : ℝ => b - (r + h)) (-1) s at hd
      rw [hd.deriv]
      norm_num)
    (fun s hs => hc (b - (s + h)) (htime s hs))
    (fun s hs y v => abs_ricci_le_of_curvature_bound (g (b - (s + h))) hn1
      (hRm (b - (s + h)) (htime s ⟨hs.1.le, hs.2⟩)) y v)
    V w hwc.continuousOn
    (fun s hs y => differentiableAt_id.mul (hYt s ⟨hs.1.le, hs.2⟩ y))
    (fun s hs => (contMDiff_const.mul (hYs s ⟨hs.1.le, hs.2⟩)).of_le (by simp))
    (fun s hs y hlarge => ?_) (fun y => by simp only [w, zero_mul, le_refl]) x
  · have hmax : max (2 * K * h) (8 * n) ≤ 2 * K * h + 8 * n :=
      max_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left (by positivity))
    have hb := hbound.trans hmax
    have he : h + h = τ := by dsimp only [h]; ring
    dsimp only [w, Y, B] at hb
    rw [he] at hb
    dsimp only [h, K, n] at hb ⊢
    nlinarith only [hb]
  · have hsc : s ∈ Icc 0 h := ⟨hs.1.le, hs.2⟩
    have hR : |metricScalarAt (g (b - (s + h))) y| ≤ K :=
      (RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm
        (g (b - (s + h))) y).trans (mul_le_mul_of_nonneg_left
          (hRm (b - (s + h)) (htime s hsc) y) (sq_nonneg _))
    have hlarge' : 2 * K < Y s y := by
      by_contra hnot
      have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) hs.1.le
      have h₂ := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 2 * K by positivity)
      change 2 * K * h < s * Y s y at hlarge
      nlinarith only [h₁, h₂, hlarge]
    have hsrc := actual_perelman_trace_quadratic_source g hab hflow hn0 u
      (hu.mono (Set.prod_mono Ioo_subset_Ioc_self Set.Subset.rfl))
      (fun r hr' => hpos r (Ioo_subset_Ioc_self hr')) hheat (hr s hsc) y
    have hcoerce := trace_source_coercive_scaled hnp
      (metric_inner_self_nonneg (g (b - (s + h))) y (V s y))
      (show 2 * |metricScalarAt (g (b - (s + h))) y| ≤ B (s + h) y by
        change _ ≤ Y s y
        linarith only [hR, hlarge']) hsrc
    have hder : deriv (fun r => Y r y) s = deriv (fun r => B r y) (s + h) := by
      have hd := (hBt (s + h) (hr s hsc) y).hasDerivAt.comp s
        ((hasDerivAt_id s).add_const h)
      simpa only [mul_one, Y, Function.comp_def, id_eq] using hd.deriv
    have hsource : 8 * n * (deriv (fun r => Y r y) s -
        laplacian (LeviCivita (g (b - (s + h)))) (g (b - (s + h))) (Y s) y +
        2 * (g (b - (s + h))).inner y (V s y)
          (gradientFun (g (b - (s + h))) (Y s) y)) ≤
        -(Y s y) ^ 2 - 4 * Y s y * (g (b - (s + h))).inner y (V s y) (V s y) := by
      rw [hder]
      exact hcoerce
    exact time_weighted_trace_source (g (b - (s + h))) Y s y (V s y)
      (hYt s hsc y) (hYs s hsc) hsource

end RicciFlow.Analysis.Entropy
