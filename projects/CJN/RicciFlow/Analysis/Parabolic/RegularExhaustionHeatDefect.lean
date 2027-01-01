/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionSubMarkov
import RicciFlow.Analysis.Parabolic.RegularExhaustionPointwiseInitial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quantitative heat evolution of compact smooth data

The actual heat semigroup preserves absolute constant bounds. Its pointwise time
derivative for compact smooth data is heat evolution of the actual Laplacian.
The pointwise initial limit and the mean-value estimate then give the global
bound |P_t f - f| <= t sup |Delta f|.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem regularExhaustionSmoothHeat_abs_le_const (t : ℝ) (ht : 0 < t) (F : L2)
    {c : ℝ} (hc : 0 ≤ c) (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |F x| ≤ c) (x : M) :
    |regularExhaustionSmoothHeat I g t ht F x| ≤ c := by
  apply abs_le.mpr
  constructor
  · have hn : ∀ᵐ y ∂riemannianVolumeMeasure I M g, (-F) y ≤ c := by
      filter_upwards [hF, Lp.coeFn_neg F] with y hy hn
      rw [hn, Pi.neg_apply]
      linarith [(abs_le.mp hy).1]
    have hh := regularExhaustionSmoothHeat_le_const I g t ht (-F) hc hn x
    have heq : regularExhaustionSmoothHeat I g t ht (-F) =
        -regularExhaustionSmoothHeat I g t ht F :=
      map_neg (regularExhaustionSmoothHeatLinear I g t ht) F
    rw [heq] at hh
    change -(regularExhaustionSmoothHeat I g t ht F x) ≤ c at hh
    linarith
  · exact regularExhaustionSmoothHeat_le_const I g t ht F hc
      (hF.mono fun _ hy => le_of_abs_le hy) x

theorem regularExhaustionHeatFunction_smooth_hasDerivAt
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) (U V : L2)
    (hU : (U : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] (φ : M → ℝ))
    (hV : (V : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] ΔG g φ)
    (t : ℝ) (ht : 0 < t) (x : M) :
    HasDerivAt (fun s => regularExhaustionHeatFunction I g s U x)
      (regularExhaustionSmoothHeat I g t ht V x) t := by
  have hg := regularExhaustionGenerator_smooth_graph I g φ φ.contMDiff hc U V hU hV
  obtain ⟨u, hu, hv⟩ := (regularExhaustionGenerator I g).mem_graph_iff.mp hg
  have hlap := regularExhaustionSmoothHeat_generator_laplacian I g t ht u
  rw [hu, hv] at hlap
  have hd := regularExhaustionHeatFunction_hasDerivAt I g t ht U x
  rw [regularExhaustionHeatFunction_pos I g t ht, hlap] at hd
  exact hd

theorem regularExhaustionHeat_smooth_laplacian_bound
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) (U : L2)
    (hU : (U : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] (φ : M → ℝ))
    {c : ℝ} (hc0 : 0 ≤ c) (hΔ : ∀ y, |ΔG g φ y| ≤ c)
    (t : ℝ) (ht : 0 < t) (x : M) :
    |regularExhaustionSmoothHeat I g t ht U x - φ x| ≤ c * t := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hΔc : HasCompactSupport (ΔG g φ) :=
    DifferentialGeometry.Integral.DivergenceTheorem.hasCompactSupport_divergence_g g
      (hasCompactSupport_grad_g g φ hc)
  have hΔLp : MemLp (ΔG g φ) 2 μ := (Δ_g_contMDiff g φ).continuous.memLp_of_hasCompactSupport hΔc
  let V : L2 := hΔLp.toLp (ΔG g φ)
  have hV : (V : M → ℝ) =ᵐ[μ] ΔG g φ := hΔLp.coeFn_toLp
  have hVbound : ∀ᵐ y ∂μ, |V y| ≤ c := by
    filter_upwards [hV] with y hy
    rw [hy]
    exact hΔ y
  let f : ℝ → ℝ := fun s => regularExhaustionHeatFunction I g s U x
  let d : ℝ → ℝ := fun s => regularExhaustionHeatFunction I g s V x
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f (d s) s := by
    rw [show d s = regularExhaustionSmoothHeat I g s hs V x from
      congrArg (fun w : C^∞⟮I, M; ℝ⟯ => w x) (regularExhaustionHeatFunction_pos I g s hs V)]
    exact regularExhaustionHeatFunction_smooth_hasDerivAt I g φ hc U V hU hV s hs x
  have hbound (s : ℝ) (hs : 0 < s) : ‖d s‖ ≤ c := by
    change ‖regularExhaustionHeatFunction I g s V x‖ ≤ c
    rw [regularExhaustionHeatFunction_pos I g s hs, Real.norm_eq_abs]
    exact regularExhaustionSmoothHeat_abs_le_const I g s hs V hc0 hVbound x
  have hseg (a : ℝ) (ha : 0 < a) (hat : a ≤ t) : |f t - f a| ≤ c * (t - a) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s (hs : s ∈ Icc a t) => (hd s (ha.trans_le hs.1)).hasDerivWithinAt)
      (fun s (hs : s ∈ Ico a t) => hbound s (ha.trans_le hs.1)) t (right_mem_Icc.mpr hat)
    exact h
  have hlim := regularExhaustionHeat_smooth_pointwise_initial I g φ hc U hU x
  have hleft : Tendsto (fun a => |f t - f a|) (𝓝[>] 0) (𝓝 |f t - φ x|) :=
    (tendsto_const_nhds.sub hlim).abs
  have hright : Tendsto (fun a : ℝ => c * (t - a)) (𝓝[>] 0) (𝓝 (c * t)) := by
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hid)
  have h := le_of_tendsto_of_tendsto hleft hright (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with a ha hat
    exact hseg a ha hat.le)
  simpa only [f, regularExhaustionHeatFunction_pos I g t ht] using h
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
