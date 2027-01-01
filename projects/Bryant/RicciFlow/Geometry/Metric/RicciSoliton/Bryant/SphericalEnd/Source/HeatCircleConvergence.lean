/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatObservableConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Convergence and alignment of the circle-valued heat observable -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace BryantBlueprint.SphericalEnd

/-- The characteristic function at frequency one, expressed by two real heat observables. -/
def heatCircle {X : Type*} [MeasurableSpace X] (μ : Measure X) (b : X → ℝ) : ℂ :=
  ((∫ x, Real.cos (b x) ∂μ : ℝ) : ℂ) + ((∫ x, Real.sin (b x) ∂μ : ℝ) : ℂ) * Complex.I

theorem heatCircle_eq_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {b : X → ℝ} (hb : Measurable b) :
    heatCircle μ b = ∫ x, Complex.exp ((b x : ℂ) * Complex.I) ∂μ := by
  have hi : Integrable (fun x => Complex.exp ((b x : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hb).mul_const _)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (b x)).le)
  apply Complex.ext
  · simpa [heatCircle, Complex.exp_ofReal_mul_I_re] using integral_re hi
  · simpa [heatCircle, Complex.exp_ofReal_mul_I_im] using integral_im hi

/-- The common time-dependent angle may rotate arbitrarily along the approximating
sequence. Subtracting the terminal reference angle retains a single real spatial lift. -/
theorem aligned_heatCircle_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {U V c δ : ι → ℂ} {u v z : ℂ} {r : ℝ}
    (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v))
    (hd : Tendsto δ l (𝓝 z)) (hc : ∀ i, ‖c i‖ = r)
    (h₁ : Tendsto (fun i => V i - c i) l (𝓝 0))
    (h₂ : Tendsto (fun i => U i - δ i * c i) l (𝓝 0)) :
    ‖v‖ = r ∧ u = z * v := by
  have hcv : Tendsto c l (𝓝 v) := by
    simpa only [sub_sub_cancel, sub_zero] using hV.sub h₁
  have hv : ‖v‖ = r := tendsto_nhds_unique hcv.norm (by simpa only [hc] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => r) l (𝓝 r)))
  have he : u - z * v = 0 := tendsto_nhds_unique (hU.sub (hd.mul hcv)) h₂
  exact ⟨hv, sub_eq_zero.mp he⟩

end BryantBlueprint.SphericalEnd

namespace Bamler.MetricFlow.Correspondence
open BryantBlueprint.SphericalEnd
universe u v w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}
  (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow) (k : ℕ → ι) (j : ι)

set_option maxSynthPendingDepth 3 in
/-- Convergence of the complex heat observable from an earlier real height and the
actual kernel rows based at a convergent sequence of later points. -/
theorem tendsto_heatCircle (s t : A) [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times (k n)) (ht : ∀ n, (t : ℝ) ∈ C.times (k n))
    (hjs : (s : ℝ) ∈ C.times j) (hjt : (t : ℝ) ∈ C.times j) (hst : s ≤ t)
    (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
    (hc : Tendsto (fun n => C.fDistanceWithin (k n) j (μ (k n)) (μ j) J) atTop (𝓝 0))
    {L : ℝ≥0} (b : ∀ n, (F (k n)).Slice ⟨s, C.subset_domain _ (hs n)⟩ → ℝ)
    (hb : ∀ n, LipschitzWith L (b n))
    (g : (F j).Slice ⟨s, C.subset_domain j hjs⟩ → ℝ)
    (ha : ∀ y, ∃ yn : ∀ n, (F (k n)).Slice ⟨s, C.subset_domain _ (hs n)⟩,
      Tendsto (fun n => C.embedding (k n) ⟨s, hs n⟩ (yn n)) atTop
        (𝓝 (C.embedding j ⟨s, hjs⟩ y)) ∧ Tendsto (fun n => b n (yn n)) atTop (𝓝 (g y)))
    (x : (F j).Slice ⟨t, C.subset_domain j hjt⟩)
    (hx : x ∈ ((μ j).probability ⟨t, C.subset_domain j hjt⟩ : Measure _).support)
    (xn : ∀ n, (F (k n)).Slice ⟨t, C.subset_domain _ (ht n)⟩)
    (hxn : Tendsto (fun n => C.embedding (k n) ⟨t, ht n⟩ (xn n)) atTop
      (𝓝 (C.embedding j ⟨t, hjt⟩ x))) :
    Tendsto (fun n => heatCircle ((F (k n)).kernel ⟨s, C.subset_domain _ (hs n)⟩
      ⟨t, C.subset_domain _ (ht n)⟩ hst (xn n)) (b n)) atTop
      (𝓝 (heatCircle ((F j).kernel ⟨s, C.subset_domain j hjs⟩
        ⟨t, C.subset_domain j hjt⟩ hst x) g)) := by
  have h (φ : ℝ → ℝ) (hl : LipschitzWith 1 φ) (hφ : ∀ a, ‖φ a‖ ≤ 1) :=
    C.tendsto_kernel_integral_of_moving_tests μ k j s t hs ht hjs hjt hst hsJ htJ hc
      (L := 1 * L) zero_le_one (fun n y => φ (b n y)) (fun n => hl.comp (hb n))
      (fun n y => hφ _) (fun y => φ (g y)) (fun y => by
        obtain ⟨yn, hxy, hv⟩ := ha y
        exact ⟨yn, hxy, (hl.continuous.tendsto _).comp hv⟩) x hx xn hxn
  have hcos := h Real.cos Real.lipschitzWith_cos Real.abs_cos_le_one
  have hsin := h Real.sin Real.lipschitzWith_sin Real.abs_sin_le_one
  exact ((Complex.continuous_ofReal.tendsto _).comp hcos).add
    (((Complex.continuous_ofReal.tendsto _).comp hsin).mul_const Complex.I)

end Bamler.MetricFlow.Correspondence
