/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCircleMixture
import OriginalDeficitOverlapSources

/-! # Variable directions in a metric potential -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use the actual squared speed extended by zero. The centers and
directions may be correlated. The energy conclusion needs a smooth
averaged potential, with no smoothness across the chart deletion. -/
def nativeDirectionalEnergyContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (S : Set E) (v : E → ℝ),
    MeasurableSet S → Measurable v →
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
      (h : SmoothRiemannianMetric 𝓘(ℝ, V) W) (F : E → W),
      let H := fun x d =>
        let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
        h.inner (F x) Y Y
      (∀ x ∈ S, ContDiffAt ℝ 2 v x ∧
        ∀ d : E, let Q := fderiv ℝ (fderiv ℝ v) x
                 H x d = (Q d d + Q (Complex.I • d) (Complex.I • d)) / 2) →
      let L := fun a : E × E => S.indicator (fun x => H x a.2) a.1
      Measurable L ∧ (∀ a, 0 ≤ L a) ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
        (p d : X → E), Measurable p → Measurable d → (∀ᵐ w ∂μ, p w ∈ S) →
        (∃ R M : ℝ, 0 < R ∧ ∀ᵐ w ∂μ, ∀ z : ℂ, ‖z‖ < R → |v (p w + z • d w)| ≤ M) →
        (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ w ∂μ,
          0 ≤ Real.circleAverage (fun z : ℂ => v (p w + z • d w) - v (p w)) 0 r) →
        let P := fun z : ℂ => ∫ w, v (p w + z • d w) ∂μ
        let B := fderiv ℝ (fderiv ℝ P) 0
        ContDiffAt ℝ 2 P 0 →
        Integrable (fun w => L (p w, d w)) μ ∧
        (∫ w, L (p w, d w) ∂μ) ≤ (B 1 1 + B Complex.I Complex.I) / 2

/-- Recover the same function on every pair of a point and a
direction. Measurability follows before any law is chosen. -/
theorem native_directional_energy : nativeDirectionalEnergyContract := by
  intro E _ _ _ _ _ S v hS hv V _ _ W _ _ _ h F H hF L
  let g := fun (a : E × E) (z : ℂ) => v (a.1 + z • a.2) - v a.1
  let G := fun r (a : E × E) =>
    S.indicator (fun x => Real.circleAverage (g (x, a.2)) 0 r / r ^ 2) a.1
  have hg : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g
    fun_prop
  have hlim (x : E) (hx : x ∈ S) (d : E) :
      Tendsto (fun r => Real.circleAverage (g (x, d)) 0 r / r ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (H x d / 2)) := by
    obtain ⟨hc, hh⟩ := native_slice_hessian v x d (hF x hx).1
    have ht := native_circle_hessian _ hc
    dsimp only at ht
    rw [hh, hh, one_smul, zero_smul, add_zero] at ht
    have he := (hF x hx).2 d
    dsimp only at he
    rw [he, div_div]
    norm_num
    exact ht
  have hm : Measurable (fun a => L a / 2) := by
    apply measurable_of_tendsto_metrizable' (f := G) (𝓝[>] (0 : ℝ))
    · intro r
      exact ((native_circle_measurable hg r).div_const (r ^ 2)).indicator
        (hS.preimage measurable_fst)
    rw [tendsto_pi_nhds]
    rintro ⟨x, d⟩
    by_cases hx : x ∈ S
    · simpa only [G, L, indicator_of_mem hx] using hlim x hx d
    · simp only [G, L, indicator_of_notMem hx, zero_div]
      exact tendsto_const_nhds
  have hL (a : E × E) : 0 ≤ L a := by
    by_cases hx : a.1 ∈ S
    · unfold L
      rw [indicator_of_mem hx]
      let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F a.1 a.2
      change 0 ≤ h.inner (F a.1) Y Y
      rcases eq_or_ne Y 0 with hY | hY
      · simp [hY]
      exact (h.pos _ _ hY).le
    · exact (indicator_of_notMem hx _).ge
  refine ⟨?_, hL, ?_⟩
  · simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hm.mul_const 2
  intro X _ μ _ p d hp hd ha hb hs P B hP
  let u := fun w (z : ℂ) => v (p w + z • d w)
  have hu : Measurable (Function.uncurry u) := by
    unfold Function.uncurry u
    fun_prop
  have hj := native_circle_mixture μ u (fun w => L (p w, d w) / 2)
    ((B 1 1 + B Complex.I Complex.I) / 4) hu (hm.comp (hp.prodMk hd))
    (ae_of_all _ fun w => div_nonneg (hL (p w, d w)) zero_le_two) hb
  obtain ⟨hi, ht⟩ := hj (by simpa only [u, zero_smul, add_zero] using hs) (by
    filter_upwards [ha] with w hw
    simpa only [u, g, L, zero_smul, add_zero, indicator_of_mem hw] using hlim (p w) hw (d w))
    (native_circle_hessian P hP)
  constructor
  · simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hi.mul_const 2
  rw [integral_div] at ht
  linarith only [ht]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_directional_energy))

end DifferentialGeometry.PDE.RicciFlow
end
