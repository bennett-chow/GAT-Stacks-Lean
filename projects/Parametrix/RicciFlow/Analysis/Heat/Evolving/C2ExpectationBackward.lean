/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.C2ExpectationTerminal

/-! # Exact backward-scale expectation differentiation -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Reversing time gives the original plus-Laplacian identity on the strict
backward interval. No two-sided derivative at scale zero is asserted. -/
theorem IsEvolvingHeatKernel.expectation_backward_hasDerivAt_C2
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {v dv : ℝ → M → ℝ} {a b s t τ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hv : ContinuousOn (Function.uncurry v) (Ioo 0 (t - s) ×ˢ univ))
    (hdv : ContinuousOn (Function.uncurry dv) (Ioo 0 (t - s) ×ˢ univ))
    (hv' : ∀ q ∈ Ioo 0 (t - s), ∀ y, HasDerivAt (fun σ => v σ y) (dv q y) q)
    (hsp : ∀ q ∈ Ioo 0 (t - s), ContMDiff I 𝓘(ℝ, ℝ) 2 (v q))
    (has : a ≤ s) (htb : t ≤ b) (hτ : τ ∈ Ioo 0 (t - s)) (x : M) :
    HasDerivAt (fun σ => ∫ y, v σ y ∂closedTransitionMeasure g K (t - σ) t x)
      (∫ y, dv τ y + sliceLaplacian g (t - τ) (v τ) y
        ∂closedTransitionMeasure g K (t - τ) t x) τ := by
  let w := fun r y => v (t - r) y
  let dw := fun r y => -dv (t - r) y
  have hmap : MapsTo (fun p : ℝ × M => (t - p.1, p.2))
      (Ioo s t ×ˢ univ) (Ioo 0 (t - s) ×ˢ univ) := by
    intro p hp
    exact ⟨⟨sub_pos.mpr hp.1.2, sub_lt_sub_left hp.1.1 t⟩, hp.2⟩
  have hc : Continuous (fun p : ℝ × M => (t - p.1, p.2)) := by fun_prop
  have hw : ContinuousOn (Function.uncurry w) (Ioo s t ×ˢ univ) :=
    hv.comp hc.continuousOn hmap
  have hdw : ContinuousOn (Function.uncurry dw) (Ioo s t ×ˢ univ) :=
    (hdv.comp hc.continuousOn hmap).neg
  have hw' (r : ℝ) (hr : r ∈ Ioo s t) (y : M) :
      HasDerivAt (fun q => w q y) (dw r y) r := by
    have h := (hv' (t - r) ⟨sub_pos.mpr hr.2, sub_lt_sub_left hr.1 t⟩ y).comp r
      ((hasDerivAt_const r t).sub (hasDerivAt_id r))
    simpa only [Function.comp_def, sub_self, zero_sub, mul_neg_one, w, dw] using h
  have hwsp (r : ℝ) (hr : r ∈ Ioo s t) : ContMDiff I 𝓘(ℝ, ℝ) 2 (w r) :=
    hsp (t - r) ⟨sub_pos.mpr hr.2, sub_lt_sub_left hr.1 t⟩
  have hr : t - τ ∈ Ioo s t := by constructor <;> linarith [hτ.1, hτ.2]
  have hd := hK.expectation_hasDerivAt_C2 hg hw hdw hw' hwsp has htb hr x
  have hb := hd.comp τ ((hasDerivAt_const τ t).sub (hasDerivAt_id τ))
  have he (σ : ℝ) : t - (t - σ) = σ := by ring
  have hfun : (fun σ => ∫ y, w (t - σ) y
      ∂closedTransitionMeasure g K (t - σ) t x) =
      (fun σ => ∫ y, v σ y ∂closedTransitionMeasure g K (t - σ) t x) := by
    funext σ
    simp only [w, he σ]
  change HasDerivAt (fun σ => ∫ y, w (t - σ) y
    ∂closedTransitionMeasure g K (t - σ) t x) _ τ at hb
  rw [hfun] at hb
  apply hb.congr_deriv
  simp only [zero_sub, mul_neg_one, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [heatTestResidual, w, dw]
  rw [he τ]
  ring

end RicciFlow.Analysis.Heat.Evolving
