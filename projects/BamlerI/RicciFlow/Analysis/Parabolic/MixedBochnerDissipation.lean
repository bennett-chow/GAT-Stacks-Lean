/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.BochnerDissipation
import RicciFlow.Geometry.Operator.HessianLinearity
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
/-! # Actual mixed Bochner dissipation on a physical time interval

Polarization and within-interval regularity use actual gradients, Hessians,
Ricci curvature and the metric time derivative. No curvature sign is required.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
private local instance (y : M) :
    NormedAddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
private local instance (y : M) :
    NormedSpace ℝ (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))

/-- The actual mixed Bochner density, with physical within-time metric derivative. -/
def mixedHeatBochnerDissipation (g : ℝ → SmoothRiemannianMetric I M)
    (s t : ℝ) (u v : ℝ → M → ℝ) (r : ℝ) (y : M) : ℝ :=
  2 * inner0S (g r) y 2 (hessTensorAt (g r) (u r) y) (hessTensorAt (g r) (v r) y) +
    derivWithin (fun q => (g q).inner y (gradientFun (g r) (u r) y)
      (gradientFun (g r) (v r) y)) (Icc s t) r +
    2 * ricciTensor (g r) y (gradientFun (g r) (u r) y) (gradientFun (g r) (v r) y)

/-- Polarization of the actual signed Bochner density; no sign condition is used. -/
theorem heatBochnerDissipation_polarize
    (g : ℝ → SmoothRiemannianMetric I M) {s t r : ℝ}
    (hJ : UniqueDiffWithinAt ℝ (Icc s t) r) (y : M)
    (hg : DifferentiableWithinAt ℝ (fun q => (g q).inner y) (Icc s t) r)
    {u v : ℝ → M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ (u r))
    (hv : ContMDiff I 𝓘(ℝ) ∞ (v r)) :
    heatBochnerDissipation g s t (u+v) r y -
      heatBochnerDissipation g s t u r y - heatBochnerDissipation g s t v r y =
        2 * mixedHeatBochnerDissipation g s t u v r y := by
  have hd (V W : TangentSpace I y) :
      derivWithin (fun q => (g q).inner y V W) (Icc s t) r =
        derivWithin (fun q => (g q).inner y) (Icc s t) r V W := by
    have h := (hg.hasDerivWithinAt.clm_apply
      (hasDerivWithinAt_const r (Icc s t) V)).clm_apply
        (hasDerivWithinAt_const r (Icc s t) W)
    simpa only [map_zero, add_zero] using h.derivWithin hJ
  have hs (V W : TangentSpace I y) :
      derivWithin (fun q => (g q).inner y) (Icc s t) r V W =
        derivWithin (fun q => (g q).inner y) (Icc s t) r W V := by
    rw [← hd, ← hd]
    congr 1
    funext q
    exact (g q).symm y V W
  have he : (u+v) r = fun z => u r z + v r z := rfl
  simp only [heatBochnerDissipation, mixedHeatBochnerDissipation, he,
    hessTensorAt_add (g r) hu hv, normSq0S_add,
    gradientFun_add (g r) (hu.mdifferentiable (by simp) y) (hv.mdifferentiable (by simp) y)]
  simp_rw [hd]
  simp only [map_add, add_apply]
  rw [hs (gradientFun (g r) (v r) y) (gradientFun (g r) (u r) y),
    ricciTensor_symm (g r) y (gradientFun (g r) (v r) y) (gradientFun (g r) (u r) y)]
  ring

/-- Actual mixed Bochner production is smooth within the entire physical interval. -/
theorem mixedHeatBochnerDissipation_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Icc s t ×ˢ univ))
    {u v : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s t ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s t ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (mixedHeatBochnerDissipation g s t u v)) (Icc s t ×ˢ univ) := by
  have hsum := heatBochnerDissipation_contMDiffOn g hst hg (u := u+v) (hu.add hv)
  have hc := ((hsum.sub (heatBochnerDissipation_contMDiffOn g hst hg hu)).sub
    (heatBochnerDissipation_contMDiffOn g hst hg hv)).div_const 2
  apply hc.congr
  intro p hp
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : ∀ x : M, NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  have ht := ContMDiffWithinAt.fiberwise_time_contDiffWithinAt
    (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (f := fun q x => (g q).inner x) (hg p hp) (mem_univ p.2)
  have hs (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s t ×ˢ univ)) :
      ContMDiff I 𝓘(ℝ) ∞ (f p.1) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set M)) (fun _ _ => ⟨hp.1, mem_univ _⟩))
  have he := heatBochnerDissipation_polarize g (uniqueDiffOn_Icc hst p.1 hp.1) p.2
    (ht.differentiableWithinAt (by simp)) (hs u hu) (hs v hv)
  change mixedHeatBochnerDissipation g s t u v p.1 p.2 =
    (heatBochnerDissipation g s t (u+v) p.1 p.2 -
      heatBochnerDissipation g s t u p.1 p.2 - heatBochnerDissipation g s t v p.1 p.2)/2
  linarith only [he]
/-- The diagonal mixed density is exactly the original Bochner density. -/
theorem mixedHeatBochnerDissipation_self (g : ℝ → SmoothRiemannianMetric I M)
    (s t : ℝ) (u : ℝ → M → ℝ) :
    mixedHeatBochnerDissipation g s t u u = heatBochnerDissipation g s t u := rfl
end RicciFlow.Analysis.Heat.Evolving
