/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.StrongMollification
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Same-sequence smoothing in the actual finite-dimensional chart model

Transport the actual nonnegative Euclidean mollifier sequence through the
canonical model-to-Euclidean continuous linear equivalence. One compact support,
one Lipschitz constant, uniform convergence and a.e. convergence of actual
Frechet derivatives survive together. The a.e. measure is the actual `modelHaar`.

The map is not assumed to be an isometry: the Lipschitz constant acquires its
operator norm. The pinned exact pushforward identity transports the a.e. event.
The derivative is composed with the same linear map, using the actual derivative
composition theorem. Manifold pullback and finite partition assembly are separate.
The checked compact-chart energy adapter obtains strong metric-gradient limits
from this common bound and a.e. derivative convergence.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory):
`exists_nonneg_smooth_compactSupport_uniform_derivative_approx_model` from
`exists_nonneg_smooth_compactSupport_approx_of_measurePreserving` in
`Analysis/Sobolev/Tools/Mollification/LinearEquivApproximation.lean`. Changes: the transport through
the linear equivalence `toEuclidean` is taken over for a different approximation property (uniform
convergence, a common Lipschitz constant and almost-everywhere convergence of the derivatives, in
place of `L¹` convergence of the function and its derivative).
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Topology NNReal
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Construct one nonnegative smooth approximation on the actual normed chart model,
with common compact support and Lipschitz constant, uniform convergence, and actual
derivative convergence a.e. for the canonical model Haar measure. -/
theorem exists_nonneg_smooth_compactSupport_uniform_derivative_approx_model
    {u : E → ℝ} (hu : LocallyLipschitz u) (huc : HasCompactSupport u)
    (hu0 : ∀ x, 0 ≤ u x) {Ω : Set E} (hΩ : IsOpen Ω) (hs : tsupport u ⊆ Ω) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧ tsupport u ⊆ K ∧
      ∃ C : ℝ≥0, LipschitzWith C u ∧ ∃ v : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ tsupport (v n) ⊆ K ∧
          (∀ x, 0 ≤ v n x) ∧ LipschitzWith C (v n)) ∧
        TendstoUniformly v u atTop ∧
        (∀ᵐ x ∂(modelHaar (E := E)),
          Tendsto (fun n => fderiv ℝ (v n) x) atTop (𝓝 (fderiv ℝ u x))) := by
  let e := toEuclidean (E := E)
  let u' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := u ∘ e.symm
  let Ω' := e.symm ⁻¹' Ω
  have hu' : LocallyLipschitz u' :=
    hu.comp e.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  have huc' : HasCompactSupport u' := huc.comp_homeomorph e.symm.toHomeomorph
  have hs' : tsupport u' ⊆ Ω' :=
    (tsupport_comp_subset_preimage u e.symm.continuous).trans (preimage_mono hs)
  obtain ⟨K', hK', hKΩ', huK', _, C, hC, v', hv', hunif, hder, _⟩ :=
    exists_nonneg_smooth_compactSupport_uniform_sq_gradient_approx hu' huc'
      (fun x => hu0 (e.symm x)) (hΩ.preimage e.symm.continuous) hs'
  let K : Set E := e ⁻¹' K'
  let v : ℕ → E → ℝ := fun n => v' n ∘ e
  have hu'e : u' ∘ e = u := by funext x; simp only [u', Function.comp_apply, e.symm_apply_apply]
  have hK : IsCompact K := by
    dsimp only [K]
    rw [← e.image_symm_eq_preimage]
    exact hK'.image e.symm.continuous
  have hKΩ : K ⊆ Ω := by
    intro x hx
    have h := hKΩ' hx
    simpa only [Ω', mem_preimage, e.symm_apply_apply] using h
  have huK : tsupport u ⊆ K := by
    rw [← hu'e]
    exact (tsupport_comp_subset_preimage u' e.continuous).trans (preimage_mono huK')
  let C' : ℝ≥0 := C * ‖e.toContinuousLinearMap‖₊
  have hCu : LipschitzWith C' u := by
    have h := hC.comp e.toContinuousLinearMap.lipschitzWith
    change LipschitzWith C' (u' ∘ e) at h
    rwa [hu'e] at h
  refine ⟨K, hK, hKΩ, huK, C', hCu, v, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hv' n).1.comp e.contDiff,
      (tsupport_comp_subset_preimage (v' n) e.continuous).trans
        (preimage_mono (hv' n).2.1),
      (fun x => (hv' n).2.2.1 (e x)),
      (hv' n).2.2.2.1.comp e.toContinuousLinearMap.lipschitzWith⟩
  · simpa only [hu'e] using hunif.comp e
  · have hp : MeasurePreserving e (modelHaar (E := E)) volume :=
      ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
    let T : ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
      (ContinuousLinearMap.compL ℝ E _ ℝ).flip e.toContinuousLinearMap
    have hd (f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) (x : E) :
        fderiv ℝ (f ∘ e) x = T (fderiv ℝ f (e x)) := e.comp_right_fderiv
    have hdu (x : E) : fderiv ℝ u x = T (fderiv ℝ u' (e x)) := by
      rw [← hu'e]
      exact hd u' x
    filter_upwards [hp.quasiMeasurePreserving.ae hder] with x hx
    simp only [v, hd, hdu]
    exact (T.continuous.tendsto _).comp hx

end RicciFlow.Analysis.Sobolev
