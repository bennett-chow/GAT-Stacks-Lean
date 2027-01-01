/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingInterval
import RicciFlow.Analysis.Heat.EvolvingHeatPDE
import RicciFlow.Bamler.MetricFlow.FlowIsometryRescaling
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Parabolic self-similarities of evolving metric flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36
(the metric flow (3.11) of a super Ricci flow) and Example 3.44 (p. 1158).

The metric flow is the repository's evolving metric flow over an interval of times `J`,
`evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf` (`SmoothFlowEvolvingInterval`): slices
`(M, d_{g_t})`, kernels `K(x,t;·,s) dg_s`. This file shows that it is natural under parabolic
self-similarities of `g`.

Let `ψ` be a diffeomorphism with `ψ^* g_{c r} = c g_r`, `c > 0`, for `s < r < t`. Then:
- `laplacian_comp_of_inner_eq`: `Δ_{g_r}(f ∘ ψ) = c (Δ_{g_{c r}} f) ∘ ψ`
  (DifferentialGeometry's `laplacian_pullbackCross` and `laplacian_scaleMetric`);
- `riemannianEDistOf_apply_of_inner_eq`: `d_{h₂}(ψ x, ψ y) = λ d_{h₁}(x, y)` when
  `ψ^* h₂ = λ² h₁`;
- `integral_timeKernel_comp_of_inner_eq`: **heat-kernel transport**,
  `∫ φ(ψ y) K(x,t;y,s) dg_s(y) = ∫ φ(z) K(ψ x, c t; z, c s) dg_{c s}(z)` for continuous `φ`.

The heat-kernel transport is derived from the contract, not assumed:
- the slab `[c s, c t]` solves the heat equation for `φ` from time `c s`;
- `(r, y) ↦ (that solution)(c r, ψ y)` is a heat solution for `φ ∘ ψ` from time `s` (by the
  Laplacian law);
- by the contract's uniqueness field on `[s, t]` it is the kernel evolution of `φ ∘ ψ`.

`map_kernel_evolvingMetricFlowOfSuperRicciFlowOn_of_inner_eq` is the resulting kernel law
`(ψ)_* ν_{x,t;s} = ν_{ψ(x), c t; c s}` of the metric flow, by uniqueness of measures with the
same integrals of bounded continuous functions.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}

attribute [local instance] borelOf

/-! ### Naturality under scaled pullbacks -/

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
/-- **Laplacian under a scaled pullback.** If `ψ^* h₂ = c h₁` with `c > 0`, then
`Δ_{h₁}(f ∘ ψ) = c (Δ_{h₂} f) ∘ ψ` at every point where `f` is `C²`. -/
theorem laplacian_comp_of_inner_eq (ψ : M ≃ₘ⟮I, I⟯ M) {c : ℝ} (hc : 0 < c)
    (h₁ h₂ : SmoothRiemannianMetric I M)
    (hψ : ∀ x (v w : TangentSpace I x),
      h₂.inner (ψ x) (mfderiv I I ψ x v) (mfderiv I I ψ x w) = c * h₁.inner x v w)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (ψ x)) :
    laplacian (LeviCivita h₁) h₁ (f ∘ ψ) x = c * laplacian (LeviCivita h₂) h₂ f (ψ x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hmet : h₁ = Diffeomorph.pullbackMetricCross (scaleMetric c⁻¹ (inv_pos.mpr hc) h₂) ψ := by
    refine SmoothRiemannianMetric.ext_inner fun y v w => ?_
    rw [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner, hψ, inv_mul_cancel_left₀ hc.ne']
  have hconn : LeviCivita (scaleMetric c⁻¹ (inv_pos.mpr hc) h₂) = LeviCivita h₂ :=
    lcConn_scaleMetric c⁻¹ (inv_pos.mpr hc) h₂
  have hgrad := (gradientFun_contMDiffAt_one h₂ hf).mdifferentiableAt one_ne_zero
  rw [hmet, laplacian_pullbackCross _ ψ hf, hconn,
    laplacian_scaleMetric c⁻¹ (inv_pos.mpr hc) (LeviCivita h₂) h₂ hgrad, inv_inv]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] in
/-- **Distances under a scaled pullback.** If `ψ^* h₂ = λ² h₁` with `λ > 0`, then
`d_{h₂}(ψ x, ψ y) = λ d_{h₁}(x, y)`. -/
theorem riemannianEDistOf_apply_of_inner_eq (ψ : M ≃ₘ⟮I, I⟯ M) {c : ℝ} (hc : 0 < c)
    (h₁ h₂ : SmoothRiemannianMetric I M)
    (hψ : ∀ x (v w : TangentSpace I x),
      h₂.inner (ψ x) (mfderiv I I ψ x v) (mfderiv I I ψ x w) = c ^ 2 * h₁.inner x v w)
    (x y : M) :
    riemannianEDistOf (I := I) h₂ (ψ x) (ψ y) =
      ENNReal.ofReal c * riemannianEDistOf (I := I) h₁ x y := by
  have hmet : Diffeomorph.pullbackMetricCross h₂ ψ = scaleMetric (c ^ 2) (pow_pos hc 2) h₁ := by
    refine SmoothRiemannianMetric.ext_inner fun z v w => ?_
    rw [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner, hψ]
  rw [← riemannianEDistOf_pullbackMetricCross, hmet, edistOf_scale, Real.sqrt_sq hc.le]

/-! ### Heat-kernel transport -/

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- **Heat-kernel transport under a parabolic self-similarity.** Let `ψ` be a diffeomorphism with
`ψ^* g_{c r} = c g_r` for `s < r < t`, `c > 0`, and let `K` satisfy the heat-kernel contract on
`[s, t]` and on `[c s, c t]`. Then for continuous `φ`,
`∫ φ(ψ y) K(x,t;y,s) dg_s(y) = ∫ φ(z) K(ψ x, c t; z, c s) dg_{c s}(z)`.
The proof uses the contract's existence and uniqueness fields, not a transformation law. -/
theorem integral_timeKernel_comp_of_inner_eq (ψ : M ≃ₘ⟮I, I⟯ M) {c : ℝ} (hc : 0 < c) {s t : ℝ}
    (hst : s < t) (hKst : IsEvolvingHeatKernel g s t K)
    (hKc : IsEvolvingHeatKernel g (c * s) (c * t) K)
    (hψ : ∀ r ∈ Ioo s t, ∀ x (v w : TangentSpace I x),
      (g (c * r)).inner (ψ x) (mfderiv I I ψ x v) (mfderiv I I ψ x w) = c * (g r).inner x v w)
    {φ : M → ℝ} (hφ : Continuous φ) (x : M) :
    ∫ y, φ (ψ y) ∂timeKernel (sliceVolume g) K s t x =
      ∫ z, φ z ∂timeKernel (sliceVolume g) K (c * s) (c * t) (ψ x) := by
  have hcs : c * s < c * t := mul_lt_mul_of_pos_left hst hc
  set U := kernelEvolution g K (c * s) φ with hUdef
  have hU := hKc.solvesContinuousData (c * s) ⟨le_rfl, hcs⟩ φ hφ
  have hmaps : MapsTo (fun p : ℝ × M => (c * p.1, ψ p.2)) (Icc s t ×ˢ univ)
      (Icc (c * s) (c * t) ×ˢ univ) := fun p hp =>
    ⟨⟨mul_le_mul_of_nonneg_left hp.1.1 hc.le, mul_le_mul_of_nonneg_left hp.1.2 hc.le⟩, mem_univ _⟩
  have hmem {r : ℝ} (hr : r ∈ Ioo s t) : c * r ∈ Ioo (c * s) (c * t) :=
    ⟨mul_lt_mul_of_pos_left hr.1 hc, mul_lt_mul_of_pos_left hr.2 hc⟩
  have hu : IsHeatSolution g s t (φ ∘ ψ) (fun r y => U (c * r) (ψ y)) := {
    continuous := hU.continuous.comp ((continuous_const.mul continuous_fst).prodMk
      (ψ.continuous.comp continuous_snd)).continuousOn hmaps
    spatialC2 := fun r hr => (hU.spatialC2 (c * r) (hmem hr)).comp (ψ.contMDiff.of_le (by decide))
    equation := fun r hr y => by
      have h1 := hU.equation (c * r) (hmem hr) (ψ y)
      have h2 : HasDerivAt (fun r' : ℝ => c * r') c r := by
        simpa using (hasDerivAt_id r).const_mul c
      have h3 := h1.comp r h2
      have hlap : sliceLaplacian g (c * r) (U (c * r)) (ψ y) * c =
          sliceLaplacian g r (fun y => U (c * r) (ψ y)) y := by
        rw [mul_comm _ c]
        change c * laplacian (LeviCivita (g (c * r))) (g (c * r)) (U (c * r)) (ψ y) =
          laplacian (LeviCivita (g r)) (g r) (U (c * r) ∘ ψ) y
        exact (laplacian_comp_of_inner_eq ψ hc (g r) (g (c * r)) (hψ r hr) (f := U (c * r))
          ((hU.spatialC2 (c * r) (hmem hr)) (ψ y))).symm
      exact h3.congr_deriv hlap
    initial := fun y => hU.initial (ψ y) }
  have huniq := hKst.uniqueContinuousData s ⟨le_rfl, hst⟩ (φ ∘ ψ) (hφ.comp ψ.continuous) _ hu t
    ⟨hst.le, le_rfl⟩ x
  rw [integral_timeKernel_eq_integral_mul hKst le_rfl hst le_rfl,
    integral_timeKernel_eq_integral_mul hKc le_rfl hcs le_rfl]
  simp only [hUdef, kernelEvolution, hst.ne', hcs.ne', ↓reduceIte, comp_apply] at huniq
  exact huniq.symm

omit [NeZero (Module.finrank ℝ E)] in
/-- **Heat-kernel transport, measure form.** Under the hypotheses of
`integral_timeKernel_comp_of_inner_eq`, `(ψ)_* ν_{x,t;s} = ν_{ψ(x), c t; c s}`. Equality follows
from equal integrals of bounded continuous functions on the length-metric slice. -/
theorem map_timeKernel_of_inner_eq (ψ : M ≃ₘ⟮I, I⟯ M) {c : ℝ} (hc : 0 < c) {s t : ℝ}
    (hst : s < t) (hKst : IsEvolvingHeatKernel g s t K)
    (hKc : IsEvolvingHeatKernel g (c * s) (c * t) K)
    (hψ : ∀ r ∈ Ioo s t, ∀ x (v w : TangentSpace I x),
      (g (c * r)).inner (ψ x) (mfderiv I I ψ x v) (mfderiv I I ψ x w) = c * (g r).inner x v w)
    (x : M) :
    (timeKernel (sliceVolume g) K s t x).map ψ =
      timeKernel (sliceVolume g) K (c * s) (c * t) (ψ x) := by
  have hcs : c * s < c * t := mul_lt_mul_of_pos_left hst hc
  have := borelSpace_borelOf M
  have := isMarkovKernel_timeKernel_of_isEvolvingHeatKernel hKst le_rfl hst.le le_rfl
  have := isMarkovKernel_timeKernel_of_isEvolvingHeatKernel hKc le_rfl hcs.le le_rfl
  let e : M ≃ᵐ RiemannianSlice (g (c * s)) :=
    (RiemannianSlice.homeomorph (g (c * s))).toMeasurableEquiv
  apply MeasurableEquiv.map_measurableEquiv_injective e
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hfe : Continuous fun z : M => f (e z) :=
    f.continuous.comp (RiemannianSlice.homeomorph (g (c * s))).continuous
  rw [integral_map e.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map e.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map ψ.continuous.measurable.aemeasurable hfe.aestronglyMeasurable]
  exact integral_timeKernel_comp_of_inner_eq ψ hc hst hKst hKc hψ hfe x

variable (hJ : J.OrdConnected)
  (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior J))

/-- Relabelling a slice of `evolvingMetricFlowOfSuperRicciFlowOn` along an equal time is the
identity of `M`. -/
theorem evolvingMetricFlowOfSuperRicciFlowOn_sliceCongr {s t : J} (h : s = t) (x : M) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).sliceCongr h x = x := by
  subst h
  rfl

/-- **The kernel law of a parabolic self-similarity.** Let `ψ` be a diffeomorphism with
`ψ^* g_{c r} = c g_r`, `c > 0`, for `s < r < t` in `J`, where `c s, c t ∈ J`. Then
`(ψ)_* ν_{x,t;s} = ν_{ψ(x), c t; c s}` in the evolving metric flow over `J`. -/
theorem map_kernel_evolvingMetricFlowOfSuperRicciFlowOn_of_inner_eq (ψ : M ≃ₘ⟮I, I⟯ M) {c : ℝ}
    (hc : 0 < c) {s t s' t' : J} (hst : s < t) (hs' : (s' : ℝ) = c * s)
    (ht' : (t' : ℝ) = c * t)
    (hψ : ∀ r ∈ Ioo (s : ℝ) t, ∀ x (v w : TangentSpace I x),
      (g (c * r)).inner (ψ x) (mfderiv I I ψ x v) (mfderiv I I ψ x w) = c * (g r).inner x v w)
    (x : M) :
    ((evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).kernel s t hst.le x).map
        (β := (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).Slice s') ψ =
      (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).kernel s' t'
        (by rw [← Subtype.coe_le_coe, hs', ht']; exact mul_le_mul_of_nonneg_left hst.le hc.le)
        (ψ x) := by
  have hKc : IsEvolvingHeatKernel g (c * s) (c * t) K := by
    rw [← hs', ← ht']
    refine hK s' s'.2 t' t'.2 ?_
    rw [hs', ht']
    exact mul_le_mul_of_nonneg_left hst.le hc.le
  have h := map_timeKernel_of_inner_eq ψ hc hst (hK s s.2 t t.2 hst.le) hKc hψ x
  rw [← hs', ← ht'] at h
  exact h

end Bamler.SmoothFlow

end
