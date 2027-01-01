/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ShrinkingSolitonMetricSoliton
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingIntervalHeat
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import RicciFlow.Analysis.Heat.EvolvingKernelRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.ConjugateHeat
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity

/-!
# The potential of a compact gradient shrinking soliton

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.44
(p. 1158). The example is a journal addition with no arXiv environment.

Let `(M, g, f)` be a compact gradient shrinking soliton, `Ric + ∇²f = g/2`, normalized by
`∫ (4π)^{-n/2} e^{-f} dg = 1`, and let `g_t = |t| φ_t^* g`, `t < 0`, be its Ricci flow
(`shrinkerFlow`, with `φ_t = Φ_{-log|t|}` and `Φ` the flow of `∇f`). The journal states that the
metric flow of `g_t` is a metric soliton with potential
`dμ_t = (4π|t|)^{-n/2} e^{-f_t} dg_t`, `f_t = f ∘ φ_t`.

`ShrinkingSolitonMetricSoliton.lean` shows that exactly one conjugate heat flow is invariant under
the parabolic rescalings `ψ_λ = Φ_{2 log λ}` and that it makes the metric flow a metric soliton.
This file identifies that flow with the journal's explicit measures.

## Soliton identities

- `scalar_add_laplacian_eq`: the traced soliton equation `R + Δf = n/2`;
- `exists_scalar_add_normGradSq_sub_eq`: Hamilton's identity `R + |∇f|² - f = const`;
- along the flow (`gradientRicciSoliton_shrinkerFlow`): `Ric(g_t) + ∇²f_t = g_t/(2|t|)`, hence
  `R_{g_t} + Δ_{g_t} f_t = n/(2|t|)` (`scalar_add_laplacian_shrinkerPotentialFun`), and
  `∂_t f_t = |∇f_t|²_{g_t}` (`hasDerivAt_shrinkerPotentialFun`).

## The conjugate heat equation

`shrinkerDensity t x = (4π|t|)^{-n/2} e^{-f_t(x)}`. With `tr_{g_t}(∂_t g_t) = -2 R_{g_t}`
(`traceTimeDerivMetric_shrinkerFlow`, from the Ricci flow equation), the three identities above
give the conjugate heat equation `-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v` (journal (3.10))
classically on every slab `[c, d] ⊂ (-∞, 0)` (`isConjugateHeatOn_shrinkerDensity`). The
computation follows DifferentialGeometry's `canonicalConjugateHeatDensity_conjugateHeat`, which
assumes Hamilton's normalization `R + |∇f|² = f`; no normalization of `f` is used here.

## The measures

`withDensity_shrinkerDensity`: `v_t dg_t = (Φ_{log|t|})_* ((4π)^{-n/2} e^{-f} dg)`. This follows
from the volume of a scaled pullback metric. Hence:
- each `v_t dg_t` is a probability measure under the normalization `∫ (4π)^{-n/2} e^{-f} dg = 1`
  (an explicit hypothesis on `f`, always attainable by adding a constant to `f`:
  `exists_add_const_normalized`);
- `(ψ_λ)_* (v_t dg_t) = v_{λ² t} dg_{λ² t}`, by the group law of `Φ`.

## Main results

Assume the heat-kernel contract for `g_t` on every slab of `(-∞, 0)`, as in
`shrinkerFlow_exists_isMetricSoliton`.
- `shrinkerPotential`: the conjugate heat flow `μ_t = v_t dg_t` on the metric flow
  (`shrinkerPotential_apply`). The metric flow is the evolving metric flow over the interval
  `(-∞, 0)`, so this is the conjugate correspondence of journal Theorem 3.36 over intervals
  (`evolvingIntervalConjugateHeatFlowOfDensity`) applied to the classical solution `v`.
- `shrinkerPotential_eq_map`, `shrinkerPotential_neg_one`: `μ_t = (Φ_{log|t|})_* μ_{-1}`, and
  `μ_{-1}` is the model measure `(4π)^{-n/2} e^{-f} dg`.
- `isInvariant_shrinkerPotential`: it is invariant under the `ψ_λ`.
- `shrinkerFlow_isMetricSoliton_shrinkerPotential`: **journal Example 3.44 with the explicit
  potential.** `(𝒳, μ)` is a metric soliton, and `μ` is the only `ψ_λ`-invariant conjugate heat
  flow.
- `eq_shrinkerDensity_of_isInvariant`: every invariant conjugate heat flow is
  `(4π|t|)^{-n/2} e^{-f_t} dg_t`.
- `shrinkerFlow_exists_isMetricSoliton_of_slabs`: the same, assuming only heat-kernel existence on
  each compact slab of `(-∞, 0)`; the kernels are glued by
  `exists_isEvolvingHeatKernel_of_ordConnected`.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `sliceLaplacian_shrinkerDensity`,
`hasDerivAt_shrinkerDensity` from `canonicalConjugateHeatDensity_conjugateHeat` in
`Geometry/Flow/RicciFlow/Soliton/ConjugateHeat.lean`. Changes: the canonical flow of a shrinking
soliton is parametrised by `t < 0` (`τ = -t`); the normalisation `R + |∇f|² = f` is not assumed; the
computation is split into two lemmas (the Laplacian of the density, and its time derivative), stated
with `sliceLaplacian` in place of `ΔG`.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn metricScalarAt)
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry (gradientRicciSoliton gradientRicciSoliton_trace
  gradientRicciSoliton_hamilton_constant gradientRicciSoliton_add_const)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {K : KernelFunction M}

attribute [local instance] borelOf

/-! ### Soliton identities -/

section Identities

variable (g₀ : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hsol : gradientRicciSoliton (I := I) g₀ f 1)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
/-- The Laplacian of a smooth function is DifferentialGeometry's `ΔG`. -/
private theorem laplacian_eq_ΔG (G : SmoothRiemannianMetric I M) (F : C^∞⟮I, M; ℝ⟯) (x : M) :
    laplacian (LeviCivita G) G F x = ΔG (I := I) G F x :=
  laplacian_levi_eq G F.contMDiff x

include hsol in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
/-- **The traced soliton equation** `R + Δf = n/2` of a gradient shrinking soliton
`Ric + ∇²f = g/2` (journal Example 3.44). -/
theorem scalar_add_laplacian_eq (x : M) :
    metricScalarAt g₀ x + laplacian (LeviCivita g₀) g₀ f x = (Module.finrank ℝ E : ℝ) / 2 := by
  rw [laplacian_eq_ΔG, gradientRicciSoliton_trace hsol x, mul_one]

include hsol in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
/-- **Hamilton's identity** `R + |∇f|² - f = const` of a gradient shrinking soliton
`Ric + ∇²f = g/2` (journal Example 3.44). -/
theorem exists_scalar_add_normGradSq_sub_eq :
    ∃ C : ℝ, ∀ x : M, metricScalarAt g₀ x + normGradSqFun (I := I) g₀ f x - f x = C := by
  obtain ⟨C, hC⟩ := gradientRicciSoliton_hamilton_constant hsol
  exact ⟨C, fun x => by simpa only [normGradSqFun_def, one_mul] using hC x⟩

/-- The potential `f_t = f ∘ φ_t`, `φ_t = Φ_{-log|t|}`, of the soliton flow at time `t < 0`. It
is DifferentialGeometry's canonical potential at time `t + 1`. -/
def shrinkerPotentialFun (t : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  canonicalPotential (I := I) g₀ f 1 (RiemannianMetricComplete.of_compact g₀) hsol (t + 1)

omit [NeZero (Module.finrank ℝ E)] in
/-- `f_t = f ∘ Φ_{-log|t|}`. -/
theorem shrinkerPotentialFun_apply (t : ℝ) (x : M) :
    shrinkerPotentialFun g₀ f hsol t x = f (potentialFlow g₀ f hsol (-Real.log (-t)) x) := by
  change f (canonicalFlowDiffeomorph (I := I) g₀ f 1 (RiemannianMetricComplete.of_compact g₀)
    hsol (canonicalFlowParameter 1 (t + 1)) x) = _
  rw [canonicalFlowParameter_one_add_one]

omit [NeZero (Module.finrank ℝ E)] in
/-- At `t < 0` the soliton flow is DifferentialGeometry's canonical metric at time `t + 1`. -/
theorem shrinkerFlow_eq_canonicalMetric {t : ℝ} (ht : t < 0) :
    shrinkerFlow g₀ f hsol t = canonicalMetric (I := I) g₀ f 1
      (RiemannianMetricComplete.of_compact g₀) hsol (mem_canonicalTimeDomain_one ht) :=
  canonicalMetricFamily_eq _ _ _ _ _ _

omit [NeZero (Module.finrank ℝ E)] in
/-- **The soliton equation along the flow**: `Ric(g_t) + ∇²f_t = g_t/(2|t|)` for `t < 0`. -/
theorem gradientRicciSoliton_shrinkerFlow {t : ℝ} (ht : t < 0) :
    gradientRicciSoliton (I := I) (shrinkerFlow g₀ f hsol t) (shrinkerPotentialFun g₀ f hsol t)
      (1 / -t) := by
  have h := canonicalMetric_gradientRicciSoliton (I := I) g₀ f 1
    (RiemannianMetricComplete.of_compact g₀) hsol (mem_canonicalTimeDomain_one ht)
  rw [← shrinkerFlow_eq_canonicalMetric g₀ f hsol ht,
    show (1 : ℝ) / (1 - 1 * (t + 1)) = 1 / -t by ring] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
/-- **The traced soliton equation along the flow**: `R_{g_t} + Δ_{g_t} f_t = n/(2|t|)`. -/
theorem scalar_add_laplacian_shrinkerPotentialFun {t : ℝ} (ht : t < 0) (x : M) :
    metricScalarAt (shrinkerFlow g₀ f hsol t) x +
        laplacian (LeviCivita (shrinkerFlow g₀ f hsol t)) (shrinkerFlow g₀ f hsol t)
          (shrinkerPotentialFun g₀ f hsol t) x =
      (Module.finrank ℝ E : ℝ) / (2 * -t) := by
  rw [laplacian_eq_ΔG, gradientRicciSoliton_trace (gradientRicciSoliton_shrinkerFlow g₀ f hsol ht)]
  have : -t ≠ 0 := (neg_pos.mpr ht).ne'
  field_simp

omit [NeZero (Module.finrank ℝ E)] in
/-- **The potential evolves by** `∂_t f_t = |∇f_t|²_{g_t}` at `t < 0`. -/
theorem hasDerivAt_shrinkerPotentialFun {t : ℝ} (ht : t < 0) (x : M) :
    HasDerivAt (fun r => shrinkerPotentialFun g₀ f hsol r x)
      (normGradSqFun (I := I) (shrinkerFlow g₀ f hsol t) (shrinkerPotentialFun g₀ f hsol t) x)
      t := by
  have h := canonicalPotential_evolution_slice (I := I) g₀ f 1
    (RiemannianMetricComplete.of_compact g₀) hsol (mem_canonicalTimeDomain_one ht) x
  rw [← shrinkerFlow_eq_canonicalMetric g₀ f hsol ht] at h
  exact HasDerivAt.comp_add_const t 1 h

omit [NeZero (Module.finrank ℝ E)] in
/-- **The volume form evolves by the scalar curvature**: `tr_{g_t}(∂_t g_t) = -2 R_{g_t}` along
the soliton flow, from the Ricci flow equation. -/
theorem traceTimeDerivMetric_shrinkerFlow {t : ℝ} (ht : t < 0) (x : M) :
    traceTimeDerivMetric I (shrinkerFlow g₀ f hsol) t x =
      -2 * metricScalarAt (shrinkerFlow g₀ f hsol t) x :=
  DifferentialGeometry.PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow _
    (fun y v w => HasDerivAt.comp_add_const t 1 (canonicalMetricFamily_ricciFlow (I := I) g₀ f 1
      (RiemannianMetricComplete.of_compact g₀) hsol (mem_canonicalTimeDomain_one ht) y v w)) x

end Identities

/-! ### The soliton density and the conjugate heat equation -/

section Density

variable (g₀ : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hsol : gradientRicciSoliton (I := I) g₀ f 1)

/-- **The soliton density** of journal Example 3.44: `(4π|t|)^{-n/2} e^{-f_t}` with
`f_t = f ∘ Φ_{-log|t|}`, for `t < 0`. -/
def shrinkerDensity (t : ℝ) (x : M) : ℝ :=
  (4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-f (potentialFlow g₀ f hsol (-Real.log (-t)) x))

omit [NeZero (Module.finrank ℝ E)] in
/-- The soliton density through the potential `f_t`. -/
theorem shrinkerDensity_eq (t : ℝ) (x : M) :
    shrinkerDensity g₀ f hsol t x = (4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-shrinkerPotentialFun g₀ f hsol t x) := by
  rw [shrinkerPotentialFun_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- The soliton density is positive at times `t < 0`. -/
theorem shrinkerDensity_pos {t : ℝ} (ht : t < 0) (x : M) : 0 < shrinkerDensity g₀ f hsol t x :=
  mul_pos (Real.rpow_pos_of_pos (by have := neg_pos.mpr ht; positivity) _) (Real.exp_pos _)

omit [NeZero (Module.finrank ℝ E)] in
/-- The slices of the soliton density are smooth. -/
theorem contMDiff_shrinkerDensity (t : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (shrinkerDensity g₀ f hsol t) :=
  contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp
    (f.contMDiff.comp (potentialFlow g₀ f hsol _).contMDiff).neg)

omit [NeZero (Module.finrank ℝ E)] in
/-- The soliton density is jointly smooth on `(-∞, 0) × M`. -/
theorem contMDiffOn_shrinkerDensity :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => shrinkerDensity g₀ f hsol q.1 q.2) (Iio 0 ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun r : ℝ => (4 * Real.pi * -r) ^ (-(Module.finrank ℝ E : ℝ) / 2))
      (Iio 0) := by
    intro r hr
    have hr0 : 0 < 4 * Real.pi * -r := by have := neg_pos.mpr (show r < 0 from hr); positivity
    exact ((contDiff_const.mul contDiff_neg).contDiffAt.rpow_const_of_ne
      hr0.ne').contDiffWithinAt
  have h1' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (4 * Real.pi * -q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2))
      (Iio 0 ×ˢ univ) :=
    h1.contMDiffOn.comp contMDiff_fst.contMDiffOn fun q hq => hq.1
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => Real.exp (-f (potentialFlow g₀ f hsol (-Real.log (-q.1)) q.2)))
      (Iio 0 ×ˢ univ) :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn
      (f.contMDiff.comp_contMDiffOn (contMDiffOn_potentialFlow_neg_log g₀ f hsol)).neg
  exact h1'.mul h2

omit [NeZero (Module.finrank ℝ E)] in
/-- **The Laplacian of the soliton density**: `Δ_{g_t} v_t = v_t (|∇f_t|² - Δ_{g_t} f_t)`. -/
theorem sliceLaplacian_shrinkerDensity (t : ℝ) (x : M) :
    sliceLaplacian (shrinkerFlow g₀ f hsol) t (shrinkerDensity g₀ f hsol t) x =
      shrinkerDensity g₀ f hsol t x *
        (normGradSqFun (I := I) (shrinkerFlow g₀ f hsol t) (shrinkerPotentialFun g₀ f hsol t) x -
          laplacian (LeviCivita (shrinkerFlow g₀ f hsol t)) (shrinkerFlow g₀ f hsol t)
            (shrinkerPotentialFun g₀ f hsol t) x) := by
  set G := shrinkerFlow g₀ f hsol t
  set F := shrinkerPotentialFun g₀ f hsol t
  set c : ℝ := (4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let expF : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y : M => Real.exp (-F y), Real.contDiff_exp.contMDiff.comp F.contMDiff.neg⟩
  have hfun : shrinkerDensity g₀ f hsol t = c • (expF : M → ℝ) := by
    funext y
    rw [shrinkerDensity_eq]
    rfl
  have hgradExp : MDiffAt (T% fun y : M => gradientFun (I := I) G expF y) x :=
    (gradFun_contMDiff_total_section (I := I) G expF.contMDiff x).mdifferentiableAt (by simp)
  have hconst := laplacian_const_smul (I := I) (LeviCivita (I := I) G) G c
    (f := (expF : M → ℝ)) (x := x) (fun y => (expF.contMDiff y).mdifferentiableAt (by simp))
    hgradExp
  let phi : ℝ → ℝ := fun z => Real.exp (-z)
  have hphi : Differentiable ℝ phi :=
    Real.differentiable_exp.comp (differentiable_neg : Differentiable ℝ fun z : ℝ => -z)
  have hd1 : deriv phi = fun z : ℝ => -Real.exp (-z) := by
    funext z
    exact (((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv phi) = fun z : ℝ => Real.exp (-z) := by
    rw [hd1]
    funext z
    exact (((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).neg.congr_deriv
      (by ring)).deriv
  have hphi' : DifferentiableAt ℝ (deriv phi) (F x) := by
    rw [hd1]
    fun_prop
  have hgradF : MDiffAt (T% fun y : M => gradientFun (I := I) G F y) x :=
    (gradFun_contMDiff_total_section (I := I) G F.contMDiff x).mdifferentiableAt (by simp)
  have hcomp := laplacian_comp (I := I) (LeviCivita (I := I) G) G (φ := phi)
    (f := (F : M → ℝ)) (x := x) hphi hphi' (fun y => (F.contMDiff y).mdifferentiableAt (by simp))
    hgradF
  rw [hd2, hd1] at hcomp
  change laplacian (LeviCivita G) G (shrinkerDensity g₀ f hsol t) x = _
  rw [hfun, hconst]
  change c * laplacian (LeviCivita G) G (fun y : M => phi (F y)) x =
    c * phi (F x) * (normGradSqFun (I := I) G F x - laplacian (LeviCivita G) G F x)
  rw [hcomp, normGradSqFun_def, gradient_eq_gradFun]
  ring

omit [NeZero (Module.finrank ℝ E)] in
/-- **The soliton density solves the conjugate heat equation pointwise**:
`∂_t v = -Δ_{g_t} v + R_{g_t} v` at `t < 0`. It combines `∂_t f_t = |∇f_t|²`,
`R + Δ_{g_t} f_t = n/(2|t|)` and the Laplacian of `e^{-f_t}`. -/
theorem hasDerivAt_shrinkerDensity {t : ℝ} (ht : t < 0) (x : M) :
    HasDerivAt (fun r => shrinkerDensity g₀ f hsol r x)
      (-sliceLaplacian (shrinkerFlow g₀ f hsol) t (shrinkerDensity g₀ f hsol t) x +
        metricScalarAt (shrinkerFlow g₀ f hsol t) x * shrinkerDensity g₀ f hsol t x) t := by
  have hτ : 0 < -t := neg_pos.mpr ht
  have hbase : 0 < 4 * Real.pi * -t := by positivity
  have hA : HasDerivAt (fun r : ℝ => (4 * Real.pi * -r) ^ (-(Module.finrank ℝ E : ℝ) / 2))
      ((Module.finrank ℝ E : ℝ) / (2 * -t) *
        (4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) t := by
    have hraw := ((hasDerivAt_neg t).const_mul (4 * Real.pi)).rpow_const
      (p := -(Module.finrank ℝ E : ℝ) / 2) (Or.inl hbase.ne')
    refine hraw.congr_deriv ?_
    rw [Real.rpow_sub_one hbase.ne']
    field_simp
  have hExp : HasDerivAt (fun r => Real.exp (-shrinkerPotentialFun g₀ f hsol r x))
      (Real.exp (-shrinkerPotentialFun g₀ f hsol t x) *
        -normGradSqFun (I := I) (shrinkerFlow g₀ f hsol t) (shrinkerPotentialFun g₀ f hsol t) x)
      t :=
    (hasDerivAt_shrinkerPotentialFun g₀ f hsol ht x).neg.exp
  have htime := (hA.mul hExp).congr_of_eventuallyEq
    (Eventually.of_forall fun r => shrinkerDensity_eq g₀ f hsol r x)
  refine htime.congr_deriv ?_
  rw [sliceLaplacian_shrinkerDensity, shrinkerDensity_eq,
    ← scalar_add_laplacian_shrinkerPotentialFun g₀ f hsol ht x]
  ring

omit [NeZero (Module.finrank ℝ E)] in
/-- **The soliton density solves the conjugate heat equation** (journal (3.10))
`-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v` classically on every slab `[c, d] ⊂ (-∞, 0)`. -/
theorem isConjugateHeatOn_shrinkerDensity {c d : ℝ} (hd : d < 0) :
    IsConjugateHeatOn (shrinkerFlow g₀ f hsol) c d (shrinkerDensity g₀ f hsol) where
  jointSmooth := (contMDiffOn_shrinkerDensity g₀ f hsol).mono
    (prod_mono (fun _ hr => hr.2.trans hd) subset_rfl)
  jointCont := (contMDiffOn_shrinkerDensity g₀ f hsol).continuousOn.mono
    (prod_mono (fun _ hr => hr.2.trans_lt hd) subset_rfl)
  sliceSmooth t _ := contMDiff_shrinkerDensity g₀ f hsol t
  equation t ht x := by
    rw [traceTimeDerivMetric_shrinkerFlow g₀ f hsol (ht.2.trans hd)]
    exact (hasDerivAt_shrinkerDensity g₀ f hsol (ht.2.trans hd) x).congr_deriv (by ring)

end Density

/-! ### The soliton measures -/

section Measures

variable (g₀ : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hsol : gradientRicciSoliton (I := I) g₀ f 1)

/-- **The model measure** `(4π)^{-n/2} e^{-f} dg` of a gradient shrinking soliton. -/
def shrinkerModel : Measure M :=
  (riemannianVolumeMeasure I M g₀).withDensity fun x =>
    ENNReal.ofReal ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- Under the normalization `∫ (4π)^{-n/2} e^{-f} dg = 1` the model measure is a probability
measure. -/
theorem isProbabilityMeasure_shrinkerModel
    (hnorm : ∫ x, (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
      ∂riemannianVolumeMeasure I M g₀ = 1) :
    IsProbabilityMeasure (shrinkerModel g₀ f) := by
  have := borelSpace_borelOf M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g₀
  have hcont : Continuous fun x : M =>
      (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x) :=
    continuous_const.mul (Real.continuous_exp.comp f.contMDiff.continuous.neg)
  constructor
  rw [shrinkerModel, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun x => by positivity), hnorm, ENNReal.ofReal_one]

include hsol in
omit [NeZero (Module.finrank ℝ E)] in
/-- **The normalization is attainable.** Adding a constant to the potential keeps the soliton
equation, and a suitable constant gives `∫ (4π)^{-n/2} e^{-(f + a)} dg = 1`. The normalization
hypothesis below is thus a choice of the additive constant in `f`. -/
theorem exists_add_const_normalized :
    ∃ a : ℝ, gradientRicciSoliton (I := I) g₀ (f + ContMDiffMap.const a) 1 ∧
      ∫ x, (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(f + ContMDiffMap.const a : C^∞⟮I, M; ℝ⟯) x)
        ∂riemannianVolumeMeasure I M g₀ = 1 := by
  have := borelSpace_borelOf M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g₀
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g₀
  set Z := ∫ x, (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
    ∂riemannianVolumeMeasure I M g₀ with hZ
  have hpos (x : M) : 0 < (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hcont : Continuous fun x : M =>
      (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x) :=
    continuous_const.mul (Real.continuous_exp.comp f.contMDiff.continuous.neg)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hZpos : 0 < Z := hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (.of_compactSpace _) (fun x => (hpos x).le) (hpos x₀).ne'
  refine ⟨Real.log Z, gradientRicciSoliton_add_const hsol _, ?_⟩
  have h (x : M) : (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(f + ContMDiffMap.const (Real.log Z) : C^∞⟮I, M; ℝ⟯) x) =
      Z⁻¹ * ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)) := by
    change _ * Real.exp (-(f x + Real.log Z)) = _
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZpos]
    ring
  simp_rw [h]
  rw [integral_const_mul, ← hZ, inv_mul_cancel₀ hZpos.ne']

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- `√τ^n (4πτ)^{-n/2} = (4π)^{-n/2}` for `τ > 0`. -/
private theorem sqrt_pow_mul_rpow_eq (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Real.sqrt τ ^ n * (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) = (4 * Real.pi) ^ (-(n : ℝ) / 2) := by
  have hsqrt : Real.sqrt τ ^ n = τ ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hτ.le]
    congr 1
    ring
  rw [hsqrt, Real.mul_rpow (by positivity) hτ.le, mul_left_comm, ← Real.rpow_add hτ,
    show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]

omit [NeZero (Module.finrank ℝ E)] in
/-- **The soliton measures are pushforwards of the model measure**:
`(4π|t|)^{-n/2} e^{-f_t} dg_t = (Φ_{log|t|})_* ((4π)^{-n/2} e^{-f} dg)` for `t < 0`. -/
theorem withDensity_shrinkerDensity {t : ℝ} (ht : t < 0) :
    (sliceVolume (shrinkerFlow g₀ f hsol) t).withDensity
        (fun x => ENNReal.ofReal (shrinkerDensity g₀ f hsol t x)) =
      (shrinkerModel g₀ f).map (potentialFlow g₀ f hsol (Real.log (-t))) := by
  have := borelSpace_borelOf M
  have hτ : 0 < -t := neg_pos.mpr ht
  set Φ := potentialFlow g₀ f hsol (-Real.log (-t)) with hΦ
  have hmet : shrinkerFlow g₀ f hsol t = Diffeomorph.pullbackMetric (scaleMetric (-t) hτ g₀) Φ :=
    SmoothRiemannianMetric.ext_inner fun x v w => by
      rw [Diffeomorph.pullbackMetric_inner, scaleMetric_inner, shrinkerFlow_inner g₀ f hsol ht]
  have hρ : Measurable fun x => ENNReal.ofReal (shrinkerDensity g₀ f hsol t x) :=
    ENNReal.measurable_ofReal.comp (contMDiff_shrinkerDensity g₀ f hsol t).continuous.measurable
  have hsymm : ((Φ.symm : M ≃ₘ⟮I, I⟯ M) : M → M) = potentialFlow g₀ f hsol (Real.log (-t)) := by
    funext y
    simp only [hΦ, potentialFlow, canonicalFlowDiffeomorph_symm_apply,
      canonicalFlowDiffeomorph_apply, neg_neg]
  have hdens : (ENNReal.ofReal (Real.sqrt (-t)) ^ Module.finrank ℝ E •
      fun y => ENNReal.ofReal (shrinkerDensity g₀ f hsol t (Φ.symm y))) = fun y =>
      ENNReal.ofReal ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f y)) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _)]
    congr 1
    change Real.sqrt (-t) ^ Module.finrank ℝ E *
      ((4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f (Φ (Φ.symm y)))) = _
    rw [Diffeomorph.apply_symm_apply, ← mul_assoc, sqrt_pow_mul_rpow_eq _ hτ]
  have hρΦ : Measurable fun y => ENNReal.ofReal (shrinkerDensity g₀ f hsol t (Φ.symm y)) :=
    hρ.comp Φ.symm.continuous.measurable
  change (riemannianVolumeMeasure I M (shrinkerFlow g₀ f hsol t)).withDensity _ = _
  rw [hmet, riemannianVolumeMeasure_pullback_withDensity _ Φ _ hρ, volume_scaleMetric,
    withDensity_smul_measure, ← withDensity_smul _ hρΦ, hdens, hsymm]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- Under the normalization `∫ (4π)^{-n/2} e^{-f} dg = 1`, `(4π|t|)^{-n/2} e^{-f_t} dg_t` is a
probability measure for every `t < 0`. -/
theorem isProbabilityMeasure_withDensity_shrinkerDensity
    (hnorm : ∫ x, (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
      ∂riemannianVolumeMeasure I M g₀ = 1) {t : ℝ} (ht : t < 0) :
    IsProbabilityMeasure ((sliceVolume (shrinkerFlow g₀ f hsol) t).withDensity
      fun x => ENNReal.ofReal (shrinkerDensity g₀ f hsol t x)) := by
  rw [withDensity_shrinkerDensity g₀ f hsol ht]
  have := isProbabilityMeasure_shrinkerModel g₀ f hnorm
  infer_instance

omit [NeZero (Module.finrank ℝ E)] in
/-- **Self-similarity of the soliton measures**: `(ψ_λ)_* (v_t dg_t) = v_{λ² t} dg_{λ² t}` with
`ψ_λ = Φ_{2 log λ}`, for `λ > 0` and `t < 0`. -/
theorem map_shrinkerPsi_withDensity_shrinkerDensity {c : ℝ≥0} (hc0 : 0 < c) {t : ℝ}
    (ht : t < 0) :
    ((sliceVolume (shrinkerFlow g₀ f hsol) t).withDensity
        (fun x => ENNReal.ofReal (shrinkerDensity g₀ f hsol t x))).map (shrinkerPsi g₀ f hsol c) =
      (sliceVolume (shrinkerFlow g₀ f hsol) ((c : ℝ) ^ 2 * t)).withDensity
        (fun x => ENNReal.ofReal (shrinkerDensity g₀ f hsol ((c : ℝ) ^ 2 * t) x)) := by
  have := borelSpace_borelOf M
  have hc : (0 : ℝ) < c := hc0
  have hct : (c : ℝ) ^ 2 * t < 0 := mul_neg_of_pos_of_neg (pow_pos hc 2) ht
  rw [withDensity_shrinkerDensity g₀ f hsol ht, withDensity_shrinkerDensity g₀ f hsol hct,
    Measure.map_map (shrinkerPsi g₀ f hsol c).continuous.measurable
      (potentialFlow g₀ f hsol _).continuous.measurable]
  congr 1
  funext x
  simp only [comp_apply, shrinkerPsi]
  rw [potentialFlow_apply_apply, show -((c : ℝ) ^ 2 * t) = (c : ℝ) ^ 2 * -t by ring,
    Real.log_mul (pow_pos hc 2).ne' (neg_pos.mpr ht).ne', Real.log_pow]
  push_cast
  ring_nf

end Measures

/-! ### The soliton potential -/

section Potential

variable {g₀ : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
  {hsol : gradientRicciSoliton (I := I) g₀ f 1}
  (hK : ∀ s ∈ Iio (0 : ℝ), ∀ t ∈ Iio (0 : ℝ), s < t →
    IsEvolvingHeatKernel (shrinkerFlow g₀ f hsol) s t K)
  (hnorm : ∫ x, (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
    ∂riemannianVolumeMeasure I M g₀ = 1)

/-- **The soliton potential** of journal Example 3.44: the conjugate heat flow
`dμ_t = (4π|t|)^{-n/2} e^{-f_t} dg_t` on the metric flow of the soliton, for `f` normalized by
`∫ (4π)^{-n/2} e^{-f} dg = 1`. It is a conjugate heat flow by the conjugate correspondence of
journal Theorem 3.36 over intervals (`evolvingIntervalConjugateHeatFlowOfDensity`): the density
solves the conjugate heat equation classically (`isConjugateHeatOn_shrinkerDensity`). -/
def shrinkerPotential : (shrinkerMetricFlow hK).ConjugateHeatFlow :=
  evolvingIntervalConjugateHeatFlowOfDensity _ _ _ _
    (fun t => ⟨(sliceVolume (shrinkerFlow g₀ f hsol) t).withDensity
        fun x => ENNReal.ofReal (shrinkerDensity g₀ f hsol t x),
      isProbabilityMeasure_withDensity_shrinkerDensity g₀ f hsol hnorm t.2⟩)
    (shrinkerDensity g₀ f hsol) (fun _ ht x => (shrinkerDensity_pos g₀ f hsol ht x).le)
    (fun _ => rfl) fun _ _ _ ht _ => isConjugateHeatOn_shrinkerDensity g₀ f hsol ht

/-- The measures of `shrinkerPotential` are `(4π|t|)^{-n/2} e^{-f_t} dg_t`. -/
theorem shrinkerPotential_apply (t : Iio (0 : ℝ)) :
    evolvingIntervalConjugateMeasure (shrinkerPotential hK hnorm) t =
      (sliceVolume (shrinkerFlow g₀ f hsol) t).withDensity fun x =>
        ENNReal.ofReal ((4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-f (potentialFlow g₀ f hsol (-Real.log (-t)) x))) :=
  rfl

/-- The measures of `shrinkerPotential` are the pushforwards
`(Φ_{log|t|})_* ((4π)^{-n/2} e^{-f} dg)` of the model measure. -/
theorem shrinkerPotential_eq_map (t : Iio (0 : ℝ)) :
    evolvingIntervalConjugateMeasure (shrinkerPotential hK hnorm) t =
      (shrinkerModel g₀ f).map (potentialFlow g₀ f hsol (Real.log (-t))) :=
  withDensity_shrinkerDensity g₀ f hsol t.2

/-- At time `-1` the soliton potential is the model measure `(4π)^{-n/2} e^{-f} dg`. -/
theorem shrinkerPotential_neg_one :
    evolvingIntervalConjugateMeasure (shrinkerPotential hK hnorm) ⟨-1, by norm_num⟩ =
      shrinkerModel g₀ f := by
  have h0 : ((potentialFlow g₀ f hsol 0 : M ≃ₘ⟮I, I⟯ M) : M → M) = id := by
    rw [potentialFlow, canonicalFlowDiffeomorph_zero]
    rfl
  rw [shrinkerPotential_eq_map]
  change Measure.map (potentialFlow g₀ f hsol (Real.log (-(-1)))) _ = _
  rw [neg_neg, Real.log_one, h0, Measure.map_id]

/-- **The soliton potential is self-similar**: `(ψ_λ)_* μ_t = μ_{λ² t}`. -/
theorem isInvariant_shrinkerPotential :
    (shrinkerSelfSimilarMaps hK).IsInvariant (shrinkerPotential hK hnorm) := by
  intro c hc0 _ t
  exact map_shrinkerPsi_withDensity_shrinkerDensity g₀ f hsol hc0 t.2

/-- **Journal Example 3.44 with the explicit potential, CONDITIONAL ONLY on the heat-kernel
contract.** Let `(M, g, f)` be a compact gradient shrinking soliton, `Ric + ∇²f = g/2`, on a
connected boundaryless manifold, normalized by `∫ (4π)^{-n/2} e^{-f} dg = 1`, and
`g_t = |t| φ_t^* g`, `t < 0`, its Ricci flow. Assume the heat-kernel contract for `g_t` on every
slab of `(-∞, 0)`. Then `dμ_t = (4π|t|)^{-n/2} e^{-f_t} dg_t`, `f_t = f ∘ φ_t`, is a conjugate
heat flow on the metric flow of `g_t`, `(𝒳, μ)` is a metric soliton, and `μ` is the only
conjugate heat flow invariant under the parabolic rescalings `ψ_λ`. -/
theorem shrinkerFlow_isMetricSoliton_shrinkerPotential :
    MetricFlow.IsMetricSoliton (shrinkerMetricFlow hK) (shrinkerPotential hK hnorm) ∧
      (shrinkerSelfSimilarMaps hK).IsInvariant (shrinkerPotential hK hnorm) ∧
      ∀ ν : (shrinkerMetricFlow hK).ConjugateHeatFlow,
        (shrinkerSelfSimilarMaps hK).IsInvariant ν → ν = shrinkerPotential hK hnorm := by
  obtain ⟨μ, -, -, huniq⟩ := shrinkerFlow_exists_isMetricSoliton hK
  have hinv := isInvariant_shrinkerPotential hK hnorm
  refine ⟨shrinkerFlow_isMetricSoliton_of_isInvariant hK hinv, hinv, fun ν hν => ?_⟩
  rw [huniq ν hν, huniq _ hinv]

include hnorm in
/-- **The potential of journal Example 3.44 is explicit.** Every conjugate heat flow on the metric
flow of a normalized compact gradient shrinking soliton that is invariant under the `ψ_λ` (in
particular the soliton potential of `shrinkerFlow_exists_isMetricSoliton`) is
`dμ_t = (4π|t|)^{-n/2} e^{-f_t} dg_t`. -/
theorem eq_shrinkerDensity_of_isInvariant {μ : (shrinkerMetricFlow hK).ConjugateHeatFlow}
    (hμ : (shrinkerSelfSimilarMaps hK).IsInvariant μ) (t : Iio (0 : ℝ)) :
    evolvingIntervalConjugateMeasure μ t =
      (sliceVolume (shrinkerFlow g₀ f hsol) t).withDensity fun x =>
        ENNReal.ofReal ((4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-f (potentialFlow g₀ f hsol (-Real.log (-t)) x))) := by
  rw [(shrinkerFlow_isMetricSoliton_shrinkerPotential hK hnorm).2.2 μ hμ]
  rfl

include hnorm in
/-- **Journal Example 3.44 with the explicit potential, from heat-kernel existence on slabs.** Let
`(M, g, f)` be a compact gradient shrinking soliton normalized by `∫ (4π)^{-n/2} e^{-f} dg = 1`,
and assume only that its Ricci flow `g_t` has a heat kernel on each compact slab
`[c, d] ⊂ (-∞, 0)`, `c < d` (`CompactEvolvingHeatKernelConclusion`). Then one kernel `K` satisfies
the contract on all slabs (`exists_isEvolvingHeatKernel_of_ordConnected`), and on the resulting
metric flow `dμ_t = (4π|t|)^{-n/2} e^{-f_t} dg_t` is a soliton potential, the only conjugate heat
flow invariant under the `ψ_λ`.

The stronger form is `shrinkerFlow_exists_isMetricSoliton_of_heatKernels`
(`ShrinkingSolitonLocallySmooth.lean`), with the same conclusion. Its hypothesis asks for a heat
kernel only on slabs on which `g_t` is locally smoothly extendible (`MetricFamilyLocallySmoothOn`),
so it follows from `hex`. Given the local smoothness proved there
(`metricFamilyLocallySmoothOn_shrinkerFlow`), the two hypotheses are equivalent. That form is the
one the compact evolving heat-kernel theorem `exists_unique_evolving_heat_kernel` discharges. -/
theorem shrinkerFlow_exists_isMetricSoliton_of_slabs
    (hex : ∀ c ∈ Iio (0 : ℝ), ∀ d ∈ Iio (0 : ℝ), c < d →
      CompactEvolvingHeatKernelConclusion (shrinkerFlow g₀ f hsol) c d) :
    ∃ (K : KernelFunction M) (hK : ∀ s ∈ Iio (0 : ℝ), ∀ t ∈ Iio (0 : ℝ), s < t →
        IsEvolvingHeatKernel (shrinkerFlow g₀ f hsol) s t K),
      MetricFlow.IsMetricSoliton (shrinkerMetricFlow hK) (shrinkerPotential hK hnorm) ∧
        (shrinkerSelfSimilarMaps hK).IsInvariant (shrinkerPotential hK hnorm) ∧
        ∀ ν : (shrinkerMetricFlow hK).ConjugateHeatFlow,
          (shrinkerSelfSimilarMaps hK).IsInvariant ν → ν = shrinkerPotential hK hnorm := by
  have hex' : ∀ c ∈ Iio (0 : ℝ), ∀ d ∈ Iio (0 : ℝ), c ≤ d →
      ∃ K : KernelFunction M, IsEvolvingHeatKernel (shrinkerFlow g₀ f hsol) c d K := by
    intro c hc d hd hcd
    have hd0 : d < 0 := hd
    have hd2 : d / 2 < 0 := by linarith
    have hcd2 : c < d / 2 := by linarith
    obtain ⟨K, hK⟩ := compactEvolvingHeatKernelConclusion_iff.mp (hex c hc (d / 2) hd2 hcd2)
    exact ⟨K, hK.mono (metricFamilySmoothOn_shrinkerFlow g₀ f hsol hcd2.le hd2) le_rfl
      (by linarith)⟩
  obtain ⟨K, hK⟩ := exists_isEvolvingHeatKernel_of_ordConnected ordConnected_Iio
    (fun _ _ _ hd hcd => metricFamilySmoothOn_shrinkerFlow g₀ f hsol hcd hd) hex'
  exact ⟨K, fun s hs t ht hst => hK s hs t ht hst.le,
    shrinkerFlow_isMetricSoliton_shrinkerPotential _ hnorm⟩

end Potential

end Bamler.SmoothFlow

end
