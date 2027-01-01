/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.AnalyticSeminormDistance
import DifferentialGeometry.Geometry.Metric.Completeness

/-!
# Restricted-metric distance controlled by a continuous real seminorm

The open-subtype lift is constructed and its derivative is calculated using
the original smooth metric. The seminorm in the pointwise metric bound is
retained in the resulting native intrinsic distance bound.
-/

open Set Manifold Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
/-- A pointwise seminorm bound on the original smooth metric controls its actual
restriction to an analytic complement. -/
theorem riemannianEDistOf_restrictOpen_le_seminorm_analytic
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (f : ι → E → F) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (O : TopologicalSpace.Opens E) (hO : (O : Set E) = U \ {w | ∀ i, f i w = 0})
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (p : Seminorm ℝ E) (hp : Continuous p)
    (hbound : ∀ x ∈ O, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      Real.sqrt (g.inner x v v) ≤ p (NormedSpace.fromTangentSpace x v))
    (a b : O) :
    riemannianEDistOf (g.restrictOpen O) a b ≤ ENNReal.ofReal (p ((b : E) - (a : E))) := by
  classical
  let φ : E → O := fun x ↦ if hx : x ∈ O then ⟨x, hx⟩ else a
  have hφval (x : E) (hx : x ∈ O) : (φ x : E) = x := by simp [φ, hx]
  have heq (x : E) (hx : x ∈ O) : (fun y ↦ (φ y : E)) =ᶠ[𝓝 x] id := by
    filter_upwards [O.isOpen.mem_nhds hx] with y hy using hφval y hy
  have hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ O := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff O φ x).mp
    exact contMDiffAt_id.congr_of_eventuallyEq (heq x hx)
  have hd (x : E) (hx : x ∈ O) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x = ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_subtypeVal_comp φ x, (heq x hx).mfderiv_eq, mfderiv_id]
    rfl
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : O → Type _) :=
    ⟨(g.restrictOpen O).toRiemannianMetric⟩
  have hder (x : E) (hx : x ∈ O) (v : E) :
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v‖ₑ ≤ ENNReal.ofReal (p v) := by
    have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v = v := by rw [hd x hx]; rfl
    rw [hv, ← ofReal_norm, norm_eq_sqrt_real_inner]
    change ENNReal.ofReal (Real.sqrt ((g.restrictOpen O).inner (φ x) v v)) ≤ _
    rw [SmoothRiemannianMetric.restrictOpen_inner, hφval x hx]
    exact ENNReal.ofReal_le_ofReal (hbound x hx v)
  have ha : (a : E) ∈ U \ {w | ∀ i, f i w = 0} := hO ▸ a.property
  have hb : (b : E) ∈ U \ {w | ∀ i, f i w = 0} := hO ▸ b.property
  have h := Manifold.riemannianEDist_le_seminorm_avoiding_analytic_zeros hU hconv f hf p hp
    (φ := φ) (hO ▸ hφ.of_le (by decide)) (hO ▸ hder) ha.1 hb.1
    (not_forall.mp ha.2) (not_forall.mp hb.2)
  have hφa : φ a = a := Subtype.ext (hφval a a.property)
  have hφb : φ b = b := Subtype.ext (hφval b b.property)
  change riemannianEDist 𝓘(ℝ, E) a b ≤ _
  simpa only [hφa, hφb] using h

end DifferentialGeometry
