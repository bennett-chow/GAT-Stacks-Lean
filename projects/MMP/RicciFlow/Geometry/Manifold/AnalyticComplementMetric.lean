/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.AnalyticDetourDistance
import DifferentialGeometry.Geometry.Metric.Euclidean

/-!
# The actual restricted metric on an analytic complement

The complement-valued map is constructed on the original open subtype. Its
local derivative is the identity, and its target norm is derived from the
native restricted smooth metric. No smoothness or derivative of this lift
is supplied as a hypothesis.
-/

open Set Manifold Filter Bundle
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
/-- A bound for the given smooth metric controls the intrinsic distance of its actual
restriction to an analytic complement. -/
theorem riemannianEDistOf_restrictOpen_le_mul_edist_analytic
    {ι : Type*} {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (f : ι → E → F) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (O : TopologicalSpace.Opens E) (hO : (O : Set E) = U \ {w | ∀ i, f i w = 0})
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {C : ℝ≥0}
    (hC : ∀ p ∈ O, ∀ v : TangentSpace 𝓘(ℝ, E) p,
      Real.sqrt (g.inner p v v) ≤ (C : ℝ) * ‖NormedSpace.fromTangentSpace p v‖)
    (a b : O) :
    riemannianEDistOf (g.restrictOpen O) a b ≤ (C : ℝ≥0∞) * edist (a : E) (b : E) := by
  classical
  let φ : E → O := fun p ↦ if hp : p ∈ O then ⟨p, hp⟩ else a
  have hφval (p : E) (hp : p ∈ O) : (φ p : E) = p := by simp [φ, hp]
  have heq (p : E) (hp : p ∈ O) : (fun q ↦ (φ q : E)) =ᶠ[𝓝 p] id := by
    filter_upwards [O.isOpen.mem_nhds hp] with q hq using hφval q hq
  have hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ O := by
    intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff O φ p).mp
    exact contMDiffAt_id.congr_of_eventuallyEq (heq p hp)
  have hd (p : E) (hp : p ∈ O) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p = ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_subtypeVal_comp φ p, (heq p hp).mfderiv_eq, mfderiv_id]
    rfl
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : O → Type _) :=
    ⟨(g.restrictOpen O).toRiemannianMetric⟩
  have hbound (p : E) (hp : p ∈ O) (v : E) :
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p v‖ₑ ≤ (C : ℝ≥0∞) * ‖v‖ₑ := by
    have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p v = v := by rw [hd p hp]; rfl
    rw [hv, ← ofReal_norm, norm_eq_sqrt_real_inner]
    change ENNReal.ofReal (Real.sqrt ((g.restrictOpen O).inner (φ p) v v)) ≤ _
    rw [SmoothRiemannianMetric.restrictOpen_inner, hφval p hp]
    have h := ENNReal.ofReal_le_ofReal (hC p hp v)
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm] at h
    exact h
  have ha : (a : E) ∈ U \ {w | ∀ i, f i w = 0} := hO ▸ a.property
  have hb : (b : E) ∈ U \ {w | ∀ i, f i w = 0} := hO ▸ b.property
  have h := Manifold.riemannianEDist_le_mul_edist_avoiding_analytic_zeros hU hconv f hf
    (φ := φ) (C := C) (hO ▸ hφ.of_le (by decide)) (hO ▸ hbound) ha.1 hb.1
    (not_forall.mp ha.2) (not_forall.mp hb.2)
  have hφa : φ a = a := Subtype.ext (hφval a a.property)
  have hφb : φ b = b := Subtype.ext (hφval b b.property)
  change riemannianEDist 𝓘(ℝ, E) a b ≤ _
  simpa only [hφa, hφb] using h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
/-- Removing common analytic zeros from an open convex complex region preserves the native
intrinsic distance of the actual restricted Euclidean metric. -/
theorem riemannianEDistOf_restrictOpen_complex_analytic_eq
    {ι : Type*} {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (f : ι → ℂ → F) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (O : TopologicalSpace.Opens ℂ) (hO : (O : Set ℂ) = U \ {w | ∀ i, f i w = 0})
    (a b : O) :
    riemannianEDistOf ((euclideanMetric (E := ℂ)).restrictOpen O) a b =
      edist (a : ℂ) (b : ℂ) := by
  apply le_antisymm
  · have h := riemannianEDistOf_restrictOpen_le_mul_edist_analytic hU hconv f hf O hO
      (euclideanMetric (E := ℂ)) (C := 1) (fun p _ v ↦ ?_) a b
    · simpa only [ENNReal.coe_one, one_mul] using h
    · rw [NNReal.coe_one, one_mul, ← norm_tangentSpace_vectorSpace,
        norm_eq_sqrt_real_inner]
      exact le_rfl
  · have h := riemannianEDistOf_le_restrictOpen (euclideanMetric (E := ℂ)) O a b
    have he : riemannianEDistOf (euclideanMetric (E := ℂ)) (a : ℂ) (b : ℂ) =
        edist (a : ℂ) (b : ℂ) := (IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) a.val b.val).symm
    rwa [he] at h

end DifferentialGeometry
