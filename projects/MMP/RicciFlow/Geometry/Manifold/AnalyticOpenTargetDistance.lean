/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.AnalyticSeminormDistance
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-!
# Analytic detours into the original manifold's open subtype

Construct the open-target lift of the original map on the analytic complement.
Local equality after inclusion identifies its derivative and restricted metric
norm. The final distance is the native intrinsic distance on the open target.
-/

open Set Manifold Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
/-- Analytic detours and a differential bound in the original metric control the
actual open-target intrinsic distance; the lift and its derivative are constructed. -/
theorem riemannianEDistOf_openTarget_le_seminorm_analytic
    {ι A F V H M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U : Set A} (hU : IsOpen U) (hconv : Convex ℝ U)
    (f : ι → A → F) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (O : TopologicalSpace.Opens M) [T2Space O]
    (g : SmoothRiemannianMetric I M)
    (p : Seminorm ℝ A) (hp : Continuous p) (φ : A → M)
    (hφ : ContMDiffOn 𝓘(ℝ, A) I ∞ φ U)
    (hmap : MapsTo φ (U \ {w | ∀ i, f i w = 0}) O)
    (hbound : ∀ x ∈ U \ {w | ∀ i, f i w = 0}, ∀ v : A,
      Real.sqrt (g.inner (φ x)
        (mfderiv 𝓘(ℝ, A) I φ x v) (mfderiv 𝓘(ℝ, A) I φ x v)) ≤ p v)
    {a b : A} (ha : a ∈ U \ {w | ∀ i, f i w = 0})
    (hb : b ∈ U \ {w | ∀ i, f i w = 0}) :
    riemannianEDistOf (g.restrictOpen O) ⟨φ a, hmap ha⟩ ⟨φ b, hmap hb⟩ ≤
      ENNReal.ofReal (p (b - a)) := by
  classical
  let ψ : A → O := fun x ↦ if hx : φ x ∈ O then ⟨φ x, hx⟩ else ⟨φ a, hmap ha⟩
  have hval (x : A) (hx : φ x ∈ O) : (ψ x : M) = φ x := by simp [ψ, hx]
  have heq (x : A) (hx : x ∈ U \ {w | ∀ i, f i w = 0}) :
      (fun y ↦ (ψ y : M)) =ᶠ[𝓝 x] φ := by
    have hc := ((hφ x hx.1).contMDiffAt (hU.mem_nhds hx.1)).continuousAt
    filter_upwards [hc.eventually (O.isOpen.mem_nhds (hmap hx))] with y hy using hval y hy
  have hψ : ContMDiffOn 𝓘(ℝ, A) I ∞ ψ (U \ {w | ∀ i, f i w = 0}) := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff O ψ x).mp
    exact ((hφ x hx.1).contMDiffAt (hU.mem_nhds hx.1)).congr_of_eventuallyEq (heq x hx)
  have hd (x : A) (hx : x ∈ U \ {w | ∀ i, f i w = 0}) :
      mfderiv 𝓘(ℝ, A) I ψ x = mfderiv 𝓘(ℝ, A) I φ x := by
    calc
      _ = mfderiv 𝓘(ℝ, A) I (fun y ↦ (ψ y : M)) x :=
        (Topology.mfderiv_subtypeVal_comp O ψ x).symm
      _ = _ := (heq x hx).mfderiv_eq.trans (by ext v; rfl)
  let : RiemannianBundle (TangentSpace I : O → Type _) :=
    ⟨(g.restrictOpen O).toRiemannianMetric⟩
  have hder (x : A) (hx : x ∈ U \ {w | ∀ i, f i w = 0}) (v : A) :
      ‖mfderiv 𝓘(ℝ, A) I ψ x v‖ₑ ≤ ENNReal.ofReal (p v) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    change ENNReal.ofReal (Real.sqrt ((g.restrictOpen O).inner (ψ x)
      (mfderiv 𝓘(ℝ, A) I ψ x v) (mfderiv 𝓘(ℝ, A) I ψ x v))) ≤ _
    rw [SmoothRiemannianMetric.restrictOpen_inner, hval x (hmap hx), hd x hx]
    exact ENNReal.ofReal_le_ofReal (hbound x hx v)
  have h := Manifold.riemannianEDist_le_seminorm_avoiding_analytic_zeros hU hconv f hf p hp
    (φ := ψ) (hψ.of_le (by decide)) hder ha.1 hb.1 (not_forall.mp ha.2) (not_forall.mp hb.2)
  have hψa : ψ a = ⟨φ a, hmap ha⟩ := Subtype.ext (hval a (hmap ha))
  have hψb : ψ b = ⟨φ b, hmap hb⟩ := Subtype.ext (hval b (hmap hb))
  change riemannianEDist I _ _ ≤ _
  simpa only [hψa, hψb] using h

end DifferentialGeometry
