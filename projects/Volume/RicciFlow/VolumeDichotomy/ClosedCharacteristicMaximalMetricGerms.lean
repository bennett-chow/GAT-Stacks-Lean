/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMetricPartialScaling
import RicciFlow.VolumeDichotomy.ClosedSuspendedCharacteristicClock

/-! # Actual maximal characteristic germs

The maps and derivatives below are those of the literal maximal integral curve,
on its open existence domain. No extension of the spatial flow is introduced.
-/
-- Match the accepted suspended-clock API at the canonical real tangent model.
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- The physical-time maximal characteristic map is jointly smooth at every
point of its actual survival domain. -/
theorem characteristic_maximal_map_contMDiffAt
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (s q : ℝ) (x : M) (survives : q - s ∈ maximalIntegralCurveInterval Z (s, x)) :
    ContMDiffAt (𝓘(ℝ).prod I) I ∞
      (fun p : ℝ × M => (maximalIntegralCurve Z (s, p.2) (p.1 - s)).2) (q, x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain h1
  have sm := TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) smooth
  have loc := sm.contMDiffAt (op.mem_nhds
    (show ((s, x), q - s) ∈ TauCeti.maximalIntegralCurveFlowDomain Z from survives))
  exact contMDiffAt_snd.comp (q, x) (loc.comp (q, x)
    ((contMDiffAt_const.prodMk contMDiffAt_snd).prodMk
      (contMDiffAt_fst.sub contMDiffAt_const)))

/-- The spatial derivative in physical time is the prescribed velocity on the
same maximal trajectory, and remains valid on a spatial germ around its pole. -/
theorem characteristic_maximal_map_hasMFDerivAt_germ
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (clock : ∀ p, (Z p).1 = 1) (s q : ℝ) (x : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (velocity : ∀ y, (Z (q, y)).2 = -(X y))
    (survives : q - s ∈ maximalIntegralCurveInterval Z (s, x)) :
    ∀ᶠ y in 𝓝 x,
      HasMFDerivAt 𝓘(ℝ) I
        (fun r => (maximalIntegralCurve Z (s, y) (r - s)).2) q
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-(X (maximalIntegralCurve Z (s, y) (q - s)).2))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have op := (TauCeti.isOpen_maximalIntegralCurveFlowDomain h1).preimage
    (f := fun y : M => ((s, y), q - s))
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  filter_upwards [op.mem_nhds
    (show ((s, x), q - s) ∈ TauCeti.maximalIntegralCurveFlowDomain Z from survives)] with y hy
  let γ := maximalIntegralCurve Z (s, y)
  have first : (γ (q - s)).1 = q := by
    rw [maximal_suspended_characteristic_time Z h1 clock (s, y) hy]
    change s + (q - s) = q
    ring
  have vel : (Z (γ (q - s))).2 = -(X (γ (q - s)).2) := by
    have point : (q, (γ (q - s)).2) = γ (q - s) :=
      Prod.ext first.symm rfl
    have h := velocity (γ (q - s)).2
    rw [point] at h
    exact h
  have sol := isMIntegralCurveOn_maximalIntegralCurve h1 (x := (s, y))
  have hd := (sol (q - s) hy).hasMFDerivAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds hy)
  have shift := ((hasDerivAt_id q).sub_const s).hasFDerivAt.hasMFDerivAt
  have md := ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := I) (γ (q - s))).comp
    (q - s) hd).comp q shift
  apply md.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro z
  change ((show ℝ from z) * 1) • (Z (γ (q - s))).2 =
    (show ℝ from z) • -(X (γ (q - s)).2)
  rw [mul_one]
  rw [vel]

end RicciFlow.VolumeDichotomy
