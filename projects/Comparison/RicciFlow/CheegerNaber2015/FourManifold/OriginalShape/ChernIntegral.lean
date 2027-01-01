/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.ChernInvariant

/-! An absolute curvature integral bound for the native Chern boundary polynomial. -/
noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator Geometry.Riemannian
  Tensor0SBundle Metric.SplitCone Integral.Measure
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] {Q : RoundSphereQuotient V₄ 3}
  {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {u : M → ℝ} {r : positiveRadius}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

/-- At each point of the original hypersurface the outward principal curvatures obey
the original shape bound. No regularity of an individual eigenvector is needed. -/
theorem abs_originalChernBoundaryDensity_le {C : ℝ≥0∞}
    (H : HasControlledBoundarySlice Q g e r C) (hu : IsBoundaryRadius Q g p e u)
    (he : IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 (1 / 64) e)
    (hr : r.val ∈ Icc (23 / 16 : ℝ) (25 / 16)) (h : SmoothRiemannianMetric (𝓡 3) Q.Q)
    (z : Q.Q) :
    let j (q : Q.Q) := e (r,q)
    (∀ v w, h.inner z v w = g.inner (j z) (mfderiv (𝓡 3) (𝓡 4) j z v)
      (mfderiv (𝓡 3) (𝓡 4) j z w)) →
    |originalChernBoundaryDensity h g u j z| ≤
      (2*104^3 + 3*104*riemannCurvatureNorm g (j z)) / (4*Real.pi^2) := by
  let j (q : Q.Q) := e (r,q)
  let L := mfderiv (𝓡 3) (𝓡 4) j z
  let B := sliceSecondForm g u j z
  dsimp only
  intro hj
  obtain ⟨b,κ,hb,hs⟩ := exists_principal_angular_basis h z B (sliceSecondForm_symm g hu.smooth j z)
  let E (i : Fin 3) := L (b i)
  have h₁ (i : Fin 3) : h.inner z (b i) (b i) = 1 := by simp [hb]
  have hE (i : Fin 3) : g.inner (j z) (E i) (E i) = 1 := (hj _ _).symm.trans (h₁ i)
  have hO (i k : Fin 3) (hik : i ≠ k) : g.inner (j z) (E i) (E k) = 0 :=
    (hj _ _).symm.trans (by simp [hb,hik])
  have hr' : r.val ∈ Ioo (11/8:ℝ) (13/8) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  obtain ⟨hlevel,hreg,htan⟩ := hu.angular_derivative he.source hr' z
  have hκ (i : Fin 3) : κ i = levelSecondForm g u (j z) (E i) (E i) := by
    calc
      _ = h.inner z (κ i • b i) (b i) := by simp [h₁]
      _ = B (b i) (b i) := by rw [← hs i,inner_angularShapeOperator]
      _ = _ := by
        rw [levelSecondForm_eq_hessian g hu.smooth _ _ _ hreg (htan (b i))]
        exact inv_mul_eq_div _ _
  rw [originalChernBoundaryDensity_eq_principal h g u j z b hb κ hs hj]
  exact abs_chernBoundaryDensity_le g (j z) E κ (by norm_num) hE hO
    (fun i => hκ i ▸ H.original_second_form hu he hr (j z) hlevel (E i) (E i)
      (hE i) (hE i) (htan (b i)))

/-- The intrinsic measure of the selected original boundary uniformly controls the full
absolute Chern transgression density, including its mixed curvature term. -/
theorem HasMeasuredQuotientSlice.lintegral_originalChernBoundaryDensity {C D : ℝ≥0∞}
    (hm : HasMeasuredQuotientSlice Q g e r D) (H : HasControlledBoundarySlice Q g e r C)
    (hu : IsBoundaryRadius Q g p e u)
    (he : IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 (1 / 64) e)
    (hr : r.val ∈ Icc (23 / 16 : ℝ) (25 / 16)) :
    letI : MeasurableSpace Q.Q := borel Q.Q
    letI : BorelSpace Q.Q := ⟨rfl⟩
    let j (q : Q.Q) := e (r,q)
    ∃ h : SmoothRiemannianMetric (𝓡 3) Q.Q,
      (∀ z v w, h.inner z v w = g.inner (j z) (mfderiv (𝓡 3) (𝓡 4) j z v)
        (mfderiv (𝓡 3) (𝓡 4) j z w)) ∧
      (∫⁻ z, ‖originalChernBoundaryDensity h g u j z‖ₑ ∂borelMetricVolume h) ≤
        ENNReal.ofReal ((2*104^3+3*104)/(4*Real.pi^2)) * D := by
  let : MeasurableSpace Q.Q := borel Q.Q
  let : BorelSpace Q.Q := ⟨rfl⟩
  let j (q : Q.Q) := e (r,q)
  let A : ℝ := (2*104^3+3*104)/(4*Real.pi^2)
  obtain ⟨h,hj,hD⟩ := hm
  refine ⟨h,hj,?_⟩
  have hcmp (z : Q.Q) : ‖originalChernBoundaryDensity h g u j z‖ₑ ≤ ENNReal.ofReal A *
      (1+ENNReal.ofReal (riemannCurvatureNorm g (j z))) := by
    let R := riemannCurvatureNorm g (j z)
    have hR : 0 ≤ R := riemannCurvatureNorm_nonneg g _
    have hb := abs_originalChernBoundaryDensity_le H hu he hr h z (hj z)
    rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hR,
      ← ENNReal.ofReal_mul (by dsimp [A]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply hb.trans
    change (2*104^3+3*104*R)/(4*Real.pi^2) ≤ A*(1+R)
    dsimp only [A]; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal A * (1+ENNReal.ofReal (riemannCurvatureNorm g (j z)))
          ∂borelMetricVolume h := lintegral_mono hcmp
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl hD

end DifferentialGeometry.FourManifold
