/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Projection
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Uniform
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.BoundaryIntegral

/-! The original marked shell supplies all coefficient and covering data on its interior collar. -/
noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "E" => Coordinates 4
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient E 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞} {l r ε : ℝ}

/-- Smoothness, orbit-injectivity and the individual Euclidean component bounds are
consequences of the original marked Cartesian chart on the full open annulus. -/
theorem IsMarkedC1RoundShellApproximation.collar_data
    (H : IsMarkedC1RoundShellApproximation Q g p l r ε e) (hl : 0 ≤ l) :
    letI := deckFintype Q
    let φ := e ∘ roundShellCover Q
    let U := openCartesianAnnulus l r
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ U ∧
    (∀ y ∈ U, ∀ z ∈ U, φ y = φ z → orbitProjection Q.ρ.range y = orbitProjection Q.ρ.range z) ∧
    (∀ x ∈ U, ∀ i j, |coefficient g φ i j x - if i = j then 1 else 0| < ε) ∧
    ∀ x ∈ U, ∀ i j k, |fderiv ℝ (coefficient g φ i j) x (EuclideanSpace.single k 1)| < ε := by
  let := deckFintype Q
  let φ := e ∘ roundShellCover Q
  let U := openCartesianAnnulus l r
  have hn (x : E) (hx : x ∈ U) : x ≠ 0 := norm_pos_iff.mp (hl.trans_lt hx.1)
  have hm (x : E) (hx : x ∈ U) : roundShellCover Q x ∈ e.source := by
    apply H.source
    change l ≤ (roundShellCover Q x).1.val ∧ (roundShellCover Q x).1.val ≤ r
    rw [roundShellCover_radius Q x (hn x hx)]
    exact ⟨hx.1.le,hx.2.le⟩
  have hφ : ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ U :=
    e.contMDiffOn_toFun.comp ((roundShellCover_smooth Q).mono hn) hm
  let B := pullbackMetricCoefficients g φ
  let v (i : Fin 4) := EuclideanSpace.single i (1:ℝ)
  have hu (i : Fin 4) : ‖v i‖ = 1 := by simp [v,EuclideanSpace.single]
  have ev (Z : E →L[ℝ] E →L[ℝ] ℝ) (i j : Fin 4) : ‖Z (v i) (v j)‖ ≤ ‖Z‖ := by
    simpa only [hu,mul_one] using (Z (v i)).le_opNorm (v j) |>.trans
      (mul_le_mul_of_nonneg_right (Z.le_opNorm (v i)) (norm_nonneg _))
  have flat (i j : Fin 4) : cartesianFlatMetric (v i) (v j) = if i=j then 1 else 0 := by
    change inner ℝ (v i) (v j) = _
    simp [v,EuclideanSpace.inner_single_left]
  refine ⟨hφ,?_,?_,?_⟩
  · intro y hy z hz h
    exact (roundShellCover_eq_iff_orbitProjection_eq Q (hn y hy) (hn z hz)).mp
      (e.injOn (hm y hy) (hm z hz) h)
  · intro x hx i j
    rw [← flat]
    exact (ev (B x-cartesianFlatMetric) i j).trans_lt (H.cartesian x hx.1.le hx.2.le).1
  · intro x hx i j k
    have hd : DifferentiableAt ℝ B x :=
      ((contDiffOn_pullback_metric_coefficients g U.isOpen hφ).contDiffAt
        (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
    change |fderiv ℝ (fun y => B y (v i) (v j)) x (v k)| < ε
    rw [fderiv_apply_fixed (hd.clm_apply (differentiableAt_const _)),fderiv_apply_fixed hd]
    apply (ev (fderiv ℝ B x (v k)) i j).trans_lt
    apply lt_of_le_of_lt _ (H.cartesian x hx.1.le hx.2.le).2
    simpa only [hu,mul_one] using (fderiv ℝ B x).le_opNorm (v k)

end DifferentialGeometry.FourManifold
