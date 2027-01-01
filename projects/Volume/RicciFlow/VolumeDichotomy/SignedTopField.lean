/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRotationRadial
import DifferentialGeometry.Bundle.SmoothScalarGerm

/-! # A local unit top field over the manifold

The normalized column of the actual top projector supplies a local field.
Global smooth representatives are used only to express its germ in the
existing smooth-field connection API.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private local instance : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _
private def topFieldEntry (i j : Fin 3) : (Matrix (Fin 3) (Fin 3) ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Smooth manifold coefficients constructed from a normalized projector
column. Their eigenvalue is the actual canonical top spectral trace. -/
theorem exists_smooth_manifold_unit_top_coefficients
    (A : M → (Matrix (Fin 3) (Fin 3) ℝ))
    (hA : ContMDiff I 𝓘(ℝ, (Matrix (Fin 3) (Fin 3) ℝ)) ∞ A) (x : M)
    (μ : Fin 3 → ℝ) (k : Fin 3) (hdiag : A x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k) (hdom : A x ∈ simpleTopProjectionDomain) :
    ∃ u : Fin 3 → C^∞⟮I, M; ℝ⟯,
      (∀ j, u j x = if j = k then 1 else 0) ∧
      ∀ᶠ y in 𝓝 x, (∑ j, (u j y) ^ 2) = 1 ∧
        A y *ᵥ (fun j => u j y) =
          Matrix.trace (A y * topLineProjection (A y)) • (fun j => u j y) := by
  classical
  let P := fun y => smoothTopLineGerm hdom (A y)
  let v := fun j y => P y j k
  have hv j : ContMDiff I 𝓘(ℝ) ∞ (v j) :=
    (((topFieldEntry j k).contDiff.comp (smoothTopLineGerm_contDiff hdom)).contMDiff.comp hA)
  have hPe : P =ᶠ[𝓝 x] fun y => topLineProjection (A y) :=
    (smoothTopLineGerm_eventuallyEq hdom).comp_tendsto hA.continuous.continuousAt
  have hP0 : P x = Matrix.diagonal (fun j => if j = k then 1 else 0) := by
    rw [hPe.self_of_nhds]
    change topLineProjection (A x) = _
    rw [hdiag]
    exact topLineProjection_diagonal_simple_top μ k hgap
  have hv0 j : v j x = if j = k then 1 else 0 := by
    simp [v, hP0, Matrix.diagonal_apply]
  let q := fun y => ∑ j, (v j y) ^ 2
  have hq : ContMDiff I 𝓘(ℝ) ∞ q := ContMDiff.sum fun j _ => (hv j).pow 2
  have hq0 : q x = 1 := by simp [q, hv0]
  let U := {y | 0 < q y}
  have hU : IsOpen U := isOpen_lt continuous_const hq.continuous
  have hx : x ∈ U := by change 0 < q x; rw [hq0]; norm_num
  have hnorm j : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y => v j y / Real.sqrt (q y)) U := by
    intro y hy
    have hs : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => Real.sqrt (q y)) y :=
      (Real.contDiffAt_sqrt (ne_of_gt hy)).contMDiffAt.comp y (hq y)
    exact ((hv j y).div₀ hs (Real.sqrt_pos.mpr hy).ne').contMDiffWithinAt
  choose u hu hue using fun j => exists_smooth_germ hU hx (hnorm j)
  refine ⟨fun j => ⟨u j, hu j⟩, ?_, ?_⟩
  · intro j
    change u j x = _
    rw [(hue j).self_of_nhds]
    change v j x / Real.sqrt (q x) = _
    rw [hv0, hq0]
    simp
  have hall := Filter.eventually_all.mpr hue
  filter_upwards [hall, hPe, hU.mem_nhds hx,
    hA.continuous.continuousAt.eventually (isOpen_interior.mem_nhds hdom)] with y hy hpy hqy hdy
  have hd : Real.sqrt (q y) ≠ 0 := (Real.sqrt_pos.mpr hqy).ne'
  have hsq : (Real.sqrt (q y)) ^ 2 = q y := Real.sq_sqrt hqy.le
  have hn j : u j y = v j y / Real.sqrt (q y) := hy j
  constructor
  · change (∑ j, (u j y) ^ 2) = 1
    simp_rw [hn, div_pow]
    rw [← Finset.sum_div]
    change q y / (Real.sqrt (q y)) ^ 2 = 1
    rw [hsq]
    exact div_self (ne_of_gt hqy)
  · have hvec : (fun j => u j y) =
        (Real.sqrt (q y))⁻¹ • (fun j => topLineProjection (A y) j k) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hn]
      change P y j k / Real.sqrt (q y) = _
      rw [hpy]
      ring
    change A y *ᵥ (fun j => u j y) =
      Matrix.trace (A y * topLineProjection (A y)) • (fun j => u j y)
    rw [hvec, Matrix.mulVec_smul, topLineProjection_column_eigen hdy k]
    simp only [smul_smul, mul_comm]

/-- The coefficient field is a genuine globally smooth tangent field. -/
def topCoefficientsField (G : Fin 3 → SmoothTangentField (I := I) (M := M))
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) : SmoothTangentField (I := I) (M := M) :=
  ⟨fun y => ∑ j, u j y • G j y,
    ContMDiff.sum_section fun j _ => (u j).contMDiff.smul_section (G j).contMDiff⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The norm of the constructed field in an orthonormal horizontal frame. -/
theorem topCoefficientsField_normSq (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (x : M)
    (hON : ∀ i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0) :
    g.inner x (topCoefficientsField Y u x) (topCoefficientsField Y u x) =
      ∑ j, (u j x) ^ 2 := by
  classical
  simp [topCoefficientsField, map_sum, map_smul, _root_.smul_apply,
    smul_eq_mul, hON, pow_two]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The constructed field is horizontal wherever its frame is horizontal. -/
theorem topCoefficientsField_horizontal (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (x : M) (ν : TangentSpace I x)
    (hY : ∀ j, g.inner x (Y j x) ν = 0) :
    g.inner x (topCoefficientsField Y u x) ν = 0 := by
  simp [topCoefficientsField, map_sum, map_smul, _root_.smul_apply,
    smul_eq_mul, hY]

/-- The actual horizontal curvature admits a smooth local unit top field,
constructed from the normalized projector column rather than assumed as input. -/
theorem exists_horizontal_unit_top_field
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ) (k : Fin 3)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain) :
    ∃ u : Fin 3 → C^∞⟮I, M; ℝ⟯,
      topCoefficientsField G.horizontal u x = b k ∧
      (∀ j, u j x = if j = k then 1 else 0) ∧
      ∀ᶠ y in 𝓝 x,
        g.inner y (topCoefficientsField G.horizontal u y)
          (topCoefficientsField G.horizontal u y) = 1 ∧
        g.inner y (topCoefficientsField G.horizontal u y) (G.normal y) = 0 ∧
        horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
          Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
            topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
              (fun j => u j y) := by
  classical
  have hA : ContMDiff I 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (horizontalHodgeSectionalMatrix g G.horizontal) := fun y =>
    horizontalHodgeSectionalMatrix_contMDiffAt g G.horizontal y
  obtain ⟨u, hu0, hue⟩ := exists_smooth_manifold_unit_top_coefficients
    (horizontalHodgeSectionalMatrix g G.horizontal) hA x μ k hdiag hgap hdom
  refine ⟨u, ?_, hu0, ?_⟩
  · simp [topCoefficientsField, hu0, G.horizontal_center]
  · filter_upwards [hue, G.orthonormal_germ] with y hy hON
    exact ⟨(topCoefficientsField_normSq g G.horizontal u y hON.2.2).trans hy.1,
      topCoefficientsField_horizontal g G.horizontal u y (G.normal y) hON.2.1, hy.2⟩

end RicciFlow.VolumeDichotomy
