/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasEigenline
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Principal-frame witnesses for the constructed local top field -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The true zero extension has precisely the principal diagonal components. -/
theorem exterior_signedPlaneTensor_principal_components (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (c : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ)
    (hON : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (hc : c 0 = ν x)
    (hd : pointwiseHorizontalHodgeMatrix g x (fun i => c i.succ) = Matrix.diagonal μ) :
    ∀ i j, signedPlaneTensor g ν x ![c i, c j] = Matrix.diagonal (Fin.cons 0 μ) i j := by
  have hu : g.inner x (ν x) (ν x) = 1 := by rw [← hc, hON]; simp
  intro i j
  refine Fin.cases ?_ (fun p => ?_) i
  · have hz := normalComplementTwoTensor_normal_first g ν
      (horizontalEinsteinCurvatureTensor g ν) x hu (c j)
    change signedPlaneTensor g ν x ![ν x, c j] = 0 at hz
    rw [hc, hz]
    simp [Matrix.diagonal_apply]
  · refine Fin.cases ?_ (fun q => ?_) j
    · have hz := normalComplementTwoTensor_normal_last g ν
        (horizontalEinsteinCurvatureTensor g ν) x hu (c p.succ)
      change signedPlaneTensor g ν x ![c p.succ, ν x] = 0 at hz
      rw [hc, hz]
      simp
    · rw [signedPlaneTensor_eq_horizontalHodgeMatrix g ν x c hON hc, hd]
      simp [Matrix.diagonal_apply]

omit [I.Boundaryless] in
/-- Changing the signs of all horizontal vectors preserves the actual Hodge
curvature matrix and arranges the chosen unit top vector as the first axis. -/
theorem exterior_principal_basis_with_signed_top (g : SmoothRiemannianMetric I M) (x : M)
    (c : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ)
    (hON : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (hd : pointwiseHorizontalHodgeMatrix g x (fun i => c i.succ) = Matrix.diagonal μ)
    (n : TangentSpace I x) (hn : n = c 1 ∨ n = -(c 1)) :
    ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace I x), e 0 = c 0 ∧ e 1 = n ∧
      (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix g x (fun i => e i.succ) = Matrix.diagonal μ := by
  classical
  rcases hn with h | h
  · exact ⟨c, rfl, h.symm, hON, hd⟩
  let q : Fin 4 → ℝˣ := fun i => if i = 0 then 1 else -1
  let e := c.unitsSMul q
  have he0 : e 0 = c 0 := by simp [e, q, Module.Basis.unitsSMul_apply]
  have hei (i : Fin 3) : e i.succ = -(c i.succ) := by
    simp [e, q, Module.Basis.unitsSMul_apply, Units.smul_def, Fin.succ_ne_zero]
  refine ⟨e, he0, ?_, ?_, ?_⟩
  · simpa using (hei 0).trans h.symm
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e, q, Module.Basis.unitsSMul_apply, Units.smul_def, hON]
  · have hmat : pointwiseHorizontalHodgeMatrix g x (fun i => e i.succ) =
        pointwiseHorizontalHodgeMatrix g x (fun i => c i.succ) := by
      ext i j
      simp only [pointwiseHorizontalHodgeMatrix, hei]
      let v : Fin 4 → TangentSpace I x :=
        ![c (horizontalHodgePair i).1.succ, c (horizontalHodgePair i).2.succ,
          c (horizontalHodgePair j).2.succ, c (horizontalHodgePair j).1.succ]
      have hv : ![-c (horizontalHodgePair i).1.succ, -c (horizontalHodgePair i).2.succ,
          -c (horizontalHodgePair j).2.succ, -c (horizontalHodgePair j).1.succ] =
          (fun k => (-1 : ℝ) • v k) := by
        funext k; fin_cases k <;> simp [v]
      rw [hv]
      have hs := (metricRm04 g x).toMultilinearMap.map_smul_univ
        (fun _ : Fin 4 => (-1 : ℝ)) v
      norm_num [Fin.prod_univ_four] at hs
      simpa [v] using hs
    exact hmat.trans hd

end RicciFlow.VolumeDichotomy
