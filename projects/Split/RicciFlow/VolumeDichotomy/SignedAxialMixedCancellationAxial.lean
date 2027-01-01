/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiAxial
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTest
import RicciFlow.VolumeDichotomy.SignedAxialGaussian

/-! # The genuine axial top derivative from the Bianchi eigenfield equation -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Every directional derivative norm in an orthonormal four-frame is
bounded by the genuine ambient sum of squared derivatives. -/
theorem axial_mixed_derivative_frame_component_le (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M)
    {d : ℕ} (e : Fin d → TangentSpace I x) (i : Fin d) :
    Real.sqrt (g.inner x (metricCov g (fun y => n y) x (e i))
      (metricCov g (fun y => n y) x (e i))) ≤
    Real.sqrt (∑ j, g.inner x (metricCov g (fun y => n y) x (e j))
      (metricCov g (fun y => n y) x (e j))) := by
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun j _ => metric_inner_self_nonneg g x
    (metricCov g (fun y => n y) x (e j))) (Finset.mem_univ i)

/-- Bianchi bounds the true n(w), with its exact divergence error, by the
ambient derivative sum. This proves the axial estimate rather than assuming it. -/
theorem axial_mixed_top_axial_derivative_bound
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (hdim : Module.finrank ℝ E = 4)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (B : Fin (Module.finrank ℝ E) → SmoothTangentField (I := I) (M := M)) (hB : ∀ i, B i x = e i)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (heigen : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      A y ![V, n y] = w y*g.inner y V (n y)) :
    let X := Real.sqrt (∑ j, g.inner x (metricCov g (fun y => n y) x (e j))
      (metricCov g (fun y => n y) x (e j)))
    |mvfderiv I w x (n x)| ≤ |w x| *|axialDivergence g n x| +
      4*Real.sqrt (normSq0S g x 2 (A x))*X + |covDiv0SField g A x ![n x]| := by
  intro X
  have h := bianchi_eigenfield_axial_divergence g A n w x e B hB hON heigen
  have hC i : |A x ![e i, metricCov g (fun y => n y) x (e i)]| ≤
      Real.sqrt (normSq0S g x 2 (A x))*X := by
    have ha := abs_apply_le_sqrt_normSq0S g x 2 e hON (A x)
      ![e i, metricCov g (fun y => n y) x (e i)]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hON, ite_true,
      Real.sqrt_one, one_mul] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left
      (axial_mixed_derivative_frame_component_le g n x (fun j => e j) i) (Real.sqrt_nonneg _))
  have hs : |∑ i, A x ![e i, metricCov g (fun y => n y) x (e i)]| ≤
      4*Real.sqrt (normSq0S g x 2 (A x))*X := by
    calc
      _ ≤ ∑ i, |A x ![e i, metricCov g (fun y => n y) x (e i)]| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (Module.finrank ℝ E), Real.sqrt (normSq0S g x 2 (A x))*X :=
        Finset.sum_le_sum (fun i _ => hC i)
      _ = _ := by simp [hdim]; ring
  have hd : mvfderiv I w x (n x) = -(w x*axialDivergence g n x) +
      (∑ i, A x ![e i, metricCov g (fun y => n y) x (e i)]) + covDiv0SField g A x ![n x] := by
    change _ = _ + w x*axialDivergence g n x - _ at h
    linarith only [h]
  rw [hd]
  calc
    _ ≤ |-(w x*axialDivergence g n x)| +
        |∑ i, A x ![e i,metricCov g (fun y => n y) x (e i)]| +
        |covDiv0SField g A x ![n x]| :=
      by
        have h1 := abs_add_le (-(w x*axialDivergence g n x))
          (∑ i, A x ![e i,metricCov g (fun y => n y) x (e i)])
        have h2 := abs_add_le (-(w x*axialDivergence g n x) +
          ∑ i, A x ![e i,metricCov g (fun y => n y) x (e i)])
          (covDiv0SField g A x ![n x])
        linarith only [h1,h2]
    _ = |w x| *|axialDivergence g n x| +
        |∑ i, A x ![e i,metricCov g (fun y => n y) x (e i)]| +
        |covDiv0SField g A x ![n x]| := by rw [abs_neg,abs_mul]
    _ ≤ _ := by linarith only [hs]

end RicciFlow.VolumeDichotomy
