/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundMetric
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

/-! # The genuine second normalization jet, with no second frame-jet premise -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
private theorem normalized_covector_first_fields
    (g : SmoothRiemannianMetric I M) (r : C^∞⟮I, M; ℝ⟯)
    (α β : Tensor0SField (I := I) (M := M) ∞ 1)
    (X Y : SmoothTangentField (I := I) (M := M)) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y, α y ![V] = r y * β y ![V]) :
    metricNabla0S g α x ![X x,Y x] =
      mvfderiv I r x (X x) * β x ![Y x] + r x * metricNabla0S g β x ![X x,Y x] := by
  have hsY (y : M) : (fun a : Fin 1 => (![Y] a) y) = ![Y y] := by
    funext a; fin_cases a; rfl
  have hβY := (tensor0SField_eval_smooth_slots_contMDiffAt β ![Y] x).mdifferentiableAt (by simp)
  have hd := DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x)
    (r.contMDiff.mdifferentiableAt (by simp)) hβY
  simp_rw [hsY] at hd
  change mvfderiv I (fun y => r y * β y ![Y y]) x (X x) =
    r x * mvfderiv I (fun y => β y ![Y y]) x (X x) + mvfderiv I r x (X x) * β x ![Y x] at hd
  have hs : (fun y => α y ![Y y]) =ᶠ[𝓝 x] fun y => r y * β y ![Y y] :=
    he.mono fun y hy => hy (Y y)
  rw [metricNabla_oneTensor_moving_frame g α X Y,
    metricNabla_oneTensor_moving_frame g β X Y,
    mvfderiv_eventuallyEq_congr (X x) hs,hd,he.self_of_nhds]
  ring

omit [I.Boundaryless] in
/-- First actual covariant product rule for α=rβ. -/
theorem normalized_covector_first_product
    (g : SmoothRiemannianMetric I M) (r : C^∞⟮I, M; ℝ⟯)
    (α β : Tensor0SField (I := I) (M := M) ∞ 1) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y, α y ![V] = r y * β y ![V])
    (D U : TangentSpace I x) :
    metricNabla0S g α x ![D,U] =
      mvfderiv I r x D * β x ![U] + r x * metricNabla0S g β x ![D,U] := by
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x D
  obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x U
  simpa only [hX,hY] using normalized_covector_first_fields g r α β X Y x he

omit [I.Boundaryless] in
/-- On a slot perpendicular to β, the unknown Hessian of r cancels. Both
connection corrections in the derivative directions remain in the calculation. -/
theorem normalized_covector_second_horizontal_product
    (g : SmoothRiemannianMetric I M) (r : C^∞⟮I, M; ℝ⟯)
    (α β : Tensor0SField (I := I) (M := M) ∞ 1)
    (X Y Z : SmoothTangentField (I := I) (M := M)) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y, α y ![V] = r y * β y ![V])
    (hZ : β x ![Z x] = 0) :
    metricNabla0S g (metricNabla0S g α) x ![X x,Y x,Z x] =
      r x * metricNabla0S g (metricNabla0S g β) x ![X x,Y x,Z x] +
        mvfderiv I r x (X x) * metricNabla0S g β x ![Y x,Z x] +
        mvfderiv I r x (Y x) * metricNabla0S g β x ![X x,Z x] := by
  let drY : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y => mvfderiv I r y (Y y),
      DifferentialGeometry.Integral.DivergenceTheorem.tangentSectionAction_contMDiff Y r.contMDiff⟩
  have hβZ := (tensor0SField_eval_smooth_slots_contMDiffAt β ![Z] x).mdifferentiableAt (by simp)
  have hNβ := (tensor0SField_eval_smooth_slots_contMDiffAt
    (metricNabla0S g β) ![Y,Z] x).mdifferentiableAt (by simp)
  have hsZ (y : M) : (fun a : Fin 1 => (![Z] a) y) = ![Z y] := by
    funext a; fin_cases a; rfl
  have hsYZ (y : M) : (fun a : Fin 2 => (![Y,Z] a) y) = ![Y y,Z y] := by
    funext a; fin_cases a <;> rfl
  have hd₁ := DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x)
    (drY.contMDiff.mdifferentiableAt (by simp)) hβZ
  have hd₂ := DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x)
    (r.contMDiff.mdifferentiableAt (by simp)) hNβ
  simp_rw [hsZ] at hd₁
  simp_rw [hsYZ] at hd₂
  change mvfderiv I (fun y => drY y * β y ![Z y]) x (X x) =
    drY x * mvfderiv I (fun y => β y ![Z y]) x (X x) + mvfderiv I drY x (X x) * β x ![Z x] at hd₁
  change mvfderiv I (fun y => r y * metricNabla0S g β y ![Y y,Z y]) x (X x) =
    r x * mvfderiv I (fun y => metricNabla0S g β y ![Y y,Z y]) x (X x) +
      mvfderiv I r x (X x) * metricNabla0S g β x ![Y x,Z x] at hd₂
  have ha : mvfderiv I (fun y => drY y * β y ![Z y] +
      r y * metricNabla0S g β y ![Y y,Z y]) x (X x) =
      mvfderiv I (fun y => drY y * β y ![Z y]) x (X x) +
        mvfderiv I (fun y => r y * metricNabla0S g β y ![Y y,Z y]) x (X x) := by
    have hβZ' : MDifferentiableAt I 𝓘(ℝ) (fun y => β y ![Z y]) x := by
      simpa only [hsZ] using hβZ
    have hNβ' : MDifferentiableAt I 𝓘(ℝ)
        (fun y => metricNabla0S g β y ![Y y,Z y]) x := by
      simpa only [hsYZ] using hNβ
    simpa only [Pi.add_def,add_apply] using DFunLike.congr_fun (_root_.mvfderiv_add
      (g := fun y => drY y * β y ![Z y])
      (g' := fun y => r y * metricNabla0S g β y ![Y y,Z y])
      ((drY.contMDiff.mdifferentiableAt (by simp)).mul hβZ')
      ((r.contMDiff.mdifferentiableAt (by simp)).mul hNβ')) (X x)
  have hfirst : (fun y => metricNabla0S g α y ![Y y,Z y]) =ᶠ[𝓝 x]
      fun y => drY y * β y ![Z y] + r y * metricNabla0S g β y ![Y y,Z y] := by
    filter_upwards [he.eventually_nhds] with y hy
    exact normalized_covector_first_product g r α β y hy (Y y) (Z y)
  have h₁ := metricNabla_oneTensor_moving_frame g β X Z x
  have h₂ := metricNabla_twoTensor_moving_frame g (metricNabla0S g β) X Y Z x
  rw [metricNabla_twoTensor_moving_frame g (metricNabla0S g α) X Y Z,
    mvfderiv_eventuallyEq_congr (X x) hfirst,ha,hd₁,hd₂,hZ,mul_zero,add_zero,
    normalized_covector_first_product g r α β x he,
    normalized_covector_first_product g r α β x he,hZ,mul_zero,zero_add]
  have hdry : drY x = mvfderiv I r x (Y x) := rfl
  rw [hdry]
  rw [h₁,h₂]
  ring

end RicciFlow.VolumeDichotomy
