/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedCoefficients
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedPotential

/-! # The splitting lemma from genuine spatial Gram convergence

The hypotheses on each spatial chart are the three tensor identities for
the rescaled potential. The metric jet limits, gradient compactness and
all derivatives of the potential are conclusions of the argument.
-/
open Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
noncomputable section
namespace BryantBlueprint.SphericalEnd

private theorem forms_ext_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →L[ℝ] E →L[ℝ] ℝ}
    (h : ∀ i j, A ((chartModelBasis E) i) ((chartModelBasis E) j) =
      B ((chartModelBasis E) i) ((chartModelBasis E) j)) : A = B := by
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis E).ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis E).ext
  exact h i

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
local notation "V" => P × ℝ
local notation "J" => 𝓘(ℝ, P × ℝ)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "Idx" => Fin (Module.finrank ℝ V)
private local instance : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (CylinderForm P) := inferInstance
private local instance : NormedSpace ℝ (CylinderForm P) := inferInstance

/-- On a curved Euclidean chart of a cylinder, ordinary smooth convergence of the
spatial metric in one product coordinate system forces signed axial convergence of
a centered potential satisfying the rescaled soliton identities. -/
theorem exists_smooth_signed_potential_of_metric_convergence
    {U K : Set V} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hconv : Convex ℝ K) (h₀ : (0 : V) ∈ K)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (G : ℕ → SmoothRiemannianMetric J V) (G₀ : SmoothRiemannianMetric J V)
    (hg : ∀ i j : Idx, MapCInfConvergenceOnCompacts U
      (fun n => chartGramOnE (G n) 0 i j) (chartGramOnE G₀ 0 i j))
    (haxis : ∀ x ∈ K, ∀ t : ℝ, coordinateInner G₀ x (0, t) = t • ContinuousLinearMap.snd ℝ P ℝ)
    (hker : ∀ x ∈ K, ∀ w : V, coordinateRicci G₀ x w = 0 → w.1 = 0)
    (hparallel : ∀ x ∈ U, ∀ v w, hessFun G₀ Prod.snd x v w = 0)
    (u : ℕ → C^∞⟮J, V; ℝ⟯) (hcenter : ∀ n, u n 0 = 0)
    (henergy : ∀ n x, x ∈ K → let v := gradFun (G n) (u n) x
      (G n).inner x v v = 1 - c n ^ 2 * metricScalarAt (G n) x)
    (hrow : ∀ n x, x ∈ K → ∀ w, (-2 : ℝ) * ricciTensor (G n) x (gradFun (G n) (u n) x) w =
      c n * mvfderiv (I := J) (metricScalarAt (G n)) x w)
    (hhess : ∀ n x, x ∈ U → ∀ v w, hessFun (G n) (u n) x v w = c n * ricciTensor (G n) x v w) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      MapCInfConvergenceOnCompacts (interior K) (fun n => ⇑(u (σ n))) (fun z => t * z.2) := by
  let L := ContinuousLinearMap.snd ℝ P ℝ
  have : NeZero (Module.finrank ℝ V) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨hg', hr, hs, hΓ⟩ := coordinate_metric_fields_converge G G₀ hU hg
  have metricSmooth (H : SmoothRiemannianMetric J V) := coordinate_metric_fields_smooth H
  have scs (H : SmoothRiemannianMetric J V) : ContDiff ℝ ∞ (metricScalarAt H) :=
    (metricScalar_smooth H).contDiff
  have hu (n : ℕ) : ContDiff ℝ ∞ (u n) := (u n).contMDiff.contDiff
  have hv (n : ℕ) : ContDiff ℝ ∞ (gradFun (G n) (u n)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (gradFun_contMDiff_total (G n) (u n).contMDiff)
  apply exists_smooth_signed_potential hU hK hKU hconv h₀ c hc
    (fun n => coordinateInner (G n)) (fun n => coordinateRicci (G n))
    (coordinateInner G₀) (coordinateRicci G₀) (fun n => metricScalarAt (G n)) (metricScalarAt G₀)
    (fun n => coordinateConnection (G n)) (coordinateConnection G₀) hg' hr hs hΓ
    (metricSmooth G₀).1.continuous.continuousOn (fun n => (metricSmooth (G n)).2.1.contDiffOn)
    (metricSmooth G₀).2.1.contDiffOn (fun n => (scs (G n)).contDiffOn) (scs G₀).contDiffOn
    (fun n => (metricSmooth (G n)).2.2.contDiffOn) (metricSmooth G₀).2.2.contDiffOn
    (fun x _ w hw => G₀.pos x w hw) haxis hker _ (fun n => u n)
    (fun n => gradFun (G n) (u n)) (fun n => (hu n).contDiffOn)
    (fun n => (hv n).continuous.continuousOn)
    hcenter _ henergy _ _
  · intro x hx
    apply forms_ext_basis
    intro i j
    have hh := second_derivative_eq_hessian_plus_connection
      G₀ (⇑L) L.contDiff.contDiffAt i j (x := x)
    rw [show fderiv ℝ (⇑L) = fun _ => L from funext fun _ => L.fderiv] at hh
    have hz : fderiv ℝ (fun _ : V => L) x = 0 := (hasFDerivAt_const L x).fderiv
    rw [hz] at hh
    rw [show hessFun G₀ (⇑L) x ((chartModelBasis V) i) ((chartModelBasis V) j) = 0 from
       hparallel x hx _ _, zero_add] at hh
    exact hh.symm
  · intro n x _
    apply ContinuousLinearMap.ext
    intro w
    have h := inner_gradFun (G n) (u n) x w
    rw [mfderiv_eq_fderiv] at h
    exact h.symm
  · intro n x hx
    apply ContinuousLinearMap.ext
    intro w
    have H := hrow n x hx w
    rw [mvfderiv_eq_fderiv] at H
    change ricciTensor (G n) x _ w = (-(c n) / 2) * _
    change -2 * ricciTensor (G n) x _ w = c n * fderiv ℝ (metricScalarAt (G n)) x w at H
    have rearrange {a b d : ℝ} (h : -2 * a = b * d) : a = (-b / 2) * d := by linarith
    exact rearrange H
  · intro n x hx
    apply forms_ext_basis
    intro i j
    have H := second_derivative_eq_hessian_plus_connection
      (G n) (u n) (hu n).contDiffAt i j (x := x)
    have HH := hhess n x hx ((chartModelBasis V) i) ((chartModelBasis V) j)
    rw [HH] at H
    exact H.trans (add_comm _ _)

end BryantBlueprint.SphericalEnd
