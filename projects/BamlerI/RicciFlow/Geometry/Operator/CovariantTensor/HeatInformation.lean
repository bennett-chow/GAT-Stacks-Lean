/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantTensor.Differential
import RicciFlow.Geometry.Operator.Hessian.Logarithm
import RicciFlow.Geometry.Operator.Reciprocal
import RicciFlow.Geometry.Metric.TensorSquare
/-! # Actual pointwise tensor heat-information evolution

The smooth tensor is du tensor du divided by u. Its rough Laplacian uses the
canonical Levi-Civita connection, and its time derivative is the actual scalar
component derivative with the Ricci action in each slot. The exact negative
log-Hessian square is proved on an open time slab. Interpreting this as the
metric-compatible time connection of a varying metric requires Ricci flow.
Tensor integration and the full Fisher matrix evolution remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Geometry.Operator
/-- The actual covariant heat-information tensor `du ⊗ du / u`. -/
def heatInformationTensor (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hne : ∀ z, f z ≠ 0) : Tensor0SField (I := I) (M := M) ∞ 2 :=
  tensor0SFieldSmulByFun ∞ (fun z => (f z)⁻¹) (contMDiff_reciprocal hf hne)
    (tensor0SFieldProduct ∞ (duSec f hf) (duSec f hf))

omit [T2Space M] in
/-- Evaluation of the genuine smooth information tensor. -/
theorem heatInformationTensor_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hne : ∀ z, f z ≠ 0) (x : M) (v w : TangentSpace I x) :
    heatInformationTensor f hf hne x (vec2 v w) =
      mvfderiv (I := I) f x v * mvfderiv (I := I) f x w / f x := by
  rw [heatInformationTensor, tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply,
    tensor0SField_product_apply (duSec f hf) (duSec f hf) x (vec2 v w)]
  have hv : vec2 v w ∘ Fin.castAdd 1 = (fun _ : Fin 1 => v) := by
    ext i; fin_cases i; rfl
  have hw : vec2 v w ∘ Fin.natAdd 1 = (fun _ : Fin 1 => w) := by
    ext i; fin_cases i; rfl
  rw [hv, hw, duSec_apply f hf x]
  simp only [differential1FormFun_apply_eq_mvfderiv f x, smul_eq_mul]
  ring
end RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Operator
/-- The actual rough Laplacian of the heat-information tensor, expanded in an orthonormal basis. -/
theorem roughLap_heatInformationTensor [I.Boundaryless] {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hne : ∀ z, f z ≠ 0) (x : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (v w : TangentSpace I x) :
    roughLap0SField g (heatInformationTensor f hf hne) x (vec2 v w) =
      (f x)⁻¹ *
        (roughLap0SField g (duSec f hf) x (fun _ : Fin 1 => v) * mvfderiv (I := I) f x w +
        mvfderiv (I := I) f x v * roughLap0SField g (duSec f hf) x (fun _ : Fin 1 => w) +
        2 * ∑ i, hessFun g f x (basis i) v * hessFun g f x (basis i) w) +
      (-((f x)⁻¹)^2 * laplacian (LeviCivita g) g f x +
        2 * ((f x)⁻¹)^3 * ∑ i, (mvfderiv (I := I) f x (basis i))^2) *
        (mvfderiv (I := I) f x v * mvfderiv (I := I) f x w) +
      2 * ∑ i, (-((f x)⁻¹)^2 * mvfderiv (I := I) f x (basis i)) *
        (hessFun g f x (basis i) v * mvfderiv (I := I) f x w +
        mvfderiv (I := I) f x v * hessFun g f x (basis i) w) := by
  rw [heatInformationTensor, roughLap0SField_smulByFun_apply g _ _ _ x basis horth,
    roughLap0SField_du_product_apply g f hf x basis horth,
    laplacian_reciprocal g hf hne]
  rw [inner_self_eq_sum_sq_of_orthonormal g basis horth (gradientFun g f x)]
  simp only [inner_gradientFun]
  simp_rw [mvfderiv_reciprocal g hf (hne x), metricNabla0S_du_product_apply g f hf x]
  rw [tensor0SField_product_apply (duSec f hf) (duSec f hf) x (vec2 v w)]
  have hv : vec2 v w ∘ Fin.castAdd 1 = (fun _ : Fin 1 => v) := by
    ext i; fin_cases i; rfl
  have hw : vec2 v w ∘ Fin.natAdd 1 = (fun _ : Fin 1 => w) := by
    ext i; fin_cases i; rfl
  rw [hv, hw, duSec_apply f hf x]
  simp only [differential1FormFun_apply_eq_mvfderiv f x]
end RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Operator
/-- Pointwise covariant evolution of the actual heat-information tensor.
The Ricci pullback acts in each covariant slot. Its right side is the intrinsic
square of the genuine logarithmic Hessian, with no formal Laplacian surrogate. -/
theorem heat_information_tensor_ricci_corrected [I.Boundaryless]
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ) ∞ (u t)) (hpos : ∀ y, 0 < u t y)
    (hheat : ∀ y, HasDerivAt (fun r => u r y) (laplacian (LeviCivita g) g (u t) y) t)
    (x : M) (v w : TangentSpace I x) :
    deriv (fun r => mvfderiv (I := I) (u r) x v * mvfderiv (I := I) (u r) x w / u r x) t +
      heatInformationTensor (u t) hu (fun y => (hpos y).ne') x (vec2 (ricciSharp g x v) w) +
      heatInformationTensor (u t) hu (fun y => (hpos y).ne') x (vec2 v (ricciSharp g x w)) -
      roughLap0SField g (heatInformationTensor (u t) hu (fun y => (hpos y).ne')) x (vec2 v w) =
      -2 * u t x * RicciFlow.Geometry.Metric.tensorSquare g
        (hessTensorAt g (fun z => Real.log (u t z)) x) (vec2 v w) := by
  classical
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have htime : (fun y => deriv (fun r => u r y) t) =
      (fun y => laplacian (LeviCivita g) g (u t) y) := funext fun y => (hheat y).deriv
  have hd (a : TangentSpace I x) :
      HasDerivAt (fun r => mvfderiv (I := I) (u r) x a)
        (mvfderiv (I := I) (laplacian (LeviCivita g) g (u t)) x a) t := by
    simpa only [htime] using hasDerivAt_mvfderiv_time_of_contMDiffOn hU ht hF
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) a
  have hp := ((hd v).mul (hd w)).div (hheat x) (hpos x).ne'
  change HasDerivAt (fun r => mvfderiv (I := I) (u r) x v *
    mvfderiv (I := I) (u r) x w / u r x) _ t at hp
  simp only [Pi.mul_apply] at hp
  have hc (a : TangentSpace I x) :
      roughLap0SField g (duSec (u t) hu) x (fun _ : Fin 1 => a) =
        mvfderiv (I := I) (laplacian (LeviCivita g) g (u t)) x a +
        mvfderiv (I := I) (u t) x (ricciSharp g x a) := by
    exact roughLap0SField_du_ricciSharp g (⟨u t, hu⟩ : C^∞⟮I, M; ℝ⟯) x a
  rw [hp.deriv, heatInformationTensor_apply, heatInformationTensor_apply,
    roughLap_heatInformationTensor g (u t) hu (fun y => (hpos y).ne') x B hB,
    RicciFlow.Geometry.Metric.tensorSquare_apply g B hB]
  simp_rw [hessTensorAt_apply]
  conv_rhs => rw [Finset.mul_sum]
  have heach (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      -2 * u t x *
        (hessFun g (fun z => Real.log (u t z)) x (B i) v *
         hessFun g (fun z => Real.log (u t z)) x (B i) w) =
      -2 * (u t x)⁻¹ * (hessFun g (u t) x (B i) v * hessFun g (u t) x (B i) w) -
        2 * ((u t x)⁻¹)^3 * (mvfderiv (I := I) (u t) x (B i))^2 *
          (mvfderiv (I := I) (u t) x v * mvfderiv (I := I) (u t) x w) +
        2 * ((u t x)⁻¹)^2 * mvfderiv (I := I) (u t) x (B i) *
          (hessFun g (u t) x (B i) v * mvfderiv (I := I) (u t) x w +
           mvfderiv (I := I) (u t) x v * hessFun g (u t) x (B i) w) := by
    rw [hessFun_log g hu hpos, hessFun_log g hu hpos]
    field_simp [(hpos x).ne']
    ring
  simp_rw [heach, hc]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp [(hpos x).ne']
  ring_nf
  simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hfactor :
      (∑ i, mvfderiv (I := I) (u t) x w * mvfderiv (I := I) (u t) x (B i) *
        hessFun g (u t) x (B i) v) * ((u t x)⁻¹)^2 =
      ∑ i, mvfderiv (I := I) (u t) x w * ((u t x)⁻¹)^2 *
        mvfderiv (I := I) (u t) x (B i) * hessFun g (u t) x (B i) v := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linear_combination (u t x)^3 * 2 * hfactor
end RicciFlow.Geometry.Operator
