/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialConnection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Differential

/-! # Transport of a radial-normalized angular slot

The two orthogonal parts of the differentiated angular vector combine into a
Ricci endomorphism and a normal-speed derivative, both taken in the original metric.
-/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The full radial transport formula tested against any Cartesian direction. -/
theorem gram_radial_connection (hs : PositiveSolitonChart g f) {x : E₄}
    (hx : x ∈ C.chart.source) (hR : C.chartScalar x < 1) (v z : E₄)
    (hv : ⟪x, v⟫_ℝ = 0) :
    let r := ‖x‖
    let a := (1 - C.chartScalar x)⁻¹
    let π := mfderiv I₄ I₄ C.chart x
    C.gram x (coordinateConnection C.gram x v x + v) z =
      r * a * ricciTensor g (C.chart x) (π v) (π z) +
      r * a ^ 2 * fderiv ℝ C.chartScalar x v * ⟪radialDirection x, z⟫_ℝ := by
  dsimp only
  let r := ‖x‖
  let a := (1 - C.chartScalar x)⁻¹
  let π : E₄ →L[ℝ] TangentSpace I₄ (C.chart x) := mfderiv I₄ I₄ C.chart x
  let θ := radialDirection x
  let V := π v
  let X := gradFun g f (C.chart x)
  let H := coordinateConnection C.gram x v x + v
  let S := fderiv ℝ C.chartScalar x v
  let Rc := ricciTensor g (C.chart x)
  let P := angularPart θ z
  let t := ⟪θ, z⟫_ℝ
  have hr := C.start_pos.trans ((C.source_iff x).mp hx)
  have hθ : ‖θ‖ = 1 := norm_radialDirection hr
  have hxθ : r • θ = x := norm_smul_radialDirection hr
  have horth : ⟪x, P⟫_ℝ = 0 := by
    rw [← hxθ, real_inner_smul_left, inner_angularPart θ z hθ, mul_zero]
  have hP : C.gram x H P = r*a*Rc V (π P) :=
    C.gram_radial_connection_tangent hs hx hR v P hv horth
  have hRx : S = -2 * Rc V X := by
    rw [show S = _ from C.fderiv_chartScalar_apply hx v,
      mvfderiv_real_eq_mfderiv]
    change mfderiv I₄ 𝓘(ℝ, ℝ) (metricScalarAt g) (C.chart x) V = _
    rw [BryantComparison.Local.scalar_differential hs, ricciTensor_symm g (C.chart x) X V]
  have hπ : π θ = a • X := C.normal _ hx
  have hRR : C.gram x H x = r ^ 2 * S / (2 * (1 - C.chartScalar x)^2) :=
    C.gram_radial_connection_radial hx hR v hv
  have hθ' : C.gram x H θ = r * a ^ 2 * S / 2 := by
    have hG : C.gram x H x = r * C.gram x H θ := by
      calc
        C.gram x H x = C.gram x H (r • θ) := congrArg (C.gram x H) hxθ.symm
        _ = _ := (C.gram x H).map_smul r θ
    have hb : 1 - C.chartScalar x ≠ 0 := (sub_pos.mpr hR).ne'
    rw [hG] at hRR
    dsimp only [a]
    field_simp [hb] at hRR ⊢
    apply (mul_left_cancel₀ (show r ≠ 0 from hr.ne'))
    linear_combination hRR
  have hz : z = P + t • θ := by simp [P, t, angularPart]
  change C.gram x H z = r*a*Rc V (π z) + r*a^2*S*t
  calc
    _ = C.gram x H P + t * C.gram x H θ := by
      conv_lhs => rw [hz]
      simp only [map_add, map_smul, smul_eq_mul]
    _ = r*a*Rc V (π z) + r*a^2*S*t := by
      have hbase : Rc V (π z) = Rc V (π P) + t * (a * Rc V X) := by
        calc
          _ = Rc V (π (P + t • θ)) := congrArg (fun u => Rc V (π u)) hz
          _ = _ := by
            rw [π.map_add P (t • θ), π.map_smul t θ, hπ, (Rc V).map_add,
              (Rc V).map_smul, (Rc V).map_smul, smul_eq_mul, smul_eq_mul]
      rw [hbase, hP, hθ', hRx]
      ring

end BryantBlueprint.NormalEndChart
