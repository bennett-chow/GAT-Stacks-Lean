/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensitySolitonIdentity
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ScalarSolitonSource
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner

/-! # The actual density-weighted lower bound for the scalar source -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weighted source `2τ|Ric|²-R` has the one-sided lower bound used
for almost monotonicity of the scalar-curvature expectation. Every
integration-by-parts and integrability input is derived from the smooth
positive density. No Ricci-flow or probability assumption is needed. -/
theorem integral_density_scalar_source_ge_young
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) (W : ℝ) :
    let f := perelmanPotential n τ u
    let N : ℝ := Module.finrank ℝ E
    let D := fun x => metricRicciAt g x + hessTensorAt g f x - (1 / (2 * τ)) • metricTensor0S g x
    let C := fun x => τ * (laplacian (LeviCivita g) g f x - normGradSqFun g f x) +
      f x - N / 2 - W
    (∫ x, u x * (-β * τ * (normSq0S g x 2 (metricRicciAt g x) +
      (1 + 2 * N) * (normGradSqFun g f x) ^ 2 +
        2 * N ^ 2 * normSq0S g x 2 (hessTensorAt g f x)) -
      3 * τ * normSq0S g x 2 (D x) / β - |C x| * |f x - N / 2 - W| / τ)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
    ∫ x, u x * (2 * τ * normSq0S g x 2 (metricRicciAt g x) - metricScalarAt g x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential n τ u
  let N : ℝ := Module.finrank ℝ E
  let q := normGradSqFun g f
  let R := metricScalarAt g
  let L := laplacian (LeviCivita g) g f
  let z := fun x => L x - q x
  let A := fun x => f x - N / 2 - W
  let C := fun x => τ * z x + f x - N / 2 - W
  let D := fun x => metricRicciAt g x + hessTensorAt g f x - (1 / (2 * τ)) • metricTensor0S g x
  let U := fun x => 2 * τ * normSq0S g x 2 (metricRicciAt g x) - R x
  let V := fun x => 2 * τ * inner0S g x 2 (metricRicciAt g x) (D x) -
    2 * τ * D x (vec2 (gradientFun g f x) (gradientFun g f x)) +
    (-τ * (q x + R x) + f x - W) * z x
  let lower := fun x => -β * τ * (normSq0S g x 2 (metricRicciAt g x) +
    (1 + 2 * N) * (q x) ^ 2 + 2 * N ^ 2 * normSq0S g x 2 (hessTensorAt g f x)) -
    3 * τ * normSq0S g x 2 (D x) / β - |C x| * |A x| / τ
  have hf := perelmanPotential_contMDiff n hτ hu hpos
  have hq : Continuous q := (normGradSqFun_contMDiff g hf).continuous
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hz : Continuous z := (contMDiff_laplacian_leviCivita g hf).continuous.sub hq
  have hA : Continuous A := (hf.continuous.sub continuous_const).sub continuous_const
  have hC : Continuous C :=
    (((continuous_const.mul hz).add hf.continuous).sub continuous_const).sub continuous_const
  have hRic : Continuous (fun x => normSq0S g x 2 (metricRicciAt g x)) :=
    (Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hHess : Continuous (fun x => normSq0S g x 2 (hessTensorAt g f x)) :=
    (normSq_hessTensorAt_contMDiff g hf).continuous
  have hD : Continuous (fun x => normSq0S g x 2 (D x)) :=
    (normSq_ricciHessian_shift_contMDiff g hf (1 / (2 * τ))).continuous
  have hlower : Continuous lower :=
    ((continuous_const.mul ((hRic.add (continuous_const.mul (hq.pow 2))).add
      (continuous_const.mul hHess))).sub ((continuous_const.mul hD).div_const β)).sub
        ((hC.abs.mul hA.abs).div_const τ)
  have hU : Continuous U := (continuous_const.mul hRic).sub hR
  let Ds := metricRicci g + hessianSec (metricCov g) (metricCov_smooth g) f hf -
    (1 / (2 * τ)) • metricTensorField g
  have hDs (x : M) : Ds x = D x := by
    have hm : metricTensorField g x = metricTensor0S g x := by
      ext v
      simp only [metricTensorField_apply, metricTensor0S_apply]
    simp only [Ds, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
      ContMDiffSection.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      metricRicci_apply, hessianSec_eq_hessTensorAt, hm, D]
  have hinner : Continuous (fun x => inner0S g x 2 (metricRicciAt g x) (D x)) := by
    simpa only [metricRicci_apply, hDs] using (inner0S_contMDiff g (metricRicci g) Ds).continuous
  have hdiag : Continuous (fun x => D x (vec2 (gradientFun g f x) (gradientFun g f x))) := by
    have hh := TensorMultilinear.contMDiff_tensor0SField_apply Ds (fun _ => gradG g ⟨f, hf⟩)
    apply hh.continuous.congr
    intro x
    rw [hDs]
    change D x (fun _ => gradFun g f x) = D x (vec2 (gradientFun g f x) (gradientFun g f x))
    congr 1
    funext i
    simp only [vec2, ite_self, gradient_eq_gradFun]
  have hV : Continuous V := ((continuous_const.mul hinner).sub (continuous_const.mul hdiag)).add
    ((((continuous_const.mul (hq.add hR)).add hf.continuous).sub continuous_const).mul hz)
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable (fun x => u x * v x) μ :=
    (hu.continuous.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : (∫ x, u x * V x ∂μ) = ∫ x, u x * U x ∂μ := by
    apply sub_eq_zero.mp
    rw [← integral_sub (hi hV) (hi hU)]
    have hh := integral_density_ricci_hessian_soliton_identity g n hτ hu hpos W
    convert hh using 1
    apply integral_congr_ae
    filter_upwards with x
    have hRG : inner0S g x 2 (metricRicciAt g x) (metricTensor0S g x) = R x := by
      rw [inner0S_symm]
      rfl
    have hRD : inner0S g x 2 (metricRicciAt g x) (D x) =
        normSq0S g x 2 (metricRicciAt g x) +
        inner0S g x 2 (metricRicciAt g x) (hessTensorAt g f x) - R x / (2 * τ) := by
      dsimp only [D]
      rw [inner0S_sub_right, inner0S_add_right, inner0S_smul_right,
        ← normSq0S_eq_inner, hRG]
      ring
    dsimp only [V, U]
    rw [hRD]
    change u x * (2 * τ * (normSq0S g x 2 (metricRicciAt g x) +
      inner0S g x 2 (metricRicciAt g x) (hessTensorAt g f x) - R x / (2 * τ)) -
      2 * τ * D x (vec2 (gradientFun g f x) (gradientFun g f x)) +
      (-τ * (q x + R x) + f x - W) * z x) -
      u x * (2 * τ * normSq0S g x 2 (metricRicciAt g x) - R x) =
      u x * (2 * τ * inner0S g x 2 (metricRicciAt g x) (hessTensorAt g f x) -
        2 * τ * D x (vec2 (gradientFun g f x) (gradientFun g f x)) +
        (-τ * (q x + R x) + f x - W) * z x)
    field_simp [hτ.ne']
    ring
  change (∫ x, u x * lower x ∂μ) ≤ ∫ x, u x * U x ∂μ
  rw [← heq]
  apply integral_mono (hi hlower) (hi hV)
  intro x
  exact mul_le_mul_of_nonneg_left (scalar_soliton_source_ge_young g hf hτ hβ W x) (hpos x).le

end DifferentialGeometry.PDE.RicciFlow.Entropy
