/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ChartTopInputs

/-! # From the complex chart matrix to the physical volume of an implicit step -/

noncomputable section

open Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [SigmaCompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

local notation "I" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

open Matrix
open scoped Matrix ComplexOrder
local notation "d" => Module.finrank ℂ E
local notation "ι" => Fin d

omit [T2Space G] [SigmaCompactSpace G] in
/-- Polarize after transposing the chart matrix. In the given basis the
matrix of the coordinate map is the identity, even in dimension zero. -/
theorem chart_top (g : SmoothRiemannianMetric I G) : ChartTop g := by
  intro x e H pos pair
  let A := e.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  let b := fun v w : E => g.inner x v w
  have hs (v w) : b v w = b w v := g.symm x v w
  have ha (v w u) : b (v + w) u = b v u + b w u := by
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L u)
      (map_add (g.inner x) (show TangentSpace I x from v) w)
  have he (v) : b v v = (star (A v) ⬝ᵥ ((2 : ℂ) • Hᵀ) *ᵥ A v).re := by
    change g.inner x v v = _
    rw [pair v, Matrix.chartValue, star_star, smul_mulVec, dotProduct_smul,
      dotProduct_mulVec _ Hᵀ, vecMul_transpose, dotProduct_comm (H *ᵥ star (A v))]
    simp [A]
  have hid : Matrix.of (fun i j => A (e j) i) = 1 := by
    ext i j
    simp [A, Matrix.one_apply, eq_comm]
  have hg : MixedTrace.metricGram g x (complexRealBasis (E := E) e) =
      realBlock ((2 : ℂ) • Hᵀ) := by
    have h := real_pair_matrix b hs ha A (pos.isHermitian.transpose.smul
      (show IsSelfAdjoint (2 : ℂ) by simp [IsSelfAdjoint])) he e
    dsimp only at h
    rw [hid, conjTranspose_one, one_mul, mul_one] at h
    exact h
  rw [kltCoefficient, hg, real_block_det, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), det_smul, det_transpose, norm_mul, norm_pow,
    Matrix.topCoefficient, Complex.re_eq_norm.mpr pos.det_pos.le, Fintype.card_fin]
  simp only [Complex.norm_ofNat]
  ring

/-- Pass from one prescribed slice to another regular output in the same
chart model. Only the reference speed and intrinsic volume ratio need
to be measurable. -/
theorem chart_top_volume {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [T2Space S] [BorelSpace S] (C : RegularMassChart G S d)
    (h g : SmoothRiemannianMetric I G) : ChartTopVolume C h g := by
  intro Λ V _ _ A σ μ r P m model frame u ru v rv hu pair
  let ρ := riemannianVolumeDensity h g
  have hρ : Measurable (fun x => ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff h g).continuous.measurable
  have hk : kahlerVolume g = (kahlerVolume h).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
    unfold kahlerVolume
    rw [riemannianVolumeMeasure_eq_withDensity h g, ← withDensity_mul _ hρ measurable_const,
      ← withDensity_mul _ measurable_const hρ, mul_comm]
  have hs : Measurable (fun x => ENNReal.ofReal (Real.exp (C.volumeSpeed r u x / 2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
      ((frame.ratio u ru.1 ru.2.1).div_const (2 : ℝ))).measurable
  have mv := (central_prescribed_measure model frame rv
    (D := C.volumeSpeed r v) (fun _ => rfl)).2
  rw [mv, hk, hu, ← withDensity_mul _ hs hρ]
  apply congrArg (fun w => μ.withDensity w)
  funext x
  obtain ⟨e, eu, ev⟩ := pair x
  have hp : 0 < ρ x := riemannianVolumeDensity_pos h g x
  have ratio := klt_log_speed e h g x (R := 1) one_pos
  rw [one_mul, div_one, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hp,
    chart_top h x e _ (ru.2.1 x) eu, chart_top g x e _ (rv.2.1 x) ev, mul_assoc] at ratio
  have eq := mul_left_cancel₀ (by positivity : (2 : ℝ) ^ d ≠ 0) ratio
  have pu : 0 < (C.spatialMatrix u x).topCoefficient :=
    mul_pos (by positivity) (Complex.lt_def.mp (ru.2.1 x).det_pos).1
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    RegularMassChart.volumeSpeed, ← eq,
    Real.log_mul pu.ne' hp.ne', add_sub_right_comm]
  rw [mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero,
    Real.exp_add, Real.exp_log hp]

end MMPCheck.Projective
end
