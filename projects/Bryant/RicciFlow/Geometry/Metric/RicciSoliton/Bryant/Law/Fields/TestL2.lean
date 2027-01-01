/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.MeasurableFrame
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestEnergy
import Mathlib.MeasureTheory.Function.L2Space

/-! # The actual weighted square-integrable value and derivative of a test field

Components multiplied by `exp(f/2)` live in the ordinary volume-based
Euclidean-valued `L²` spaces. The norm identities identify these realizations
with the intrinsic weighted mass and connection energy.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint.MeasurableTangentFrame

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  (F : MeasurableTangentFrame g) (f : C^∞⟮I₄, M; ℝ⟯) {Ω : Set M}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem weighted_norm_sq {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : ℝ) (z : D) : ‖Real.exp (s/2) • z‖ ^ 2 = Real.exp s * ‖z‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq, ← Real.exp_add]
  congr 2
  ring

private theorem weighted_norm_inner {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (s : ℝ) (z w : D) : inner ℝ (Real.exp (s/2) • z) (Real.exp (s/2) • w) =
      Real.exp s * inner ℝ z w := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

omit [T3Space M] [SigmaCompactSpace M] in
theorem coords_inner (x : M) (u v : TangentSpace I₄ x) :
    inner ℝ (F.coords x u) (F.coords x v) = g.inner x u v := by
  rw [PiLp.inner_apply, g_inner_eq_orthonormal_parseval_sum g x u v _ (F.orth x)]
  apply Finset.sum_congr rfl
  intro i _
  change g.inner x (F.vec i x) v * g.inner x (F.vec i x) u = _
  rw [g.symm x u (F.vec i x), mul_comm]

omit [T3Space M] [SigmaCompactSpace M] in
theorem homCoords_cov_inner (U V : Vec) (x : M) :
    inner ℝ (F.homCoords x ((LeviCivita g) U x)) (F.homCoords x ((LeviCivita g) V x)) =
      vectorDerivativePairing g U V x := by
  let A := (LeviCivita g) U x
  let B := (LeviCivita g) V x
  let L := (g.inner x).bilinearComp A B
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    ((orthonormal_basis_bilin_trace g x L _ (F.orth x)).trans
      (orthonormal_basis_bilin_trace g x L _ (smoothOrthoFrame_orthonormal_at_center g x)).symm)
  exact (PiLp.inner_apply (F.coords x (A (F.vec i x))) (F.coords x (B (F.vec i x)))).symm.trans
    (F.coords_inner x _ _)

theorem weightedCoords_memLp (V : Vec) (hV : HasCompactSupport V) :
    MemLp (fun x => Real.exp (f x / 2) • F.coords x (V x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => Real.exp (f x / 2) • F.coords x (V x)) μ :=
    ((Real.measurable_exp.comp (f.contMDiff.continuous.measurable.div_const 2)).smul
      (F.measurable_coords V)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [weighted_norm_sq, F.coords_norm_sq] using weighted_pairing_integrable g f V V hV

theorem weightedHomCoords_memLp (V : Vec) (hV : HasCompactSupport V) :
    MemLp (fun x => Real.exp (f x / 2) • F.homCoords x ((LeviCivita g) V x)) 2 μ := by
  have hm : AEStronglyMeasurable
      (fun x => Real.exp (f x / 2) • F.homCoords x ((LeviCivita g) V x)) μ :=
    ((Real.measurable_exp.comp (f.contMDiff.continuous.measurable.div_const 2)).smul
      (F.measurable_homCoords_cov V)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [weighted_norm_sq, F.homCoords_cov_norm_sq] using weighted_energy_integrable g f V V hV

/-- Weighted values in the ordinary `L²` space of the Riemannian volume. -/
def valueL2 (V : dirichletTestFields Ω) : Lp (EuclideanSpace ℝ ι) 2 μ :=
  (F.weightedCoords_memLp f V.val (dirichletTestFields_hasCompactSupport V)).toLp _

/-- Weighted covariant derivatives in the ordinary `L²` space of the Riemannian volume. -/
def derivL2 (V : dirichletTestFields Ω) : Lp (EuclideanSpace ℝ (ι × ι)) 2 μ :=
  (F.weightedHomCoords_memLp f V.val (dirichletTestFields_hasCompactSupport V)).toLp _

theorem inner_valueL2 (U V : dirichletTestFields Ω) :
    inner ℝ (F.valueL2 f U) (F.valueL2 f V) =
      ∫ x, Real.exp (f x) * g.inner x (U.val x) (V.val x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(F.weightedCoords_memLp f _ (dirichletTestFields_hasCompactSupport U)).coeFn_toLp,
    (F.weightedCoords_memLp f _ (dirichletTestFields_hasCompactSupport V)).coeFn_toLp] with x hx hy
  rw [valueL2, valueL2, hx, hy, weighted_norm_inner, F.coords_inner]

theorem inner_derivL2 (U V : dirichletTestFields Ω) :
    inner ℝ (F.derivL2 f U) (F.derivL2 f V) = vectorDirichletForm g f Ω U V := by
  rw [L2.inner_def, vectorDirichletForm_apply]
  apply integral_congr_ae
  filter_upwards
    [(F.weightedHomCoords_memLp f _ (dirichletTestFields_hasCompactSupport U)).coeFn_toLp,
    (F.weightedHomCoords_memLp f _ (dirichletTestFields_hasCompactSupport V)).coeFn_toLp]
    with x hx hy
  rw [derivL2, derivL2, hx, hy, weighted_norm_inner, F.homCoords_cov_inner]

end BryantBlueprint.MeasurableTangentFrame
