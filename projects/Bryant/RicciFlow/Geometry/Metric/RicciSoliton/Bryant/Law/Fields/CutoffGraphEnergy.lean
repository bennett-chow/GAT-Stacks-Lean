/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CutoffGraph

/-! # The cutoff energy identity for the completed Sobolev graph -/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "D₄" => EuclideanSpace ℝ (ι × ι)
local notation "G" => Lp V₄ 2 μ × Lp D₄ 2 μ
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (F : MeasurableTangentFrame g) (f χ : C^∞⟮I₄, M; ℝ⟯) (hχ : HasCompactSupport χ)
  {Ω : Set M}

private theorem valueL2_ae (U : dirichletTestFields Ω) :
    F.valueL2 f U =ᵐ[μ] fun x => Real.exp (f x / 2) • F.coords x (U.val x) :=
  (F.weightedCoords_memLp f U.val (dirichletTestFields_hasCompactSupport U)).coeFn_toLp

private theorem derivL2_ae (U : dirichletTestFields Ω) :
    F.derivL2 f U =ᵐ[μ] fun x =>
      Real.exp (f x / 2) • F.homCoords x ((LeviCivita g) U.val x) :=
  (F.weightedHomCoords_memLp f U.val (dirichletTestFields_hasCompactSupport U)).coeFn_toLp

/-- The bounded multiplier agrees with multiplication of smooth test sections. -/
theorem cutGraph_test (U : dirichletTestFields Ω) :
    cutGraph F χ hχ (F.testGraphMap f Ω U) = F.testGraphMap f Ω (dirichletTestMul χ U) := by
  let V := dirichletTestMul χ U
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [cutoffL2_apply χ hχ (F.valueL2 f U), valueL2_ae F f U, valueL2_ae F f V]
      with x hx hu hv
    change cutoffL2 χ hχ (F.valueL2 f U) x = F.valueL2 f V x
    rw [hx, hu, hv]
    ext i
    change χ x * (Real.exp (f x/2) * g.inner x (F.vec i x) (U.val x)) =
      Real.exp (f x/2) * g.inner x (F.vec i x) (χ x • U.val x)
    rw [map_smul, smul_eq_mul]
    ring
  · apply Lp.ext
    let A := cutoffL2 χ hχ (F.derivL2 f U)
    let B := cutoffGradientL2 F χ hχ (F.valueL2 f U)
    filter_upwards [Lp.coeFn_add A B, cutoffL2_apply χ hχ (F.derivL2 f U),
      cutoffGradientL2_apply F χ hχ (F.valueL2 f U), derivL2_ae F f U,
      derivL2_ae F f V, valueL2_ae F f U] with x hx ha hb hu hv hu'
    change (A+B) x = F.derivL2 f V x
    rw [hx, Pi.add_apply, show A x = _ from ha, show B x = _ from hb, hu, hv, hu']
    ext ⟨i,j⟩
    let t := Real.exp (f x/2)
    change χ x * (t * g.inner x (F.vec j x) ((LeviCivita g) U.val x (F.vec i x))) +
      g.inner x (F.vec i x) (gradFun g χ x) * (t * g.inner x (F.vec j x) (U.val x)) =
      t * g.inner x (F.vec j x) ((LeviCivita g) V.val x (F.vec i x))
    rw [cov_dirichletTestMul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      inner_gradFun_right]
    change _ + mvfderiv I₄ χ x (F.vec i x) * _ = _
    ring

/-- The cutoff preserves the closed first Sobolev graph. -/
theorem cutGraph_mem {Z : G} (hZ : Z ∈ F.dirichletGraph f Ω) :
    cutGraph F χ hχ Z ∈ F.dirichletGraph f Ω := by
  obtain ⟨P, hP, ht⟩ := mem_closure_iff_seq_limit.mp hZ
  apply mem_closure_of_tendsto ((cutGraph_continuous F χ hχ).continuousAt.tendsto.comp ht)
  exact .of_forall fun n => by
    obtain ⟨U, hU⟩ := hP n
    exact ⟨dirichletTestMul χ U, (cutGraph_test F f χ hχ U).symm.trans (congrArg _ hU)⟩

private theorem norm_cutoffGradient_value_sq (U : dirichletTestFields Ω) :
    ‖cutoffGradientL2 F χ hχ (F.valueL2 f U)‖^2 =
      ∫ x, Real.exp (f x) * (g.inner x (gradFun g χ x) (gradFun g χ x) *
        g.inner x (U.val x) (U.val x)) ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoffGradientL2_apply F χ hχ (F.valueL2 f U), valueL2_ae F f U] with x hx hu
  rw [real_inner_self_eq_norm_sq, hx, euclideanOuter_norm_sq, F.coords_norm_sq, hu,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, F.coords_norm_sq]
  rw [show Real.exp (f x / 2) ^ 2 = Real.exp (f x) by
    rw [sq, ← Real.exp_add, add_halves]]
  ring

/-- IMS localization on the closure of compact tests. The equality applies
directly to weak solutions; every term is expressed in its value and first derivative. -/
theorem cutGraph_energy {Z : G} (hZ : Z ∈ F.dirichletGraph f Ω) :
    ‖(cutGraph F χ hχ Z).2‖^2 =
      inner ℝ Z.2 (cutGraph F (χ*χ) hχ.mul_left Z).2 + ‖cutoffGradientL2 F χ hχ Z.1‖^2 := by
  let L := fun Z : G => ‖(cutGraph F χ hχ Z).2‖ ^ 2
  let R := fun Z : G => inner ℝ Z.2 (cutGraph F (χ*χ) hχ.mul_left Z).2 +
    ‖cutoffGradientL2 F χ hχ Z.1‖^2
  have hL : Continuous L := (continuous_snd.comp (cutGraph_continuous F χ hχ)).norm.pow 2
  have hR : Continuous R := (continuous_snd.inner
    (continuous_snd.comp (cutGraph_continuous F (χ*χ) hχ.mul_left))).add
    (((cutoffGradientL2 F χ hχ).continuous.comp continuous_fst).norm.pow 2)
  apply closure_minimal (t := {Z | L Z = R Z}) _ (isClosed_eq hL hR) hZ
  rintro Z ⟨U, rfl⟩
  change ‖(cutGraph F χ hχ (F.testGraphMap f Ω U)).2‖^2 =
    inner ℝ (F.derivL2 f U) (cutGraph F (χ*χ) hχ.mul_left (F.testGraphMap f Ω U)).2 +
      ‖cutoffGradientL2 F χ hχ (F.valueL2 f U)‖^2
  rw [cutGraph_test, cutGraph_test, ← real_inner_self_eq_norm_sq, F.testGraphMap_apply,
    F.testGraphMap_apply, F.inner_derivL2, F.inner_derivL2, norm_cutoffGradient_value_sq]
  rw [vectorDirichletForm_apply, vectorDirichletForm_apply, ← integral_add
    (weighted_energy_integrable g f _ _ (dirichletTestFields_hasCompactSupport U))]
  · apply integral_congr_ae
    exact .of_forall fun x => by
      dsimp only
      rw [cutoff_energy_identity, mul_add]
  · let b := fun x => Real.exp (f x) * g.inner x (gradFun g χ x) (gradFun g χ x)
    have hb : Continuous b := (Real.continuous_exp.comp f.contMDiff.continuous).mul
      (vectorPairing g (gradG g χ) (gradG g χ)).contMDiff.continuous
    simpa only [← mul_assoc] using integrable_mul_vectorPairing g hb U.val U.val
      (dirichletTestFields_hasCompactSupport U)

end BryantBlueprint
