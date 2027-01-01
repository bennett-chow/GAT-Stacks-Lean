/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingKernel

/-! # Residual equations in the chosen parameter space -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open MvPolynomial

/-- On the fixed minor locus every local parametrization satisfying
the selected equations through a common zero satisfies all equations. -/
def nativeDiscMarkingResidualContract : Prop :=
  ∀ {n m k : ℕ} (V : Set (Fin n → ℂ)) (P : Fin m → MvPolynomial (Fin n) ℂ)
    (s : Fin k → Fin m) (t : Fin k → Fin n),
    V = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) →
    Ideal.span (Set.range P) = MvPolynomial.vanishingIdeal ℂ V →
    let J := Matrix.of fun i l => MvPolynomial.pderiv l (P i)
    (∀ y ∈ V, ∀ i l, MvPolynomial.eval y
      (J.submatrix (Fin.cons i s) (Fin.cons l t)).det = 0) →
    ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
      (G : D → Fin n → ℂ), G 0 ∈ V → MvPolynomial.eval (G 0) (J.submatrix s t).det ≠ 0 →
      ContDiffAt ℂ 2 G 0 → (∀ᶠ z in 𝓝 (0 : D), ∀ i, MvPolynomial.eval (G z) (P (s i)) = 0) →
      ∀ᶠ z in 𝓝 (0 : D), G z ∈ V ∧ MvPolynomial.eval (G z) (J.submatrix s t).det ≠ 0

open private affine_minors polynomial_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal
open private border_direction direction_sum from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceBorder
open private finite_rows_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceRows
open private residual_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceDisc

private lemma fixed_rows_bound {n m k : ℕ} (V : Set (Fin n → ℂ))
    (P : Fin m → MvPolynomial (Fin n) ℂ) (s : Fin k → Fin m) (t : Fin k → Fin n)
    (hs : Ideal.span (Set.range P) = vanishingIdeal ℂ V) (a : Fin n → ℂ) :
    let J := Matrix.of fun i l => pderiv l (P i)
    let Q := fun y i => eval y (P i)
    (∀ y ∈ V, ∀ i l, eval y (J.submatrix (Fin.cons i s) (Fin.cons l t)).det = 0) →
    eval a (J.submatrix s t).det ≠ 0 →
    ∃ C : ℝ, ∀ᶠ y in 𝓝 a, eval y (J.submatrix s t).det ≠ 0 ∧
      ∀ v, (∀ i, fderiv ℂ Q y v (s i) = 0) →
        ‖fderiv ℂ Q y v‖ ≤ C * ‖Q y‖ * ‖v‖ := by
  intro J Q hv hn
  let B := fun i l => (J.submatrix (Fin.cons i s) (Fin.cons l t)).det
  have hb (i : Fin m) (l : Fin n) : B i l ∈ Ideal.span (Set.range P) := by
    rw [hs]
    exact mem_vanishingIdeal_iff.mpr fun y hy => hv y hy i l
  choose R hR using fun i l =>
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin n) ℂ)).mp (hb i l)
  let W := fun y i l b => eval y (R i l b)
  have hw : Continuous W := continuous_pi fun i => continuous_pi fun l =>
    continuous_pi fun b => (polynomial_smooth (R i l b)).continuous
  let D := fun y => eval y (J.submatrix s t).det
  have hd : ContinuousAt D a := (polynomial_smooth _).continuous.continuousAt
  let δ := ‖D a‖ / 2
  let M := ‖W a‖ + 1
  have hp : 0 < ‖D a‖ := norm_pos_iff.mpr hn
  have hδ : 0 < δ := half_pos hp
  refine ⟨(n : ℝ) * m * M / δ, ?_⟩
  filter_upwards [hd.norm.eventually (lt_mem_nhds (half_lt_self hp)),
    hw.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))] with y hy hy'
  refine ⟨norm_pos_iff.mp (hδ.trans hy), ?_⟩
  intro v h
  refine finite_rows_bound (W y) v (Q y) (fderiv ℂ Q y v) (D y) δ M hδ hy.le hy'.le ?_
  intro i
  let A := Matrix.of fun i l => fderiv ℂ Q y (Pi.single l 1) i
  have hzero (j) : ∑ l, v l * A (s j) l = 0 :=
    (direction_sum (fderiv ℂ Q y) v (s j)).symm.trans (h j)
  have he : (A.submatrix s t).det = D y := affine_minors P y s t
  rw [← he, direction_sum (fderiv ℂ Q y) v i]
  refine (border_direction A s t i v hzero).trans ?_
  refine Finset.sum_congr rfl fun l _ => congrArg (v l * ·) ?_
  refine (affine_minors P y (Fin.cons i s) (Fin.cons l t)).trans ?_
  change eval y (B i l) = ∑ b, eval y (R i l b) * eval y (P b)
  rw [← hR i l]
  simp only [_root_.map_sum, smul_eq_mul, map_mul]

/-- The bordered minors control the derivative of the entire
residual on the same selected chart, so its zero at the center persists. -/
theorem native_disc_marking_residual : nativeDiscMarkingResidualContract := by
  intro n m k V P s t hx hs J hv D _ _ _ G hG hn hg hsel
  let Q := fun y i => eval y (P i)
  have he (y) : y ∈ V ↔ Q y = 0 := by
    rw [hx, ← hs, zeroLocus_span]
    constructor
    · exact fun h => funext fun i => h _ (Set.mem_range_self i)
    rintro h p ⟨i, rfl⟩
    exact congrFun h i
  have hq : ContDiff ℂ 2 Q := contDiff_pi.mpr fun i => polynomial_smooth (P i)
  obtain ⟨C, hc⟩ := fixed_rows_bound V P s t hs (G 0) hv hn
  have ha := hg.continuousAt.eventually hc
  let B := ‖fderiv ℂ G 0‖ + 1
  have hb : 0 < B := by unfold B; positivity
  have hd : ∀ᶠ z in 𝓝 (0 : D), ‖fderiv ℂ G z‖ < B :=
    (hg.fderiv_right (m := 1) (by decide)).continuousAt.norm.eventually
      (gt_mem_nhds (by unfold B; exact lt_add_one _))
  have hz : ∀ᶠ z in 𝓝 (0 : D), (Q ∘ G) z = 0 := by
    apply residual_zero (Q ∘ G) 0 (|C| * B) ((he _).mp hG)
    filter_upwards [hg.eventually (by decide), hd, ha, hsel.eventually_nhds] with z hgz hdz haz hsz
    have dg := hgz.differentiableAt (by decide)
    have dq := hq.differentiable (by decide) (G z)
    have dc := dq.comp z dg
    refine ⟨dc, ?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hzero (i) : fderiv ℂ (Q ∘ G) z v (s i) = 0 := by
      have h : (fun w => (Q ∘ G) w (s i)) =ᶠ[𝓝 z] fun _ => 0 := hsz.mono fun _ h => h i
      exact (DFunLike.congr_fun (fderiv_apply dc (s i)) v).symm.trans
        (DFunLike.congr_fun (h.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℂ) _ _).fderiv) v)
    rw [fderiv_comp z dq dg] at hzero ⊢
    refine (haz.2 (fderiv ℂ G z v) hzero).trans ?_
    calc
      _ ≤ |C| * ‖Q (G z)‖ * (B * ‖v‖) := mul_le_mul
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
        ((fderiv ℂ G z).le_of_opNorm_le hdz.le v) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [Function.comp_apply]; ring
  exact (hz.and ha).mono fun _ h => ⟨(he _).mpr h.1, h.2.1⟩

end DifferentialGeometry.PDE.RicciFlow
end
