/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMetricSource

/-! # Uniform control of the metric system on compact subsets -/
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

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

local notation "MetricB" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "FrameB" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- Build the physical system from its actual coefficients and
the first derivative estimates for the metric and inverse. -/
def nativeDiscMetricSystemContract (b : FrameB) : Prop :=
  ∀ (G : ℝ → E → MetricB) (s T : ℝ) (Ω : Set E), IsOpen Ω →
    ContDiffOn ℝ ∞ (Function.uncurry G) (Ioo s T ×ˢ Ω) →
    (∀ t ∈ Ioo s T, ∀ z ∈ Ω,
      (G t z).IsInvertible ∧ (∀ i v, G t z v (nativeDiscDual b i (G t z)) = b.repr v i) ∧
      (∃ e : FrameB, Matrix.of (fun i j => G t z (e i) (e j)) = 1) ∧
      HasDerivAt (fun r => G r z)
        ((∑ i, fderiv ℝ (fderiv ℝ (G t)) z (b i) (nativeDiscDual b i (G t z))) +
          nativeDiscMetricSource b (G t z, fderiv ℝ (G t) z)) t) →
    (∀ L : Set E, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L,
        (∀ u, ‖u‖ ^ 2 ≤ R * G t z u u ∧ G t z u u ≤ R * ‖u‖ ^ 2) ∧
        (G t z).IsInvertible ∧ ‖G t z‖ ≤ R ∧ ‖(G t z).inverse‖ ≤ R ∧
        ‖fderiv ℝ (G t) z‖ ≤ C ∧ ‖fderiv ℝ (fun p => (G t p).inverse) z‖ ≤ R ^ 2 * C) →
    nativeDiscJetSystem b (nativeDiscDual b) (nativeDiscMetricSource b) G G s T Ω
      {g : MetricB | g.IsInvertible}

open private metric_invertible from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection

private theorem dual_variation (G : E → MetricB) (z : E) (b : FrameB)
    (i : Fin (Module.finrank ℝ E)) (hs : ContDiffAt ℝ ∞ G z) (hi : (G z).IsInvertible)
    (B : ℝ) (hb : 0 ≤ B) (hd : ‖fderiv ℝ (fun p => (G p).inverse) z‖ ≤ B) :
    ‖fderiv ℝ (fun p => nativeDiscDual b i (G p)) z‖ ≤
      B * ‖(b.coord i).toContinuousLinearMap‖ := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let A := fun p => (G p).inverse
  let l := (b.coord i).toContinuousLinearMap
  have ha : ContDiffAt ℝ ∞ A z := hi.contDiffAt_map_inverse.comp z hs
  have he := ((ha.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) l z)).fderiv
  change ‖fderiv ℝ (fun p => A p l) z‖ ≤ B * ‖l‖
  rw [he]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  have hv : ‖fderiv ℝ A z u‖ ≤ B := by
    simpa only [hu, mul_one] using (fderiv ℝ A z).le_of_opNorm_le hd u
  simpa using (fderiv ℝ A z u).le_of_opNorm_le hv l

private theorem metric_increase {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X →L[ℝ] X →L[ℝ] ℝ) (R M : ℝ) (hr : 1 ≤ R) (hm : R ≤ M)
    (h : ∀ u, ‖u‖ ^ 2 ≤ R * g u u ∧ g u u ≤ R * ‖u‖ ^ 2) (u : X) :
    ‖u‖ ^ 2 ≤ M * g u u ∧ g u u ≤ M * ‖u‖ ^ 2 := by
  have h₀ : 0 ≤ g u u :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h u).1) (zero_lt_one.trans_le hr)
  exact ⟨(h u).1.trans (mul_le_mul_of_nonneg_right hm h₀),
    (h u).2.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩

/-- Work inside a compact subset of the invertible forms.
Only the norm bound and lower quadratic comparison are needed
for this compact range. The bounded inverse derivative controls
the total spatial variation of every principal direction. -/
theorem native_disc_metric_system (b : FrameB) : nativeDiscMetricSystemContract b := by
  intro G s T Ω ho hs he hbounds
  obtain ⟨hu, ha, hf, _⟩ := native_disc_metric_source b
  refine ⟨ho, hu, ha, hf, hs, ?_, ?_⟩
  · intro t ht z hz
    obtain ⟨hi, hd, _, hp⟩ := he t ht z hz
    exact ⟨hi, hd, hp⟩
  intro L hL hl σ hσ
  obtain ⟨R, C, hr, hc, h⟩ := hbounds L hL hl σ hσ
  let K := Metric.closedBall (0 : MetricB) R ∩ {g : MetricB | ∀ v, ‖v‖ ^ 2 ≤ R * g v v}
  have hk : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_right ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun v => isClosed_le continuous_const ?_
    exact continuous_const.mul
      ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)
  have hi : K ⊆ {g : MetricB | g.IsInvertible} := by
    intro g hg
    apply metric_invertible
    intro v hv
    have hp := lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)) (hg.2 v)
    exact pos_of_mul_pos_right hp (zero_le_one.trans hr)
  let D := ∑ i, ‖(b.coord i).toContinuousLinearMap‖
  let B := R ^ 2 * C
  have hb : 0 ≤ B := by unfold B; positivity
  have hm : R ≤ R + B * D := le_add_of_nonneg_right (by unfold D; positivity)
  refine ⟨K, hk, hi, R + B * D, hr.trans hm, ?_⟩
  intro t ht z hz
  obtain ⟨hord, hinv, hn, _, _, hvar⟩ := h t ht z hz
  have ht' : t ∈ Ioo s T := ⟨hσ.1.trans_le ht.1, ht.2⟩
  refine ⟨⟨by simpa using hn, fun u => (hord u).1⟩, metric_increase _ _ _ hr hm hord,
    (he t ht' z (hl hz)).2.2.1, ?_⟩
  intro i
  have hsm : ContDiffAt ℝ ∞ (G t) z :=
    (hs.contDiffAt ((isOpen_Ioo.prod ho).mem_nhds ⟨ht', hl hz⟩)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  refine (dual_variation _ z b i hsm hinv B hb hvar).trans ?_
  refine le_add_of_nonneg_of_le (zero_le_one.trans hr) (mul_le_mul_of_nonneg_left ?_ hb)
  exact Finset.single_le_sum (f := fun j => ‖(b.coord j).toContinuousLinearMap‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

end DifferentialGeometry.PDE.RicciFlow
end
