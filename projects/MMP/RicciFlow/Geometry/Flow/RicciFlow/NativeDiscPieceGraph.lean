/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceEquation

/-! # Small ball mass from moving normalized tangent charts -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- At each nearby smooth center the same finite measure dominates
the volume in a normalized tangent chart. The chart radius may vary. -/
def nativeDiscPieceGraph {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] (S K : Set N) (x : N) : Prop :=
  ∃ (μ : Measure N) (j : ℕ) (v : N → Fin j → N),
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ S) ∧ 0 < j ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ᵐ z ∂μ, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[S] x,
      ∃ (G : EuclideanSpace ℂ (Fin j) → N) (L : EuclideanSpace ℂ (Fin j) →ₗᵢ[ℝ] N)
        (W : Set (EuclideanSpace ℂ (Fin j))) (ρ : EuclideanSpace ℂ (Fin j) → ℝ),
        W ∈ 𝓝 0 ∧ Measurable G ∧ G 0 = y ∧ HasFDerivAt G L.toContinuousLinearMap 0 ∧
        ContinuousAt ρ 0 ∧ ρ 0 = 1 ∧
        Measure.map G ((volume.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z))) ≤ μ) ∧
    nativeDiscCompactGreen μ v S K

/-- One lower density constant for the piece, with the limit in
radius following the choice of the center. -/
def nativeDiscPieceGraphContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] [BorelSpace N] (S K : Set N) (x : N),
    nativeDiscPieceGraph S K x → nativeDiscPieceMeasure S K x

private lemma chart_ball_mass {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] [BorelSpace N] {j : ℕ} {μ : Measure N} [IsFiniteMeasure μ]
    {G : EuclideanSpace ℂ (Fin j) → N} (L : EuclideanSpace ℂ (Fin j) →ₗᵢ[ℝ] N)
    {W : Set (EuclideanSpace ℂ (Fin j))} {ρ : EuclideanSpace ℂ (Fin j) → ℝ}
    (hw : W ∈ 𝓝 0) (hm : Measurable G) (hg : HasFDerivAt G L.toContinuousLinearMap 0)
    (hc : ContinuousAt ρ 0) (hρ : ρ 0 = 1)
    (hμ : Measure.map G ((volume.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z))) ≤ μ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      1 / 2 * volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin j)) (1 / 2)) *
        t ^ (2 * j) ≤ μ.real (Metric.ball (G 0) t) := by
  have hnb : ∀ᶠ z in 𝓝 0, z ∈ W ∧ 1 / 2 ≤ ρ z ∧ dist (G z) (G 0) ≤ 2 * ‖z‖ := by
    filter_upwards [hw, hc.eventually (le_mem_nhds (show 1 / 2 < ρ 0 by rw [hρ]; norm_num)),
      hg.isLittleO.bound zero_lt_one] with z hz hr hd
    refine ⟨hz, hr, ?_⟩
    simp only [sub_zero, one_mul, LinearIsometry.coe_toContinuousLinearMap] at hd
    rw [dist_eq_norm]
    exact (norm_le_norm_sub_add (G z - G 0) (L z)).trans (by rw [L.norm_map]; linarith)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp hnb
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with t ht htδ
  have ht₀ : 0 < t := ht
  have ht' : t < δ := htδ
  let D := Metric.ball (0 : EuclideanSpace ℂ (Fin j)) (t * (1 / 2))
  have hD (z) (hz : z ∈ D) : z ∈ W ∧ 1 / 2 ≤ ρ z ∧ G z ∈ Metric.ball (G 0) t := by
    have hz' := Metric.mem_ball.mp hz
    obtain ⟨ha, hb, hd⟩ := hsmall (show dist z 0 < δ by linarith)
    rw [dist_zero_right] at hz'
    exact ⟨ha, hb, Metric.mem_ball.mpr (by linarith)⟩
  have hmass : ENNReal.ofReal (1 / 2) * volume D ≤ μ (Metric.ball (G 0) t) := by
    refine le_trans ?_ (hμ (Metric.ball (G 0) t))
    rw [Measure.map_apply hm measurableSet_ball]
    refine le_trans ?_ (measure_mono (show D ⊆ G ⁻¹' Metric.ball (G 0) t from
      fun z hz => (hD z hz).2.2))
    rw [withDensity_apply _ (show MeasurableSet D from measurableSet_ball),
      Measure.restrict_restrict_of_subset (show D ⊆ W from fun z hz => (hD z hz).1),
      ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal (hD z hz).2.1
  have h := ENNReal.toReal_mono (measure_ne_top μ _) hmass
  dsimp only [D] at h
  rw [Measure.addHaar_ball_mul_of_pos volume _ ht₀, finrank_real_of_complex,
    finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (pow_nonneg ht₀.le _)] at h
  unfold Measure.real
  exact (by ring : _ = 1 / 2 * (t ^ (2 * j) *
    (volume (Metric.ball (0 : EuclideanSpace ℂ (Fin j)) (1 / 2))).toReal)).le.trans h

/-- Each normalized tangent chart supplies a ball of half the given
radius and at least half the Euclidean density. -/
theorem native_disc_piece_graph : nativeDiscPieceGraphContract := by
  intro N _ _ _ _ S K x h
  obtain ⟨μ, j, v, hf, ha, hj, hm, hv, hcharts, hg⟩ := h
  refine ⟨μ, j, 1 / 2 * volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin j)) (1 / 2)),
    v, hf, ha, hj, ?_, hm, hv, ?_, hg⟩
  · exact mul_pos (by norm_num) (ENNReal.toReal_pos
      (Metric.measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne)
  filter_upwards [hcharts] with y hy
  obtain ⟨G, L, W, ρ, hw, hm', rfl, hd, hc, hρ, hμ⟩ := hy
  exact chart_ball_mass L hw hm' hd hc hρ hμ

end DifferentialGeometry.PDE.RicciFlow
end
