/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingWeights

/-! # Smooth weighted distance averages at one common scale -/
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

/-- For every allowed smoothing law and pole, smooth the actual distance
in each marked chart before weighting. The margin depends only on the radii. -/
def nativeDiscMarkingAveragesContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [MeasurableSpace F] [BorelSpace F]
    {W : Type*} [PseudoMetricSpace W] [CompactSpace (UniformSpace.Completion W)]
    (ρ : Measure F) [Measure.IsAddHaarMeasure ρ] {l : ℕ}
    (w : Fin l → Y → ℝ) (χ : Fin l → Y → F) (y : Fin l → F) (s : Fin l → ℝ)
    (S : Fin l → Set F) (G : Fin l → F → W),
    (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (w i) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (χ i) ∧
      (∀ x ∈ tsupport (w i), χ i x ∈ Metric.ball (y i) (s i / 2)) ∧
      IsOpen (S i) ∧ ContinuousOn (G i) (S i)) →
    ∀ r : ℝ, 0 < r → (∀ i, r < s i / 2) →
    ∀ (law : Measure F) (C : ℝ), nativeDiscLaw ρ law C → ∀ z : UniformSpace.Completion W,
      let u := fun i => (S i).indicator (fun x => dist z (G i x : UniformSpace.Completion W))
      let a := fun i x => ∫ b, u i (χ i x + r • b) ∂law
      (∀ i, (∀ x ∈ tsupport (w i), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (a i) x) ∧
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => w i x * a i x)) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => ∑ i, w i x * a i x)

open Metric UniformSpace

/-- The compact completion bounds the unsmoothed distance. On each closed
weight support the translated averaging operator is evaluated strictly in
its smooth domain. Away from the support the whole product vanishes locally. -/
theorem native_disc_marking_averages : nativeDiscMarkingAveragesContract := by
  intro E _ _ Y _ _ F _ _ _ _ _ W _ _ ρ _ l w χ y s S G h r hr hs law C hlaw z u a
  have hlocal (i : Fin l) (x : Y) (hx : x ∈ tsupport (w i)) :
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (a i) x := by
    obtain ⟨_, hχ, hb, ho, hg⟩ := h i
    obtain ⟨hm, ⟨M, _, hm'⟩, _⟩ := native_chart_distance (S i) (G i) ho hg z
    have hfin : IsFiniteMeasure (ρ.restrict (ball (y i) (s i))) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have hi : IntegrableOn (u i) (ball (y i) (s i)) ρ :=
      Integrable.of_bound hm.aestronglyMeasurable M
        (ae_of_all _ fun q => (Real.norm_eq_abs _).trans_le (hm' q))
    let O := {p : F × ℂ | p.2 ≠ 0 ∧ dist p.1 (y i) + ‖p.2‖ < s i}
    have hO : IsOpen O := (isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_lt ((continuous_fst.dist continuous_const).add continuous_snd.norm)
        continuous_const)
    have hp : (χ i x, (r : ℂ)) ∈ O := by
      refine ⟨Complex.ofReal_ne_zero.mpr hr.ne', ?_⟩
      change dist (χ i x) (y i) + ‖(r : ℂ)‖ < s i
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      linarith only [mem_ball.mp (hb x hx), hs i]
    have hs' : 0 < s i := by linarith only [hs i, hr]
    have hreg := (hlaw.2.2.2.2.2.2 (y i) (s i) (fun _ => 1) analyticOnNhd_const
      ⟨y i, mem_ball_self hs', one_ne_zero⟩).1 (u i) hm hi
    have hslice := (hreg.contDiffAt (hO.mem_nhds hp)).comp (χ i x)
      (show ContDiffAt ℝ ∞ (fun p : F => (p, (r : ℂ))) (χ i x) from
        contDiffAt_id.prodMk contDiffAt_const)
    have hsmooth : ContDiffAt ℝ ∞ (fun p => ∫ b, u i (p + r • b) ∂law) (χ i x) := by
      simpa only [Function.comp_def, Complex.coe_smul] using hslice
    exact (contMDiffAt_iff_contDiffAt.mpr hsmooth).comp x (hχ x)
  have hprod (i : Fin l) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => w i x * a i x) := by
    intro x
    by_cases hx : x ∈ tsupport (w i)
    · exact ((h i).1 x).mul (hlocal i x hx)
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (w i)).isOpen_compl.mem_nhds hx] with b hb
      exact (congrArg (fun t : ℝ => t * a i b) (image_eq_zero_of_notMem_tsupport hb)).trans
        (zero_mul _)
  exact ⟨fun i => ⟨hlocal i, hprod i⟩, ContMDiff.sum fun i _ => hprod i⟩

end DifferentialGeometry.PDE.RicciFlow
end
