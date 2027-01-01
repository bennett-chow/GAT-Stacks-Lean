/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenConnected

/-! # Noncollapse for the actual terminal completion -/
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

/-- Apply the physical completion estimate with the same Sobolev
constant as on the proper flow. The power is twice the real dimension. -/
def nativeDiscEndMassContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] {D : RealTimeInterval}
    (flow : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (a T B q A : ℝ),
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    IsSolutionOn flow → a < T → 0 ≤ B → 1 < q → 0 < A →
    q / (q - 1) = Module.finrank ℝ F → Ico a T ⊆ D.regular →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ flow.scalar t x) →
    IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, F) Y (flow.family.metric a)) →
    ∀ (W : TopologicalSpace.Opens Y) (hT : SmoothRiemannianMetric 𝓘(ℝ, F) W),
      nativeTerminalMetricLimit flow T W hT → nativeUniformOpenLog flow a T W →
      letI : MeasurableSpace W := borel W
      letI : BorelSpace W := ⟨rfl⟩
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) W.isOpen)
      (∀ u : W → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ u → HasCompactSupport u →
        let ν := riemannianVolumeMeasure 𝓘(ℝ, F) W hT
        (∫ x, |u x| ^ (2 * q) ∂ν) ^ (1 / q) ≤
          A * ((∫ x, normGradSqFun hT u x ∂ν) + ∫ x, u x ^ 2 ∂ν)) →
      ∀ [PreconnectedSpace W],
        let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
        let : PseudoMetricSpace W := hT.toPseudoMetricSpace
        let : MeasurableSpace (UniformSpace.Completion W) := borel _
        let ν := riemannianVolumeMeasure 𝓘(ℝ, F) W hT
        let μ := Measure.map (fun x : W => (x : UniformSpace.Completion W)) ν
        let c := Real.rpow (5 * A) (-(q / (q - 1))) * Real.rpow 2 (-(2 * q / (q - 1) ^ 2))
        IsFiniteMeasure ν ∧ CompactSpace (UniformSpace.Completion W) ∧
          μ univ = ν univ ∧ 0 < c ∧
          ∀ (y : UniformSpace.Completion W) (r : ℝ), 0 < r → r ≤ 1 →
            ENNReal.ofReal (c * r ^ (2 * Module.finrank ℝ F)) ≤
              μ (Metric.eball y (ENNReal.ofReal r))

open private open_domination terminal_cutoffs from
  RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalCompletion

/-- The terminal cutoff limit gives noncollapse directly for the
pushforward, with no choice of an approximating regular center. -/
theorem native_disc_end_mass : nativeDiscEndMassContract := by
  intro F _ _ _ Y _ _ _ _ _ D flow a T B q A hs ha hb hq hA hd hr hR hv W hT hm ho
    σ hsob hp lo pm mb ν μ c
  obtain ⟨Ω, hΩ, hdom⟩ := open_domination flow hs hb hr
    (fun t ht => hR t ⟨ht.1.le, ht.2⟩) hv W
  obtain ⟨hν, χ, hc, hχ, hlim, he⟩ := terminal_cutoffs flow ha W hm ho Ω hdom
  obtain ⟨hcomp, hmass, hball⟩ :=
    Geometry.Measure.compact_intrinsic_completion_of_ae_core_sobolev
      (I := 𝓘(ℝ, F)) hT hA hq χ hc hχ hlim he hsob
  refine ⟨hν, hcomp, hmass, ?_, ?_⟩
  · exact mul_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) hA) _)
      (Real.rpow_pos_of_pos (by norm_num) _)
  intro y r hpos hr'
  have hpow : 2 * q / (q - 1) = ((2 * Module.finrank ℝ F : ℕ) : ℝ) := by
    rw [mul_div_assoc, hd, Nat.cast_mul, Nat.cast_ofNat]
  have h := hball y r hpos hr'
  have he' : Real.rpow r (2 * q / (q - 1)) = r ^ (2 * Module.finrank ℝ F) := by
    rw [hpow]
    exact Real.rpow_natCast r _
  rw [he'] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow
end
