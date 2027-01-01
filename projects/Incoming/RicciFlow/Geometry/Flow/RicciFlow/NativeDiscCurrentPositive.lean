/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCurrentCut
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrentOriginal

/-! # Positivity under bounded same-class approximation -/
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

/-- A common height bound for the shifted smooth approximants
gives positivity of the original current in the physical
almost-everywhere limit. -/
def nativeDiscCurrentPositiveContract (h : SmoothRiemannianMetric II M) : Prop :=
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let ν := riemannianVolumeMeasure II M h
  IsCompact (univ : Set M) → ∀ (A : Form E M 2) (F : M → ℝ) (B d : ℝ)
    (U : ℝ → C^∞⟮II, M; ℝ⟯), IsPhysicalL1Loc h F →
    (∀ a ∈ Ioc (0 : ℝ) 1, (∀ y, |U a y - d| ≤ B) ∧
      IsSemipositive11 (A + manifoldDdc J (U a) (U a).contMDiff)) →
    (∀ᵐ y ∂ν, Tendsto (fun a => U a y - d) (𝓝[>] 0) (𝓝 (F y))) →
    ∀ {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2),
      IsComplexOriented b → ComplexManifold.PotentialCurrent.Original.IsCurrentPsh
        jPullbackSmooth b hm A F

open DifferentialGeometry.DifferentialForm (wedge)

private lemma smooth_test [SecondCountableTopology M]
    (hc : IsCompact (univ : Set M)) (A : Form E M 2)
    (u : C^∞⟮II, M; ℝ⟯) (d : ℝ)
    (hu : IsSemipositive11 (A + manifoldDdc J u u.contMDiff))
    {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (hb : IsComplexOriented b) (hmp : m = 2 * (n - 1))
    (η : Form E M m) (hs : IsStronglyPositive (castForm hmp η)) :
    0 ≤ currentValue jPullbackSmooth b hm A (fun x => u x - d) η := by
  let w : C^∞⟮II, M; ℝ⟯ := u + ⟨fun _ => -d, contMDiff_const⟩
  have he : manifoldDdc J w w.contMDiff = manifoldDdc J u u.contMDiff := by
    have h := manifoldDdc_add J u.contMDiff (contMDiff_const (c := -d)) w.contMDiff
    rw [manifoldDdc_const, add_zero] at h
    exact h
  have hp := PositiveIntegral.topIntegral_wedge_nonneg_of_isSemipositive11 hm b hb hu hmp hs
  rw [DifferentialForm.add_wedge, castForm_add,
    topIntegral_add b _ _ hc hc (vanishesOff_univ _) (vanishesOff_univ _)] at hp
  change 0 ≤ currentValue jPullbackSmooth b hm A w η
  unfold currentValue
  rw [weightedTopIntegral_castForm_formDdc_eq_smooth jPullbackSmooth b hm w η hc
    (vanishesOff_univ η), he]
  exact hp

/-- For each fixed positive test the physical density of
its complex Hessian gives an integrable majorant. Pass the
inequality for the smooth corrections through that pairing. -/
theorem native_disc_current_positive (h : SmoothRiemannianMetric II M) :
    nativeDiscCurrentPositiveContract h := by
  unfold nativeDiscCurrentPositiveContract
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  intro ν hc A F B d U hf hu he n m b hm hb hmp η _ hs
  let σ := castForm hm (formDdc jPullbackSmooth η)
  have ht : IsTestForm σ := ⟨univ, hc, vanishesOff_univ _⟩
  let q := formDensity h b σ
  have hi : Integrable q ν :=
    integrable_formDensity_of_vanishesOff h b σ hc (vanishesOff_univ _)
  let V := fun a y => U a y - d
  have hv (a : ℝ) : Continuous (V a) := (U a).contMDiff.continuous.sub continuous_const
  have hq : Tendsto (fun a => ∫ y, V a y * q y ∂ν) (𝓝[>] 0)
      (𝓝 (∫ y, F y * q y ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => B * ‖q y‖)
      (Eventually.of_forall fun a => (hv a).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      ?_ (hi.norm.const_mul B) ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
      refine ae_of_all _ fun y => ?_
      rw [norm_mul, Real.norm_eq_abs (V a y)]
      exact mul_le_mul_of_nonneg_right ((hu a ha).1 y) (norm_nonneg _)
    filter_upwards [he] with y hy
    exact hy.mul_const (q y)
  have hw : Tendsto (fun a => weightedTopIntegral b (V a) σ) (𝓝[>] 0)
      (𝓝 (weightedTopIntegral b F σ)) := by
    rw [weightedTopIntegral_eq_integral h hf b σ ht]
    apply hq.congr'
    exact Eventually.of_forall fun a =>
      (weightedTopIntegral_eq_integral h (isPhysicalL1Loc_of_continuous h (hv a)) b σ ht).symm
  unfold currentValue
  apply ge_of_tendsto (tendsto_const_nhds.add hw)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
  exact smooth_test hc A (U a) d (hu a ha).2 b hm hb hmp η hs

end DifferentialGeometry.PDE.RicciFlow
end
