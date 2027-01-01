/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLimitTests

/-! # Terminal convergence of affine potential currents -/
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

/-- Fixed physical tests suffice for the full terminal filter of
the canonical potential currents in an affine class. -/
def nativeDiscLimitCurrentContract (h : SmoothRiemannianMetric II M) : Prop :=
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let ν := riemannianVolumeMeasure II M h
  IsCompact (univ : Set M) → ∀ (A B : Form E M 2) (T : ℝ)
    (F : ℝ → M → ℝ) (P : M → ℝ), 0 < T → Integrable P ν →
    (∀ t ∈ Ioo 0 T, Integrable (F t) ν) →
    (∀ q : M → ℝ, Integrable q ν →
      Tendsto (fun t => ∫ x, F t x * q x ∂ν) (𝓝[<] T) (𝓝 (∫ x, P x * q x ∂ν))) →
    let θ := fun t : ℝ => A + (t / T) • (B - A)
    ∀ {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
      (η : Form E M m),
      Tendsto (fun t => currentValue jPullbackSmooth b hm (θ t) (F t) η) (𝓝[<] T)
        (𝓝 (currentValue jPullbackSmooth b hm B P η))

open DifferentialGeometry.DifferentialForm (wedge add_wedge smul_wedge)

/-- The affine wedge term is continuous at T. For the other
term evaluate the fixed test density in the reference volume. -/
theorem native_disc_limit_current (h : SmoothRiemannianMetric II M) :
    nativeDiscLimitCurrentContract h := by
  unfold nativeDiscLimitCurrentContract
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  intro ν hc A B T F P ht hp hf hq θ n m b hm η
  have hv (τ : Form E M (n * 2)) : VanishesOff τ univ :=
    fun x hx => (hx (mem_univ x)).elim
  let σ := castForm hm (formDdc jPullbackSmooth η)
  have hs : IsTestForm σ := ⟨univ, hc, hv σ⟩
  have hi : Integrable (formDensity h b σ) ν :=
    integrable_formDensity_of_vanishesOff h b σ hc (hv σ)
  have hl : Tendsto (fun t => weightedTopIntegral b (F t) σ) (𝓝[<] T)
      (𝓝 (weightedTopIntegral b P σ)) := by
    rw [weightedTopIntegral_eq_integral h hp.locallyIntegrable b σ hs]
    apply (hq _ hi).congr'
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht'
    exact (weightedTopIntegral_eq_integral h (hf t ht').locallyIntegrable b σ hs).symm
  let I := fun γ : Form E M 2 =>
    topIntegral b (castForm (show 2 + m = n * 2 by omega) (wedge γ η))
  have he (t : ℝ) : I (θ t) = I A + (t / T) * I (B - A) := by
    dsimp only [I, θ]
    rw [DifferentialForm.add_wedge, DifferentialForm.smul_wedge, castForm_add,
      castForm_smul,
      topIntegral_add b _ _ hc hc (hv _) (hv _), topIntegral_smul]
  have ht' : θ T = B := by
    simp only [θ, div_self ht.ne', one_smul]
    abel
  have hb : Tendsto (fun t => I (θ t)) (𝓝[<] T) (𝓝 (I B)) := by
    have hcont : Continuous (fun t => I (θ t)) := by
      simp_rw [he]
      exact continuous_const.add ((continuous_id.div_const T).mul continuous_const)
    have hlim := hcont.continuousAt.continuousWithinAt (x := T) (s := Iio T)
    simpa only [ContinuousWithinAt, ht'] using hlim
  exact hb.add hl

end DifferentialGeometry.PDE.RicciFlow
end
