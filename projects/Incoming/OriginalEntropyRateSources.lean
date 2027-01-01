/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyRate
import OriginalSolitonActionSources

/-! # Physical entropy rates on the actual row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

/-- The uniform constant is chosen before the clock and pole. -/
def nativeRowEntropyRateContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ t ∈ D.regular,
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure II M g
    ∀ (k : Lp ℝ 2 μ) (ρ : Sc) (B : ℝ), 0 ≤ B → (∀ x, -B ≤ S.scalar t x) →
    ⇑ρ =ᵐ[μ] k → (∀ x, ρ x ∈ Ioc 0 K) → (∫ x, ρ x ∂μ) = 1 →
    let ν := nativeRowMeasure μ k
    let F := normGradSqFun g (fun y => Real.log (ρ y))
    Integrable F ν → Integrable (S.scalar t) ν →
    ∀ (χ : ℕ → Sc) (a : ℕ → ℝ), (∀ j, HasCompactSupport (χ j)) →
    (∀ j x, χ j x ∈ Icc 0 1) → (∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) →
    Tendsto a atTop (𝓝 0) →
    (∀ j, (∫ x, normGradSqFun g (χ j) x ∂μ) ≤ a j) →
    let R := fun j => ∫ x, nativeEntropyRate g ρ (χ j) x ∂μ
    let A := ∫ x, F x ∂ν
    let U := ∫ x, S.scalar t x ∂ν
    Tendsto R atTop (𝓝 (A + U)) ∧ ∀ j, |R j| ≤ 2 * A + U + 2 * B + C * a j

open private log_bound cutD cutD_integrable from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
open private fisher_log_grad fisher_reweight from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- The rate uses the same normalized row as the curvature and Fisher integrals. -/
theorem native_row_entropy_rate {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRowEntropyRateContract S := by
  intro hS K
  obtain ⟨C, hC, hl⟩ := log_bound K
  refine ⟨C, hC, ?_⟩
  intro t ht g μ k ρ B hB hs he hb hm ν F hF hR χ a hc hu hx ha hd R A U
  have hp (x) : 0 < ρ x := (hb x).1
  obtain ⟨hi, hf⟩ := fisher_reweight μ k he hp F
  have heF : (fun x => ρ x * F x) = rowFisherDensity g ρ := fisher_log_grad g ρ hp
  rw [heF] at hi hf
  obtain ⟨hj, hr⟩ := fisher_reweight μ k he hp (S.scalar t)
  let G := fun x => rowFisherDensity g ρ x + ρ x * S.scalar t x
  have hfi := hi.mp hF
  have hri := hj.mp hR
  have hg : Integrable G μ := hfi.add hri
  have hsum : (∫ x, G x ∂μ) = A + U := by
    unfold G
    rw [integral_add hfi hri, ← hf, ← hr]
  have hiD (j) : Integrable (nativeEntropyRate g ρ (χ j)) μ := by
    have hj' : nativeEntropyRate g ρ (χ j) = -cutD g ρ (χ j) := by
      funext x
      simp only [Pi.neg_apply, nativeEntropyRate, cutD, ← mul_neg, neg_sub]
    rw [hj']
    exact (cutD_integrable S hS ht ρ (χ j) hp (hc j)).neg
  obtain ⟨htend, hbound⟩ := native_entropy_rate g ρ C hp hC (fun x => hl _ (hb x)) hfi hg
    χ a hc hu hx ha hd hiD
  refine ⟨?_, fun j => (hbound j).trans ?_⟩
  · rw [← hsum]
    exact htend
  have hρ : Integrable ρ μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hm)
  have hupp : (∫ x, |G x| ∂μ) ≤ (∫ x, G x + 2 * B * ρ x ∂μ) := by
    apply integral_mono hg.abs (hg.add (hρ.const_mul _))
    intro x
    have hnn : 0 ≤ rowFisherDensity g ρ x :=
      mul_nonneg (inv_nonneg.mpr (hp x).le) (metric_inner_self_nonneg g x _)
    change |G x| ≤ G x + 2 * B * ρ x
    unfold G
    rw [abs_le]
    constructor <;> nlinarith only [hnn, mul_le_mul_of_nonneg_left (hs x) (hp x).le,
      mul_nonneg hB (hp x).le]
  rw [integral_add hg (hρ.const_mul _), integral_const_mul, hm, hsum] at hupp
  change (∫ x, |G x| ∂μ) + (∫ x, rowFisherDensity g ρ x ∂μ) + C * a j ≤ _
  have heq : A = ∫ x, rowFisherDensity g ρ x ∂μ := hf
  linarith only [hupp, heq]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_row_entropy_rate))

end DifferentialGeometry.PDE.RicciFlow
end
