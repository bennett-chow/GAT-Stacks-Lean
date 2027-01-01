/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRetainedHeatMass
import OriginalFisherActionSources

/-! # Uniform heat retention from the affine potential -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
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
local notation "II" => 𝓘(ℝ, E)

/-- One multiplier for the entire proper interval precedes all initial
times and heat data. No uniformity through the singular time is asserted. -/
def nativeRetentionFromGeometryContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α a r T B : ℝ) (φ v : ℝ → C^∞⟮II, M; ℝ⟯),
    α < a → a < r → r < T → 0 ≤ B → nativeAffinePotentialPath S α T φ v →
    (∀ t ∈ Icc a r, ∀ x, -B ≤ S.scalar t x) → nativeVarianceGeometry S α T →
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ s ∈ Ico a r,
      ∀ (U : ℝ → M → ℝ) (u : ℝ → C^∞⟮II, M; ℝ⟯) (N : ℝ), 0 ≤ N →
        ContinuousOn (fun p : ℝ × M => U p.1 p.2) (Icc s r ×ˢ univ) →
        nativeInteriorHeat S s T u → (∀ t ∈ Ioc s r, ∀ x, U t x = u t x) →
        (∀ t ∈ Icc s r, ∀ x, U t x ∈ Icc 0 N) →
        (∫ x, U s x ∂μ s) ≤ D₀ * ∫ x, U r x ∂μ r

/-- Fix the later proper clock first. The multiplier can then be
shared by all earlier sources on the prescribed interval. -/
theorem native_retention_from_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRetentionFromGeometryContract S := by
  intro hS α a r T B φ v hα ha hr hB hφ hsc hg μ
  obtain ⟨W, A, C, ha', hc, hw, hW⟩ :=
    native_frozen_multiplier S hS α a r T B φ v hα ha hr hB hφ hsc
  have hA : 0 < A := zero_lt_one.trans_le ha'
  refine ⟨Real.exp (C * (r - a)) * A, mul_pos (Real.exp_pos _) hA, ?_⟩
  intro s hs U u N hn hu ht he hb
  have hαs := hα.trans_le hs.1
  obtain ⟨hl, hcost, _⟩ := hg.2 s r hαs hs.2 hr
  obtain ⟨_, _, _, _, _, _, hfin, _⟩ := hl.2.2
  have hi : Icc s r ⊆ Ioo α T := fun _ h => ⟨hαs.trans_le h.1, h.2.trans_lt hr⟩
  have hreg : Ico s T ⊆ D.regular := fun _ h => hg.1 ⟨hαs.trans_le h.1, h.2⟩
  have hx : Real.exp (C * (r - s)) * A * (∫ x, U r x ∂μ r) ≤
      Real.exp (C * (r - a)) * A * ∫ x, U r x ∂μ r := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 r) hc)) hA.le)
      (integral_nonneg fun x => (hb r ⟨hs.2.le, le_rfl⟩ x).1)
  refine le_trans (native_retained_heat_mass S hS s r T A C hs.2 hr ha' hc hreg
    (hfin s ⟨le_rfl, hs.2.le⟩).1 (hfin r ⟨hs.2.le, le_rfl⟩).1 hcost W
    (hw.continuousOn.mono (prod_mono_left hi))
    (hw.mono (prod_mono_left (Ioo_subset_Ioo hαs.le le_rfl))) ?_ U u N hn hu ht he hb) hx
  intro t h x
  have hm : t ∈ Icc a r := ⟨hs.1.trans h.1, h.2⟩
  obtain ⟨h₁, h₂⟩ := hW t hm x
  refine ⟨h₁, ?_⟩
  intro χ hχ
  have hp := mul_nonneg (mul_nonneg (sq_nonneg (χ x)) (zero_le_one.trans h₁.1))
    (show 0 ≤ S.scalar t x + B by linarith only [hsc t hm x])
  refine le_trans ?_ (h₂ χ hχ)
  linarith only [hp]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_retention_from_geometry))

end DifferentialGeometry.PDE.RicciFlow
end
