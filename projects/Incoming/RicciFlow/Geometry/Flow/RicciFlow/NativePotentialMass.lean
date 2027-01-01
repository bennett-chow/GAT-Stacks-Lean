/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRicciTruncation

/-! # Physical mass from a bounded potential and log cutoffs -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A one-sided Laplacian bound yields integrability before taking a full integral. -/
def nativePotentialMassContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  IsFiniteMeasure μ →
    ∀ (L V : C^∞⟮I, M; ℝ⟯) (K C B : ℝ) (F : M → ℝ),
      (∀ x, 1 ≤ L x) → (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
      (∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
        ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x) →
      0 ≤ C → 0 ≤ B → (∀ x, V x ∈ Icc (0 : ℝ) B) →
      Continuous F → (∀ x, F x ∈ Icc 0 (C + ΔG g V x)) →
      Integrable F μ ∧ (∫ x, F x ∂μ) ≤ C * μ.real univ

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private cut_transfer from RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison

/-- First apply Green transfer on compact supports. Fatou then yields
both the global integrability and the bound with no cutoff loss. -/
theorem native_potential_mass (g : SmoothRiemannianMetric I M) :
    nativePotentialMassContract g := by
  unfold nativePotentialMassContract
  intro μ hμ L V K C B F hL hk hf hC hB hV hc hF
  let χ := logCut L
  have hs := logCut_support L hk
  have hχ (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  let u := fun j : ℕ => C * μ.real univ + B * (2 * K / ((j : ℝ) + 1))
  let P := fun j x => χ j x * F x
  have hi (j : ℕ) : Integrable (P j) μ ∧ (∀ᵐ x ∂μ, 0 ≤ P j x) ∧
      (∫ x, P j x ∂μ) ≤ u j := by
    have hp : Integrable (P j) μ :=
      Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
        ((χ j).contMDiff.continuous.mul hc) (hs j).mul_right
    have hd : Integrable (fun x => χ j x * ΔG g V x) μ :=
      Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
        ((χ j).contMDiff.continuous.mul (Δ_g_contMDiff g V).continuous) (hs j).mul_right
    refine ⟨hp, ae_of_all _ (fun x => mul_nonneg (hχ j x).1 (hF x).1), ?_⟩
    have hcmp := integral_mono hp ((integrable_const C).add hd) (fun x => by
      refine (mul_le_mul_of_nonneg_left (hF x).2 (hχ j x).1).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left hC (hχ j x).2) le_rfl)
    rw [integral_add' (integrable_const C) hd, integral_const, smul_eq_mul, mul_comm _ C] at hcmp
    have htr := cut_transfer g V (χ j) (hs j) (fun x => (hV x).1) (fun x => (hV x).2)
    exact hcmp.trans (add_le_add le_rfl (htr.trans
      (mul_le_mul_of_nonneg_left (lap_cost g L j (hs j) K hf).2 hB)))
  have ht : ∀ᵐ x ∂μ, Tendsto (fun j => P j x) atTop (𝓝 (F x)) := by
    filter_upwards [] with x
    change Tendsto (fun j => cutoff j (-L x) * F x) atTop (𝓝 (F x))
    simpa only [one_mul] using (tendsto_cutoff (-L x)).mul_const (F x)
  have he : Tendsto (fun j : ℕ => 2 * K / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hu : Tendsto u atTop (𝓝 (C * μ.real univ)) := by
    simpa only [mul_zero, add_zero] using (he.const_mul B).const_add (C * μ.real univ)
  have hl := (ENNReal.tendsto_ofReal hu).liminf_eq
  obtain ⟨hi', _, hle⟩ := mass_limit μ P F u hi ht (hl.trans_lt ENNReal.ofReal_lt_top)
  rw [hl, ENNReal.toReal_ofReal (mul_nonneg hC measureReal_nonneg)] at hle
  exact ⟨hi', hle⟩

end DifferentialGeometry.PDE.RicciFlow
end
