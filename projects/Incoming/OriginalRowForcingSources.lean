/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowForcing
import OriginalRowMeasureSources

/-! # Frozen proper endpoint estimate -/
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

/-- F vanishes at b and its residual is bounded below by W minus m.
A spatially constant correction at the initial time is retained. -/
def nativeFrozenForcingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (a T : ℝ) (ν : ℝ → Measure M)
    (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) : Prop :=
  IsSolutionOn S → nativeFixedPoleHeat a T ν P →
  ∀ s b d m B : ℝ, a ≤ s → s < b → b < d → d ≤ T →
    nativeForcingSlab S s b d → nativeForcingHeat S s b d P →
    ∀ F W : ℝ → C^∞⟮I, M; ℝ⟯, nativeBoundedTrial s b d F → nativeBoundedTrial s b d W →
    (∀ x, F b x = 0) →
    (∀ r ∈ Ioc s b, ∀ x,
      W r x - m ≤ deriv (fun t => F t x) r - ΔG (S.family.metric r) (F r) x) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x,
      |deriv (fun t => W t x) r - ΔG (S.family.metric r) (W r) x| ≤ C) →
      let A := fun r => ∫ x, W r x ∂ν r
      ContinuousOn A (Icc s b) ∧ IntervalIntegrable A volume s b ∧
      (∫ x, F s x + B * (b - s) ^ 2 ∂ν s) + (∫ r in s..b, A r) ≤
        m * (b - s) + B * (b - s) ^ 2

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem
open private heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison

/-- Add the compensating drift before testing. Use the endpoint mass
at the proper clock b and retain the entire initial expectation. -/
theorem native_frozen_forcing {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) :
    nativeFrozenForcingContract S a T ν P := by
  intro hS hν s b d m B hs hsb hbd hd hg hp F W hf hw hend hl hc
  let Y := fun r => F r + ContMDiffMap.const (m * (r - s))
  have ht : b < T := hbd.trans_le hd
  have hi : IsProbabilityMeasure (ν s) := hν.1 s ⟨hs, hsb.trans ht⟩
  have hj : IsProbabilityMeasure (ν b) := hν.1 b ⟨hs.trans hsb.le, ht⟩
  obtain ⟨L, hL⟩ := hf.2.2
  have hy : nativeBoundedTrial s b d Y := by
    refine ⟨hf.1.add (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn,
      hf.2.1.add (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const)).contMDiffOn,
      L + |m| * (b - s), ?_⟩
    intro r hr x
    change |F r x + m * (r - s)| ≤ _
    refine (abs_add_le _ _).trans (add_le_add (hL r hr x) ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) (abs_nonneg _)
  have hh : ∀ r ∈ Ioc s b, ∀ x,
      W r x ≤ deriv (fun t => Y t x) r - ΔG (S.family.metric r) (Y r) x := by
    intro r hr x
    have hv := heat_slice_dt isOpen_Ioo hf.2.1 ⟨hr.1, hr.2.trans_lt hbd⟩ x
    have hder : deriv (fun t => Y t x) r = deriv (fun t => F t x) r + m * 1 :=
      (hv.add (((hasDerivAt_id' r).sub_const s).const_mul m)).deriv
    rw [hder]
    unfold Y
    rw [Δ_g_add, Δ_g_const]
    linarith only [hl r hr x]
  have he := native_smooth_forcing S a T ν P hS hν s b d hs hsb hbd hd hg hp Y W hy hw hh hc
  refine ⟨he.1, he.2.1, ?_⟩
  have h0 : (∫ x, Y s x ∂ν s) = ∫ x, F s x ∂ν s := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => show F s x + m * (s - s) = F s x by simp
  have h1 : (∫ x, Y b x ∂ν b) = m * (b - s) := by
    change (∫ x, F b x + m * (b - s) ∂ν b) = _
    simp [hend]
  have hF : Integrable (F s) (ν s) := (integrable_const L).mono'
    (F s).contMDiff.continuous.aestronglyMeasurable
    (ae_of_all _ (hL s (left_mem_Icc.mpr hsb.le)))
  have h := he.2.2
  rw [h0, h1] at h
  rw [integral_add hF (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith only [h]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_frozen_forcing))

end DifferentialGeometry.PDE.RicciFlow
end
