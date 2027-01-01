/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMeanFlux
import OriginalDyadicMomentSources

/-! # Compact increments against the actual conjugate density -/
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

/-- Integrated first-order bound for a compact test on the earlier
half of the remaining interval. Both the test and its majorant are
chosen after the pole and the time interval. -/
def nativeCompactMeanContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B K m : ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (ρ : ℝ → Sc),
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    let F := fun t => normGradSqFun (g t) (fun x => Real.log (ρ t x))
    let d : ℝ := Module.finrank ℝ E
    nativeFixedPoleHeat a T ν P →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    nativeFisherFamily S a T B K m ρ → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    0 ≤ B → (∀ t ∈ Ioo a T, Integrable (F t) (ν t) ∧
      (T - t) * (∫ x, F t x ∂ν t) ≤ d / 2 + B * (T - t)) →
    ∀ s ∈ Ioo a T,
      let b := (s + T) / 2
      ∀ (v : Sc) (J : ℝ → ℝ), HasCompactSupport v → IntegrableOn J (Ioc s b) →
        (∀ t ∈ Ioc s b, Integrable (normGradSqFun (g t) v) (ν t) ∧
          (∫ x, normGradSqFun (g t) v x ∂ν t) ≤ J t) →
        Real.sqrt (T - s) * |(∫ x, v x ∂ν b) - ∫ x, v x ∂ν s| ≤
          (∫ t in Ioc s b, J t) + (d + 2 * B * (T - a)) * (b - s)

/-- Integrate the flux of the same spatial test throughout the
first half of the remaining time. -/
theorem native_compact_mean {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompactMeanContract S := by
  intro hS a T B K m P g μ k ρ ν F d hν hslab hF he hB hsharp s hs b v J hv hj hgrad
  have hsb : s < b := by unfold b; linarith only [hs.2]
  have hbt : b < T := by unfold b; linarith only [hs.2]
  have hq := sub_pos.mpr hs.2
  let R := d + 2 * B * (T - a)
  let A := fun t => ∫ x, -ΔG (g t) v x ∂ν t
  have hweak := (native_weak_conjugate S hS a T ν P hν hslab (fun _ => v) (tsupport v)
    (v.contMDiff.comp contMDiff_snd).contMDiffOn hv (fun _ => Subset.rfl)).1
    s b hs.1.le hsb hbt
  have ha : IntegrableOn A (Ioc s b) ∧ (∫ t in Ioc s b, A t) =
      (∫ x, v x ∂ν b) - ∫ x, v x ∂ν s := by
    simpa only [deriv_const, zero_sub] using hweak
  have hr : IntegrableOn (fun _ => R) (Ioc s b) := integrableOn_const measure_Ioc_lt_top.ne
  change _ ≤ (∫ t in Ioc s b, J t) + R * (b - s)
  rw [← ha.2]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.sqrt_nonneg _)).trans ?_
  rw [← integral_const_mul, mul_comm R, ← smul_eq_mul, ← Real.volume_real_Ioc_of_le hsb.le,
    ← setIntegral_const, ← integral_add hj hr]
  apply setIntegral_mono_on (ha.1.abs.const_mul _) (hj.add hr) measurableSet_Ioc
  intro t ht
  have ht' : t ∈ Ioo a T := ⟨hs.1.trans ht.1, ht.2.trans_lt hbt⟩
  obtain ⟨hi, hb⟩ := hsharp t ht'
  have h0 : 0 ≤ ∫ x, F t x ∂ν t := integral_nonneg (normGradSqFun_nonneg _ _)
  have hscale : T - s ≤ 2 * (T - t) := by unfold b at ht; linarith only [ht.2]
  have hcap : (T - s) * (∫ x, F t x ∂ν t) ≤ R := by
    unfold R
    linarith only [hb, mul_le_mul_of_nonneg_right hscale h0,
      mul_le_mul_of_nonneg_left (sub_le_sub_left ht'.1.le T) hB]
  have hcut : hasRowCutoffs (g t) (ρ t) := by
    have h := ((hF.2.2 s t hs.1 ht.1 ht'.2).2.1 0
      (left_mem_Icc.mpr (sub_nonneg.mpr ht.1.le))).2.2
    simpa only [sub_zero] using h
  have : IsProbabilityMeasure (ν t) := hν.1 t ⟨ht'.1.le, ht'.2⟩
  have hl : Integrable (ΔG (g t) v) (ν t) :=
    (Δ_g_contMDiff (g t) v).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_divergence_g _ (hasCompactSupport_grad_g _ v hv))
  exact (native_mean_flux (g t) (k t) (ρ t) v (T - s) R hq (he t ht')
    (fun x => ((hF.2.1 t ht').2 x).1.1) hcut (hgrad t ht).1 hi hl hcap).trans
    (add_le_add (hgrad t ht).2 le_rfl)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_compact_mean))

end DifferentialGeometry.PDE.RicciFlow
end
