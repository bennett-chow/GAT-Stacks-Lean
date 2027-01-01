/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMeanLimit
import OriginalCommonSlopeSources

/-! # Terminal intrinsic means under an evaluation at the pole -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

/-- A terminal evaluation suffices on the regular locus. All
constants in the conclusion are independent of the test and pole. -/
def nativeRegularMeanContract {D : RealTimeInterval}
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
    ∀ (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W)
      (τ E₀ : ℝ → M → ℝ) (n : ℝ), 0 ≤ n → CanonicalKahler.Hermitian h →
    nativeUniformOpenLog S a T W →
    (∀ t ∈ Ioo a T, CanonicalKahlerPotential.IsKahler (g t) ∧
      (∀ᵐ x ∂ν t, x ∈ (W : Set M)) ∧ Integrable (τ t) (ν t) ∧
      (∀ x : W, τ t x = nativeMixedTrace ((g t).restrictOpen W) h x) ∧
      nativeJointTraceBound t T n B ν (E₀ t) τ) →
    ∀ (f : M → ℝ) (C L : ℝ), 0 ≤ C → (∀ x, |f x| ≤ C) →
      (∀ x y : W, edist (f x) (f y) ≤ riemannianEDistOf h x y) →
      Tendsto (fun t => ∫ x, f x ∂ν t) (𝓝[<] T) (𝓝 L) →
      ∀ s ∈ Ioo a T, |(∫ x, f x ∂ν s) - L| ≤
        4 * (16 * (n + B * (T - a) / 2) + (d + 2 * B * (T - a))) * Real.sqrt (T - s)

open private openHermitian from OriginalIntrinsicTestsSources

/-- On a single proper interval a common cap suffices. It disappears
before the first dyadic step is used at a different scale. -/
theorem native_regular_mean {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRegularMeanContract S := by
  intro hS a T B K m P g μ k ρ ν F d hν hslab hF he hB hsharp W h τ E₀ n hn hh ho
    hdata f C L hC hf hl hL s hs
  let R := d + 2 * B * (T - a)
  have hR : 0 ≤ R := by
    have ha := sub_pos.mpr (hs.1.trans hs.2)
    unfold R d
    positivity
  let H := fun t => ∫ x, f x ∂ν t
  let A := fun t => ∫ x, τ t x ∂ν t
  have ha (t) (ht : t ∈ Ioo a T) : 0 ≤ A t := by
    obtain ⟨hg, hW, _, hτ, _⟩ := hdata t ht
    apply integral_nonneg_of_ae
    filter_upwards [hW] with x hx
    rw [hτ ⟨x, hx⟩]
    exact (native_hermitian_trace _ h (openHermitian _ W hg.1) hh ⟨x, hx⟩).1
  refine native_trace_moment a T n B R L ν E₀ τ H hn hB hR
    (fun t ht => (hdata t ht).2.2.2.2) ha hL ?_ s hs
  intro r hr b
  have hrb : r < b := by unfold b; linarith only [hr.2]
  have hbt : b < T := by unfold b; linarith only [hr.2]
  have hlog : nativeOpenLogSlab S W b (b - r) := by
    obtain ⟨Z, J, hZ, hcomp, hΔ⟩ := ho
    refine ⟨Z, J, hZ, hcomp, ?_⟩
    intro u hu
    rw [sub_sub_cancel]
    exact hΔ (r + u) ⟨by linarith only [hr.1, hu.1], by linarith only [hu.2, hbt]⟩
  let K' := K / (T - b) ^ m
  have hc (t) (ht : t ∈ Icc r b) : IsProbabilityMeasure (ν t) ∧
      ν t ≤ ENNReal.ofReal K' • μ t ∧ (∀ᵐ x ∂ν t, x ∈ (W : Set M)) ∧
      CanonicalKahlerPotential.IsKahler (g t) ∧ Integrable (τ t) (ν t) ∧
      ∀ x : W, τ t x = nativeMixedTrace ((g t).restrictOpen W) h x := by
    have ht' : t ∈ Ioo a T := ⟨hr.1.trans_le ht.1, ht.2.trans_lt hbt⟩
    obtain ⟨hg, hW, hi, htau, _⟩ := hdata t ht'
    refine ⟨hν.1 _ ⟨ht'.1.le, ht'.2⟩, ?_, hW, hg, hi, htau⟩
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [he t ht'] with x hx
    apply ENNReal.ofReal_le_ofReal
    rw [← hx]
    have hu := (((hF.2.2 r b hr.1 hrb hbt).1.2.2.1 (b - t)
      ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩).2.2 x).1
    simpa only [sub_sub_cancel] using hu
  obtain ⟨v, e, hv, hlim, htr⟩ := native_common_trials S W h hh r b hrb hlog
    ν τ K' hc f C hC hf hl
  have hi : IntegrableOn A (Ioc r b) :=
    (hdata r hr).2.2.2.2.2.2.1.mono_set (fun _ hx => ⟨hx.1, hx.2.trans_lt hbt⟩)
  refine native_mean_limit r b (T - r) R A
    (fun j => ∫ x, v j x ∂ν r) (fun j => ∫ x, v j x ∂ν b) e (H r) (H b) hrb hi hlim
    (htr r (left_mem_Icc.mpr hrb.le)).1 (htr b (right_mem_Icc.mpr hrb.le)).1 ?_
  intro j
  have he' : IntegrableOn (fun _ => e j) (Ioc r b) := integrableOn_const measure_Ioc_lt_top.ne
  exact native_compact_mean S hS a T B K m P k ρ hν hslab hF he hB hsharp r hr (v j)
    (fun t => 16 * A t + e j) (hv j) ((hi.const_mul 16).add he')
    (fun t ht => (htr t (Ioc_subset_Icc_self ht)).2 j)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_regular_mean))

end DifferentialGeometry.PDE.RicciFlow
end
