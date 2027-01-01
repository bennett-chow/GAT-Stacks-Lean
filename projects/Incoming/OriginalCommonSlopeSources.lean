/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCommonSlope
import OriginalMeanFluxSources

/-! # A common compact sequence and a vanishing cost -/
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

/-- The physical cap may depend on the slab. All clocks share
the same compact tests and the same additive errors. -/
def nativeCommonTrialsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    CanonicalKahler.Hermitian h → ∀ s b : ℝ, s < b →
    nativeOpenLogSlab S W b (b - s) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (ν : ℝ → Measure M) (τ : ℝ → M → ℝ) (K : ℝ),
    (∀ t ∈ Icc s b, IsProbabilityMeasure (ν t) ∧
      ν t ≤ ENNReal.ofReal K • μ t ∧ (∀ᵐ x ∂ν t, x ∈ (W : Set M)) ∧
      CanonicalKahlerPotential.IsKahler (g t) ∧ Integrable (τ t) (ν t) ∧
      ∀ x : W, τ t x = nativeMixedTrace ((g t).restrictOpen W) h x) →
    ∀ (f : M → ℝ) (C : ℝ), 0 ≤ C → (∀ x, |f x| ≤ C) →
    (∀ x y : W, edist (f x) (f y) ≤ riemannianEDistOf h x y) →
      ∃ (v : ℕ → Sc) (d : ℕ → ℝ), (∀ j, HasCompactSupport (v j)) ∧
        Tendsto d atTop (𝓝 0) ∧ ∀ t ∈ Icc s b,
          Tendsto (fun j => ∫ x, v j x ∂ν t) atTop (𝓝 (∫ x, f x ∂ν t)) ∧
          ∀ j, Integrable (normGradSqFun (g t) (v j)) (ν t) ∧
            (∫ x, normGradSqFun (g t) (v j) x ∂ν t) ≤ 16 * (∫ x, τ t x ∂ν t) + d j

open private openHermitian from OriginalIntrinsicTestsSources
open private energy_under_cap cutoff_product from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffVariance

/-- One terminal smoothing per cutoff suffices at all the source times.
The error is allowed to depend on the density cap on this slab. -/
theorem native_common_trials {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCommonTrialsContract S := by
  intro W h hh s b _ hlog g μ ν τ K hc f C hC hf hl
  obtain ⟨χ, A, _, hA, ht, hχ⟩ := native_open_cut_sequence S W b (b - s) hlog
  let δ := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hd (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hd' : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v ha hv using fun j => native_common_slope W h f hl _ (hχ j).1
    (hχ j).2.1 (δ j) (hd j)
  let u := fun j => χ j * v j
  let B := C + 1
  let L := (1 + (1 : ℝ)⁻¹) * B ^ 2
  let R := (ENNReal.ofReal K).toReal
  have hB : 0 ≤ B := by unfold B; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hsup (j) (x) (hx : x ∈ tsupport (χ j)) : |v j x| ≤ B := by
    have hδ : δ j ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg j))
    have htri := abs_add_le (v j x - f x) (f x)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add ((ha j x hx).trans hδ) (hf x)).trans_eq (add_comm _ _))
  have hu (j) : HasCompactSupport (u j) := (hχ j).1.mul_right
  refine ⟨u, fun j => L * (R * A j), hu, ?_, ?_⟩
  · simpa only [mul_zero] using (hA.const_mul R).const_mul L
  intro t hst
  obtain ⟨hp, hcap, hW, hg, hi, he⟩ := hc t hst
  have hcomp (x : W) : 0 ≤ τ t x ∧ ∀ w : TangentSpace II x,
      h.inner x w w ≤ τ t x * ((g t).restrictOpen W).inner x w w := by
    rw [he x]
    exact native_hermitian_trace _ h (openHermitian _ W hg.1) hh x
  have hbound (j) : ∀ᵐ x ∂ν t, |u j x| ≤ B ∧
      normGradSqFun (g t) (u j) x ≤ 16 * τ t x + L * normGradSqFun (g t) (χ j) x := by
    filter_upwards [hW] with x hx
    have hn : 0 ≤ τ t x := (hcomp ⟨x, hx⟩).1
    have hz := cutoff_product (g t) (χ j) (v j) x zero_lt_one hB hn ((hχ j).2.2.1 x)
      (fun hy => ⟨hsup j x hy, hv j (g t) (τ t) (fun y => (hcomp y).1)
        (fun y => (hcomp y).2) x hy⟩)
    exact ⟨hz.1, hz.2.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hn) le_rfl)⟩
  constructor
  · refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun j => (u j).contMDiff.continuous.aestronglyMeasurable) (integrable_const _)
      (fun j => (hbound j).mono fun _ hx => hx.1) ?_
    filter_upwards [hW] with x hx
    have hz : Tendsto (fun j => v j x) atTop (𝓝 (f x)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hd'
      filter_upwards [(ht x hx).eventually_ne one_ne_zero] with j hj
      exact ha j x (subset_tsupport _ hj)
    simpa only [one_mul] using! (ht x hx).mul hz
  intro j
  have hue := (energy_under_cap (g t) (ν t) hcap (u j) (hu j)).1
  obtain ⟨hie, hcost⟩ := energy_under_cap (g t) (ν t) hcap (χ j) (hχ j).1
  have hgrad : (∫ x, normGradSqFun (g t) (χ j) x ∂μ t) ≤ A j := by
    have hk := ((hχ j).2.2.2 (t - s)
      ⟨sub_nonneg.mpr hst.1, sub_le_sub_right hst.2 s⟩).2.2.2
    rw [show b - (b - s) + (t - s) = t by ring] at hk
    exact hk
  refine ⟨hue, (integral_mono_ae hue ((hi.const_mul 16).add (hie.const_mul L))
    ((hbound j).mono fun _ hx => hx.2)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul 16) (hie.const_mul L), integral_const_mul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hcost.trans (mul_le_mul_of_nonneg_left hgrad ENNReal.toReal_nonneg)) hL)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_common_trials))

end DifferentialGeometry.PDE.RicciFlow
end
