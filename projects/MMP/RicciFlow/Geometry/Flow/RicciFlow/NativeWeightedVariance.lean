/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProfileCost
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffVariance

/-! # Pointed variance from row-weighted gradient energy -/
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

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- Pass the compact inequality to smooth bounded functions. Only the
cutoff energy requires a bound in the unweighted physical measure. -/
def nativeWeightedVarianceContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (ν : Measure M) (K q : ℝ), IsFiniteMeasure ν → ν ≤ ENNReal.ofReal K • μ →
    (∀ h : Sc, HasCompactSupport h →
      ((∫ x, h x ^ 2 ∂ν) - (∫ x, h x ∂ν) ^ 2) / (2 * q) ≤ ∫ x, normGradSqFun g h x ∂ν) →
    ∀ χ : ℕ → Sc,
    (∀ j, HasCompactSupport (χ j) ∧ ∀ x, χ j x ∈ Icc 0 1) →
    (∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1)) →
    Tendsto (fun j => ∫ x, normGradSqFun g (χ j) x ∂μ) atTop (𝓝 0) →
    ∀ (v : Sc) (B : ℝ), 0 ≤ B → (∀ x, |v x| ≤ B) →
    Integrable (normGradSqFun g v) ν →
    ((∫ x, v x ^ 2 ∂ν) - (∫ x, v x ∂ν) ^ 2) / (2 * q) ≤ ∫ x, normGradSqFun g v x ∂ν

open private cut_variance_limit energy_under_cap cutoff_product from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffVariance

/-- The cap only transfers the cutoff energy. The energy of the observable
itself is integrated directly against the row. -/
theorem native_weighted_variance (g : SmoothRiemannianMetric I M) :
    nativeWeightedVarianceContract g := by
  unfold nativeWeightedVarianceContract
  intro μ ν K q hν hc hp χ hχ hlim heng v B hB hv hi
  have hd : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hc
  let d := fun j => normGradSqFun g (χ j)
  have ha (j : ℕ) := energy_under_cap g ν hc (χ j) (hχ j).1
  have hcost : Tendsto (fun j => ∫ x, d j x ∂ν) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => integral_nonneg (normGradSqFun_nonneg g (χ j)))
      (fun j => (ha j).2) ?_
    simpa only [mul_zero] using heng.const_mul (ENNReal.ofReal K).toReal
  let τ := normGradSqFun g v
  have ht : Tendsto (fun ε : ℝ => (1 + ε) ^ 3 * ∫ x, τ x ∂ν) (𝓝[>] 0)
      (𝓝 (∫ x, τ x ∂ν)) := by
    have hz : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero, one_pow, one_mul] using
      ((hz.const_add 1).pow 3).mul_const (∫ x, τ x ∂ν)
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε he
  refine cut_variance_limit g ν hc hp v τ hi (fun j => χ j * v)
    (fun j => (hχ j).1.mul_right) ?_ B ((1 + ε) ^ 3) ((1 + ε⁻¹) * B ^ 2)
    d (fun j => (ha j).1) hcost ?_
  · apply Eventually.filter_mono hd.ae_le
    filter_upwards [hlim] with x hx
    simpa only [one_mul] using! hx.mul_const (v x)
  intro j
  refine ae_of_all _ fun x => ?_
  have hx := normGradSqFun_nonneg g v x
  exact cutoff_product g (χ j) v x he.1 hB hx ((hχ j).2 x) fun _ =>
    ⟨hv x, le_mul_of_one_le_left hx (by nlinarith only [he.1])⟩

end DifferentialGeometry.PDE.RicciFlow
end
