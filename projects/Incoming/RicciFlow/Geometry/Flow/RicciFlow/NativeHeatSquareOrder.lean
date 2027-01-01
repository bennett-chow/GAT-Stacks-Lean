/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactRowExtension

/-! # Comparison of a caloric square with heat of the square -/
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

/-- Jensen comparison on the open manifold for two given caloric paths. -/
def nativeHeatSquareOrderContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s b d K : ℝ, s < b → b < d → s ∈ D.regular → Ioo s d ⊆ D.regular →
    0 ≤ K → slabLogLaplacian S s (b - s) →
    (∀ t ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (S.family.metric t) x) →
    ∀ u v, nativeInteriorHeat S s d u → nativeInteriorHeat S s d v →
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s b ×ˢ (univ : Set M)) →
      ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc s b ×ˢ (univ : Set M)) →
      (∀ x, u s x ^ 2 ≤ v s x) →
      ∀ A B : ℝ, (∀ t ∈ Ioc s b, ∀ x, |u t x| ≤ A) → (∀ t ∈ Ioc s b, ∀ x, |v t x| ≤ B) →
      ∀ x, u b x ^ 2 ≤ v b x

open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private scalar_square from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation

/-- Compare the square directly without any mixed derivative at the source. -/
theorem native_heat_square_order {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeHeatSquareOrderContract S := by
  intro hS s b d K hsb hbd hs hr hK hl hR u v hu hv hc he h0 A B hA hB x
  let V := fun t => u t * u t + (-1 : ℝ) • v t
  have hi : Ioc s b ⊆ Ioo s d := fun _ h => ⟨h.1, h.2.trans_lt hbd⟩
  have hw : V b x ≤ 0 := by
    refine native_bounded_comparison S hS s b K (A ^ 2 + B) (Ioo s d) hsb hs hK
      isOpen_Ioo hr hi hl hR V ?_ ?_ ?_ ?_ ?_ x
    · exact (hc.mul hc).add (continuousOn_const.mul he)
    · exact (hu.1.mul hu.1).add (contMDiffOn_const.mul hv.1)
    · intro y
      change u s y * u s y + -1 * v s y ≤ 0
      linarith only [h0 y]
    · intro t ht y
      have ha := pow_le_pow_left₀ (abs_nonneg _) (hA t ht y) 2
      rw [sq_abs] at ha
      change u t y * u t y + -1 * v t y ≤ A ^ 2 + B
      linarith only [ha, (abs_le.mp (hB t ht y)).1]
    intro t ht y
    have hh := hu.2 t (hi ht) y
    have hd := (hh.mul hh).add ((hv.2 t (hi ht) y).const_mul (-1))
    change deriv (fun r => u r y * u r y + -1 * v r y) t ≤
      ΔG (S.family.metric t) (u t * u t + (-1 : ℝ) • v t) y
    erw [hd.deriv]
    rw [Δ_g_add, scalar_square, laplace_scale]
    have hn := metric_inner_self_nonneg (S.family.metric t) y
      (gradFun (S.family.metric t) (u t) y)
    linarith only [hn]
  change u b x * u b x + -1 * v b x ≤ 0 at hw
  linarith only [hw]

end DifferentialGeometry.PDE.RicciFlow
end
