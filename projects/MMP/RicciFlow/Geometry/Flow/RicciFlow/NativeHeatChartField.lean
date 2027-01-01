/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartHeatGradient

/-! # Equivalence between intrinsic and chart heat on an open locus -/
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

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Connection
local notation "Y" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "P" => ℝ × Y

/-- The equivalence is pointwise on the chart. No ambient global smoothness is required. -/
def nativeHeatChartFieldContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (J : Set ℝ) (α : M) (O : Set Y) (V : Set M),
    IsOpen J → J ⊆ D.regular → IsOpen O → O ⊆ Chart.chartTargetEuclid (I := I) α →
    IsOpen V →
    let κ := scalarHeatChartInverse (I := I) α
    MapsTo κ O V →
    let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) α p.2
    let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) α i j p.2
    ∀ u : ℝ → M → ℝ, (∀ t ∈ J, ContMDiffOn I 𝓘(ℝ) ∞ (u t) V) →
      let w := fun p : P => u p.1 (κ p.2)
      ContDiffOn ℝ ∞ w (J ×ˢ O) →
      ∀ t ∈ J, ∀ y ∈ O,
        nativeChartHeatResidual ρ A w (t, y) = 0 ↔
          HasDerivAt (fun r => u r (κ y))
            (laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) (κ y)) t

open private chart_weighted_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation

section Slice
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma field_spatial_fderiv {f : ℝ × Z → ℝ} {t : ℝ} {y : Z}
    (hf : DifferentiableAt ℝ f (t, y)) (v : Z) :
    fderiv ℝ (fun z => f (t, z)) y v = fderiv ℝ f (t, y) (0, v) := by
  have h := hf.hasFDerivAt.comp y ((hasFDerivAt_const (c := t) y).prodMk (hasFDerivAt_id y))
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L => L v) h.fderiv

private lemma field_time_deriv {f : ℝ × Z → ℝ} {t : ℝ} {y : Z}
    (hf : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun r => f (r, y)) (fderiv ℝ f (t, y) (1, 0)) t := by
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

private lemma field_flux_slice {J : Set ℝ} {O : Set Z}
    (hJ : IsOpen J) (hO : IsOpen O) {w B : ℝ × Z → ℝ}
    (hw : ContDiffOn ℝ 2 w (J ×ˢ O)) (hB : ContDiffOn ℝ 1 B (J ×ˢ O))
    {t : ℝ} {y : Z} (ht : t ∈ J) (hy : y ∈ O)
    (i j : Z) :
    fderiv ℝ (fun q => B q * fderiv ℝ w q (0, i)) (t, y)
      (0, j) =
      fderiv ℝ (fun z => B (t, z) * fderiv ℝ (fun z => w (t, z)) z
        i) y j := by
  have hG : ContDiffOn ℝ 1 (fun q => B q * fderiv ℝ w q (0, i)) (J ×ˢ O) :=
    hB.mul ((hw.fderiv_of_isOpen (hJ.prod hO) (by norm_num)).clm_apply contDiffOn_const)
  rw [← field_spatial_fderiv ((hG.contDiffAt ((hJ.prod hO).mem_nhds ⟨ht, hy⟩)).differentiableAt
    (by norm_num))]
  have he : (fun z => B (t, z) * fderiv ℝ w (t, z) (0, i)) =ᶠ[𝓝 y]
      (fun z => B (t, z) * fderiv ℝ (fun z => w (t, z)) z i) := by
    filter_upwards [hO.mem_nhds hy] with z hz
    rw [field_spatial_fderiv ((hw.contDiffAt ((hJ.prod hO).mem_nhds ⟨ht, hz⟩)).differentiableAt
      (by norm_num))]
  exact congrArg (fun L => L j) (he.fderiv_eq (𝕜 := ℝ))

end Slice

omit [SigmaCompactSpace M] in
/-- Slice the product divergence and use the positive density to recover the time derivative. -/
theorem native_heat_chart_field {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeHeatChartFieldContract S := by
  intro hS J α O V hJ hr hO hs hv κ hm ρ A u hu w hw t ht y hy
  have hA (i j) : ContDiffOn ℝ ∞ (A i j) (J ×ˢ O) :=
    (chart_weighted_smooth hS.smoothMetric α hs i j).mono (prod_mono hr Subset.rfl)
  have hl := laplacian_eq_canonicalEuclid_divergence (S.family.metric t) α hv (hu t ht)
    (hs hy) (hm hy)
  have hsum : (∑ i, ∑ j, fderiv ℝ (fun q : P =>
      A i j q * fderiv ℝ w q (0, EuclideanSpace.single i 1)) (t, y)
        (0, EuclideanSpace.single j 1)) =
      ∑ i, ∑ j, fderiv ℝ (fun z => A i j (t, z) *
        fderiv ℝ (fun z => w (t, z)) z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact field_flux_slice hJ hO (hw.of_le (by simp)) ((hA i j).of_le (by simp)) ht hy _ _
  have hpos : 0 < ρ (t, y) := densityOnEuclid_pos (S.family.metric t) α (hs hy)
  have hd : HasDerivAt (fun r => u r (κ y)) (fderiv ℝ w (t, y) (1, 0)) t :=
    field_time_deriv ((hw.contDiffAt ((hJ.prod hO).mem_nhds ⟨ht, hy⟩)).differentiableAt
      (by simp))
  unfold nativeChartHeatResidual
  simp only [jetDirection]
  rw [sub_eq_zero, hsum, hl, ← eq_inv_mul_iff_mul_eq₀ hpos.ne']
  exact ⟨fun h => hd.congr_deriv h, fun h => hd.unique h⟩

end DifferentialGeometry.PDE.RicciFlow
end
