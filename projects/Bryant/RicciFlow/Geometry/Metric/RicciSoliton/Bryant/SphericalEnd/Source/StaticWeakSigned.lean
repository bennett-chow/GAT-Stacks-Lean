/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticWeakEquation
import DifferentialGeometry.Analysis.Integration.Integral.TensorTest
import DifferentialGeometry.Analysis.Parabolic.MetricDivergenceChart

/-! # Signed tests and smoothness in a regular heat chart

The equality on positive tests annihilates every nonnegative tensor test.
Qin's tensor majorization argument then yields the distributional equation
on all signed smooth compact tests, with the actual chart-density and
inverse-Gram coefficients. Apply interior parabolic regularity in divergence form.
-/
open Set Filter MeasureTheory Real
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ENNReal Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section

private theorem signed_tests_of_pos_tests {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace (E × F)] [OpensMeasurableSpace (E × F)] [Fintype ι]
    {μ : Measure (E × F)} {J : Set E} {Ω : Set F} (hJ : IsOpen J) (hΩ : IsOpen Ω)
    {b : ι → E × F → ℝ} (hb : ∀ i, LocallyIntegrableOn (b i) (J ×ˢ Ω) μ) (v : ι → E × F)
    (h : ∀ φ : E × F → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
      (∀ z, 0 ≤ φ z) → (∑ i, ∫ z, b i z * fderiv ℝ φ z (v i) ∂μ) = 0)
    {φ : E × F → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ J ×ˢ Ω) : (∑ i, ∫ z, b i z * fderiv ℝ φ z (v i) ∂μ) = 0 := by
  apply Analysis.sum_integral_mul_fderiv_eq_zero_of_nonneg_and_tensor_test hJ hΩ hb v
    (fun f hf hfc hfs hf0 => (h f hf hfc hfs hf0).ge) _ hφ hc hs
  intro f g hf hfc hfs hf0 hg hgc hgs hg0
  let η := fun z : E × F => f z.1 * g z.2
  have hsub : tsupport η ⊆ tsupport f ×ˢ tsupport g := by
    apply closure_minimal _ ((isClosed_tsupport f).prod (isClosed_tsupport g))
    intro z hz
    have hh : f z.1 * g z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hh), subset_tsupport _ (right_ne_zero_of_mul hh)⟩
  exact h η ((hf.comp contDiff_fst).mul (hg.comp contDiff_snd))
    ((hfc.prod hgc).of_isClosed_subset (isClosed_tsupport _) hsub)
    (hsub.trans (prod_mono hfs hgs)) (fun z => mul_nonneg (hf0 z.1) (hg0 z.2))

variable {n : ℕ} [NeZero n] {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "V" => EuclideanSpace ℝ (Fin n)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Interior smoothing in one physical chart from a spatially smooth, pointwise
classical and jointly locally Lipschitz solution of the ordinary heat equation. -/
theorem contDiffOn_chart_of_separate_heat (g : SmoothRiemannianMetric I M)
    (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)
    {a b : ℝ} (α : M) (u : ℝ → M → ℝ)
    (hs : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hd : ∀ t ∈ Ioc a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita g) g (u t) x) t)
    (hL : LocallyLipschitzOn (Ioo a b ×ˢ (extChartAt I α).target)
      (fun z : ℝ × V => u z.1 ((extChartAt I α).symm z.2))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => u z.1 ((extChartAt I α).symm z.2))
      (Ioo a b ×ˢ interior (extChartAt I α).target) := by
  let D := RealTimeInterval.ancient (b + 1)
  have hreg : Ioo a b ⊆ D.regular := fun t ht => by simp [D]; linarith [ht.2]
  have hG := metricFamilySmoothOn_stationary g D
  let U := fun z : ℝ × V => u z.1 ((extChartAt I α).symm z.2)
  let Ω := Ioo a b ×ˢ interior (extChartAt I α).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_interior
  have hU : LocallyLipschitzOn Ω U := hL.mono (prod_mono Subset.rfl interior_subset)
  apply contDiffOn_of_chart_weak_equation hG hreg α isOpen_interior Subset.rfl hU
  intro φ hφ hC hsup
  let ρ := fun z : ℝ × V => chartDensityOnE g α z.2
  let A := fun (z : ℝ × V) i j => chartInvGramOnE g α i j z.2
  have hρ : ContinuousOn ρ Ω :=
    (chartDensityOnE_family_contDiffOn hG hreg α).continuousOn.mono
      (prod_mono Subset.rfl interior_subset)
  have hA (i j) : ContinuousOn (fun z => A z i j) Ω :=
    (MetricFamilySmoothOn.chartInvGramOnE_contDiffOn hG hreg α i j).continuousOn
  let μ := (volume : Measure ℝ).prod (modelHaar (E := V))
  let Idx := Fin (Module.finrank ℝ V)
  let k : Option (Idx × Idx) → ℝ × V → ℝ
    | none => fun z => ρ z * U z
    | some ij => fun z => -((A z ij.1 ij.2 * ρ z) * lineDeriv ℝ U z (0, chartModelBasis V ij.2))
  let dir : Option (Idx × Idx) → ℝ × V
    | none => (1, 0)
    | some ij => (0, chartModelBasis V ij.1)
  have hk : ∀ i, LocallyIntegrableOn (k i) Ω μ := by
    intro i
    cases i with
    | none => exact (hρ.mul hU.continuousOn).locallyIntegrableOn hΩ.measurableSet
    | some ij =>
      have hdu : LocallyIntegrableOn
          (fun z => lineDeriv ℝ U z (0, chartModelBasis V ij.2)) Ω μ := by
        apply (locallyIntegrableOn_iff hΩ.isLocallyClosed).mpr
        intro K hKΩ hK
        exact memLp_one_iff_integrable.mp
          (hU.memLp_lineDeriv_of_isCompact hΩ hK hKΩ hK.measure_ne_top
            (0, chartModelBasis V ij.2) 1)
      exact (hdu.continuousOn_mul ((hA ij.1 ij.2).mul hρ) hΩ.isLocallyClosed).neg
  have Heq (f : ℝ × V → ℝ) :
      (∑ i, ∫ z, k i z * fderiv ℝ f z (dir i) ∂μ) =
      (∫ z, ρ z * U z * fderiv ℝ f z (1, 0) ∂μ) -
      ∑ i, ∑ j, ∫ z, (A z i j * ρ z) * lineDeriv ℝ U z (0, chartModelBasis V j) *
        fderiv ℝ f z (0, chartModelBasis V i) ∂μ := by
    simp only [Fintype.sum_option, Fintype.sum_prod_type, k, dir, neg_mul, integral_neg,
      Finset.sum_neg_distrib]
    ring
  have hh := signed_tests_of_pos_tests isOpen_Ioo isOpen_interior hk dir (by
    intro f hfs hfc hfk hf0
    rw [Heq]
    apply sub_eq_zero.mpr
    exact (chart_weak_eq_of_separate_heat_of_nonneg_test g hric α u hs hd hL μ
      hfs hfc hfk hf0).symm) hφ hC hsup
  rw [Heq] at hh
  exact sub_eq_zero.mp hh

end
end BryantBlueprint.SphericalEnd
