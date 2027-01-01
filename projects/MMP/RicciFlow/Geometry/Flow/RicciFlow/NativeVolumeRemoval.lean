/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorChartLift

/-! # Removal of the moving volume in conservative tests -/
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
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- For a smooth metric family, convert conservative testing with the
density derivative included in the source to tests divided by density. -/
def nativeVolumeRemovalContract (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ∀ T : RealTimeInterval, MetricFamilySmoothOn T g →
    ∀ a b : ℝ, Icc a b ⊆ T.regular →
    ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
      closure O ⊆ Chart.chartTargetEuclid (I := I) β →
      let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
      let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) β p.2
      let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) β i j p.2
      ∀ (U H₀ : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
        (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a b ×ˢ O →
          (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
            (∑ i, ∑ j, ∫ p, A i j p * D i p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) -
              ∫ p, (ρ p * H₀ p + fderiv ℝ ρ p (1, 0) * U p) * φ p ∂μ) →
        ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a b ×ˢ O →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) =
            (∑ i, ∑ j, ∫ p, A i j p * D i p *
              fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1) ∂μ) -
              ∫ p, H₀ p * φ p ∂μ

open private native_chart_coefficients coefficient_jet_bounded_on_cylinder
  product_measure_ae_interior coefficient_test_integrable from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private normalized_product_equation from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

omit [T2Space M] [SigmaCompactSpace M] in
/-- On a precompact chart use the logarithmic time derivative of volume.
The auxiliary conservative source has the correction added before testing. -/
theorem native_volume_removal (g : ℝ → SmoothRiemannianMetric I M) :
    nativeVolumeRemovalContract g := by
  intro T hg a b ht β O ho hc hs μ ρ A U H₀ D hw φ hp hpc hps
  obtain ⟨hΓ, hρ, hA, hn⟩ := native_chart_coefficients hg β
  have hsub := prod_mono ht hs
  have hi := (Set.prod_mono (Ioo_subset_Icc_self (a := a) (b := b))
    (subset_closure (s := O))).trans hsub
  have hρb : MemLp ρ ∞ μ :=
    coefficient_jet_bounded_on_cylinder ho.measurableSet hc hΓ hsub hρ []
  have ha (i j) : MemLp (A i j) ∞ μ :=
    coefficient_jet_bounded_on_cylinder ho.measurableSet hc hΓ hsub (hA i j) []
  have hr : MemLp (fun p => (ρ p)⁻¹) ∞ μ :=
    coefficient_jet_bounded_on_cylinder ho.measurableSet hc hΓ hsub (hρ.inv hn) []
  have hd : MemLp (fun p => fderiv ℝ ρ p (1, 0)) ∞ μ :=
    coefficient_jet_bounded_on_cylinder ho.measurableSet hc hΓ hsub hρ [none]
  let σ := fun p => (ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)
  have hσ : MemLp σ ∞ μ := hr.fun_mul hd
  have hvol (p) (h : p ∈ Ioo a b ×ˢ O) : fderiv ℝ ρ p (1, 0) = σ p * ρ p := by
    have hne : ρ p ≠ 0 := hn p (hi h)
    dsimp only [σ]
    field_simp
  have hf := (Lp.memLp H₀).add (hσ.fun_mul (r := 2) (Lp.memLp U))
  let F := hf.toLp _
  have he : H₀ =ᵐ[μ] fun p => F p - σ p * U p := by
    filter_upwards [hf.coeFn_toLp] with p hp'
    dsimp only [F]
    rw [hp', Pi.add_apply, add_sub_cancel_right]
  refine (normalized_product_equation ho ρ σ A (hρ.mono hi) (fun p h => hn p (hi h))
    hρb ha hvol U F H₀ D he ?_ φ hp hpc hps).2.2.2
  intro ψ hψ hψc hψs
  have hflux (i j) : Integrable (fun p => A i j p * D i p *
      fderiv ℝ ψ p (0, EuclideanSpace.single j 1)) μ :=
    coefficient_test_integrable (isOpen_Ioo.prod ho)
      ((Lp.memLp (D i)).locallyIntegrable (by norm_num)) ((hA i j).continuousOn.mono hi)
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hψc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hψs)
  refine (hw ψ hψ hψc hψs).trans (congrArg₂ (· - ·) ?_ ?_)
  · rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hflux i j))]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hflux i j)).symm
  apply integral_congr_ae
  filter_upwards [he, product_measure_ae_interior (a := a) (b := b) ho.measurableSet]
    with p h hmem
  rw [h, hvol p hmem]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
