/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarProductJetLocality
import RicciFlow.Analysis.Sobolev.ScalarOriginalChartHeatEquation
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalVossWeyl
import DifferentialGeometry.Analysis.Elliptic.DistributionalSupersolution

/-! # The actual native chart operator is the intrinsic scalar Laplacian -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- Ordered product jets agree with the actual time and spatial derivatives of slices. -/
def productJetSliceContract (n : ℕ) : Prop :=
  ∀ (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))), IsOpen Ω →
    ∀ (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ ∞ U Ω →
      ∀ p ∈ Ω,
        coefficientJet U [none] p = deriv (fun s => U (s, p.2)) p.1 ∧
        (∀ l, coefficientJet U [some l] p =
          fderiv ℝ (fun y => U (p.1, y)) p.2 (EuclideanSpace.single l 1)) ∧
        (∀ j l, coefficientJet U [some j, some l] p =
          fderiv ℝ (fun y => fderiv ℝ (fun z => U (p.1, z)) y
            (EuclideanSpace.single l 1)) p.2 (EuclideanSpace.single j 1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual inverse Gram matrix and density give the intrinsic scalar Laplacian. -/
def scalarChartIntrinsicLaplacianContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (α : M) (f : C^∞⟮I, M; ℝ⟯) (y : Eucl),
    y ∈ Chart.chartTargetEuclid (I := I) α →
    let κ := fun z : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm z)
    let u := fun z => f (κ z)
    let ρ := densityOnEuclid g α
    let A := weightedInvGramOnEuclid g α
    laplacian (LeviCivita g) g f (κ y) =
      (∑ l, ∑ j, ((ρ y)⁻¹ * A l j y) *
        fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single l 1)) y
          (EuclideanSpace.single j 1)) +
      ∑ l, ((ρ y)⁻¹ * ∑ j, fderiv ℝ (A l j) y (EuclideanSpace.single j 1)) *
        fderiv ℝ u y (EuclideanSpace.single l 1)

open private coefficient_jet_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open DifferentialGeometry.Integral.DivergenceTheorem

private lemma spatial_jet_slice {n : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hU : DifferentiableAt ℝ U p) (l : Fin n) :
    coefficientJet U [some l] p =
      fderiv ℝ (fun y => U (p.1, y)) p.2 (EuclideanSpace.single l 1) := by
  have hh := (hU.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  exact (congrArg (fun L => L (EuclideanSpace.single l 1)) hh).symm

/-- Mixed product jets are the native time and spatial derivatives of the same slices. -/
theorem product_jet_slices (n : ℕ) : productJetSliceContract n := by
  intro Ω hΩ U hU p hp
  have hd := (hU.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have ht := hd.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  refine ⟨ht.deriv.symm, (fun l => spatial_jet_slice hd l), ?_⟩
  intro j l
  have hDs := coefficient_jet_smooth hΩ hU [some l]
  have hD := (hDs.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hh := spatial_jet_slice hD j
  have hn : ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have he : (fun y => coefficientJet U [some l] (p.1, y)) =ᶠ[𝓝 p.2]
      (fun y => fderiv ℝ (fun z => U (p.1, z)) y (EuclideanSpace.single l 1)) := by
    filter_upwards [hn] with y hy
    exact spatial_jet_slice ((hU.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)) l
  exact hh.trans (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
    L (EuclideanSpace.single j 1)) (he.fderiv_eq (𝕜 := ℝ)))

private lemma normalized_flux_sum {n : ℕ} (ρ : ℝ)
    (A B H : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    ((∑ j, ∑ l, (B l j * v l + A l j * H l j)) / ρ) =
      (∑ l, ∑ j, (ρ⁻¹ * A l j) * H l j) + ∑ l, (ρ⁻¹ * ∑ j, B l j) * v l := by
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_add_distrib, add_mul,
    Finset.sum_mul, Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm, mul_comm, add_comm]

/-- The exact native chart coefficients express the intrinsic Levi-Civita scalar Laplacian. -/
theorem scalar_chart_intrinsic_laplacian (g : SmoothRiemannianMetric I M) :
    scalarChartIntrinsicLaplacianContract g := by
  intro α f y hy κ u ρ A
  classical
  let O := Chart.chartTargetEuclid (I := I) α
  have hO : IsOpen O := Chart.chartTargetEuclid_isOpen α
  have hu : ContDiffOn ℝ ∞ u O := by
    apply (contMDiffOn_iff_contDiffOn).mp
    exact f.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm α)
  have hdu (l) : DifferentiableAt ℝ
      (fun z => fderiv ℝ u z (EuclideanSpace.single l 1)) y :=
    (((hu.contDiffAt (hO.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hA (l j) : DifferentiableAt ℝ (A l j) y :=
    ((weightedInvGramOnEuclid_contDiffOn g α l j).contDiffAt
      (hO.mem_nhds hy)).differentiableAt (by simp)
  have hvoss : laplacian (LeviCivita g) g f (κ y) = (ρ y)⁻¹ *
      ∑ l, ∑ j, fderiv ℝ (fun z => A l j z *
        fderiv ℝ u z (EuclideanSpace.single l 1)) y (EuclideanSpace.single j 1) :=
    laplacian_eq_canonicalEuclid_divergence g α isOpen_univ f.contMDiff.contMDiffOn
      hy (mem_univ _)
  have hdf (l j) : fderiv ℝ (fun z => A l j z *
      fderiv ℝ u z (EuclideanSpace.single l 1)) y (EuclideanSpace.single j 1) =
      fderiv ℝ (A l j) y (EuclideanSpace.single j 1) *
        fderiv ℝ u y (EuclideanSpace.single l 1) +
        A l j y * fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single l 1)) y
          (EuclideanSpace.single j 1) := by
    rw [fderiv_fun_mul (hA l j) (hdu l)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [hvoss]
  simp_rw [hdf]
  rw [Finset.sum_comm, ← div_eq_inv_mul]
  exact normalized_flux_sum (ρ y) (fun l j => A l j y)
    (fun l j => fderiv ℝ (A l j) y (EuclideanSpace.single j 1))
    (fun l j => fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single l 1)) y
      (EuclideanSpace.single j 1)) (fun l => fderiv ℝ u y (EuclideanSpace.single l 1))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
