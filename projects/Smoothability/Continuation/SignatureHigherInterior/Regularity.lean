import Continuation.SignatureChartEllipticity.Coefficient
import Continuation.SignatureChartEllipticity.Basis
import Continuation.SignatureCoordinateDivergence.TestFlux
import TauCeti.Analysis.PDE.Regularity.HigherOrder

/-! Higher interior regularity for the original chart principal coefficients. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory Matrix TauCeti TauCeti.PDE
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Distributions Matrix Topology
namespace Smoothability
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For the original density-weighted inverse metric, data of Sobolev order m in the actual chart
equation yield a solution of order m + 2 on a compactly contained subdomain. -/
theorem exists_chartHigher_of_metric_test_equation (m : ℕ)
    (g : SmoothRiemannianMetric I M) (a : M)
    {Ω U V : Opens Eucl[ι]} (ht : (Ω : Set Eucl[ι]) ⊆ (extChartAt (H := H) (M := M) I a).target)
    {K : Set Eucl[ι]} (hUK : (U : Set Eucl[ι]) ⊆ K) (hKΩ : K ⊆ Ω)
    (hVU : closure (V : Set Eucl[ι]) ⊆ U)
    (μ : Measure Eucl[ι]) [μ.IsAddHaarMeasure] (u : W1p μ U 2) (f : Wkp μ U 2 m)
    (D : Eucl[ι] → Eucl[ι] →L[ℝ] ℝ) :
    IsCompact K → IsCompact (closure (V : Set Eucl[ι])) → HasWeakFDerivOn μ U (W1p.value u) D →
    (∀ φ : 𝓓(U, ℝ),
      (∫ y in (U : Set Eucl[ι]), ∑ i, chartTestFlux g a (hUK.trans (hKΩ.trans ht)) φ i y *
        D y (Module.finBasis ℝ Eucl[ι] i) ∂μ) =
        ∫ y in (U : Set Eucl[ι]), Wkp.value m f y * φ y ∂μ) →
    ∃ z : Wkp μ V 2 (m + 2), Wkp.value (m + 2) z =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVU)) u) := by
  classical
  intro hK hV hD hEq
  let b := Module.finBasis ℝ Eucl[ι]
  let C := basisDirectionMatrix b
  let A := weightedInverseChartMetric g a
  let P := fun y => basisEnergyMatrix b (A y)
  have hUΩ := hUK.trans hKΩ
  have hs (y : Eucl[ι]) (hy : y ∈ U) : (A y).IsSymm :=
    (weightedInverseChartMetric_posDef g a (ht (hUΩ hy))).isHermitian.isSymm
  obtain ⟨l, L, hP⟩ := exists_uniformlyEllipticOn_weightedInverseChartMetric g a ht hK hKΩ C
    (basisDirectionMatrix_mulVec_injective b)
  have hEll : UniformlyEllipticOn (U : Set Eucl[ι]) P l L := hP.mono_set hUK
  have hd (i j : ι) : ContDiffOn ℝ ∞ (fun y => P y i j) U := by
    change ContDiffOn ℝ ∞ (fun y => (Cᴴ * A y * C) i j) U
    simp only [Matrix.mul_apply]
    apply ContDiffOn.sum
    intro m _
    apply ContDiffOn.mul _ contDiffOn_const
    apply ContDiffOn.sum
    intro n _
    exact contDiffOn_const.mul
      ((contDiffOn_weightedInverseChartMetric_entry g a ht n m).mono hUΩ)
  have hc : ContinuousOn P U := continuousOn_pi.mpr fun i =>
    continuousOn_pi.mpr fun j => (hd i j).continuousOn
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → ι → ℝ))
  have hbnd := memLp_energyIntegrand_of_bounds (mu := μ) (b := 0) (c := 0) (beta := 0)
    (gamma := 0) hEll.upper_nonneg (hc.aestronglyMeasurable U.isOpen.measurableSet)
    aestronglyMeasurable_zero aestronglyMeasurable_zero
    (fun y hy => (hEll.2.2 hy).2) (by simp) (by simp)
  apply hEll.exists_value_eq_value_restrictL_of_contDiffOn hd m (F := f) (u := u) _ hV hVU
  apply (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hbnd (Wkp.value m f) u).2
  intro φ
  rw [show energyFormH1 P 0 0 u (W1p.ofTestFunctionₗ μ U 2 φ) = _ from
    energyFormH1_basisEnergyMatrix_test b A hs u φ hD, ← hEq φ]
  apply integral_congr_ae
  filter_upwards with y
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [chartTestFlux_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc (chartVolumeDensity (I := I) a ((extChartAt I a).symm y))
    (Riemannian.Tensor.chartInvGramMatrix (I := I) a ((extChartAt I a).symm y) i j) _

end Smoothability
