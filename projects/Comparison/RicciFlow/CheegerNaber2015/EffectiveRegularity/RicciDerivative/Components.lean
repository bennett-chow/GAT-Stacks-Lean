import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.Naturality
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.SourceModulus

/-! # Ordinary Ricci component derivatives from the intrinsic covariant derivative -/
noncomputable section
open Set Metric Manifold
open scoped Topology Manifold ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates

variable {n : ℕ} {r : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {m L : ℝ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

def IsChart.ricciComponent (h : IsChart g o r φ) (v : Fin 2 → Idx) : E → ℝ :=
  parameterRicci h.parameterConnection (v 0) (v 1)

theorem IsChart.ricciComponent_eq (h : IsChart g o r φ) (z : coordinateBall n r)
    (v : Fin 2 → Idx) : h.ricciComponent v z =
      metricRicci h.coordinateMetric z (fun i => modelBasis n (v i)) := by
  have he : (fun i => modelBasis n (v i)) =
      vec2 (I := 𝓡 n) (x := z) (modelBasis n (v 0)) (modelBasis n (v 1)) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  change _ = metricRicciAt _ _ _
  exact (h.parameterRicci_eq z _ _).trans
    (metricRicciAt_apply_eq_ricciTensor h.coordinateMetric z _ _).symm

theorem IsChart.contDiffOn_ricciComponent (h : IsChart g o r φ) (v : Fin 2 → Idx) :
    ContDiffOn ℝ ∞ (h.ricciComponent v) U := by
  have hΓ (a b c : Idx) : ContDiffOn ℝ ∞ (h.parameterConnection a b c) U :=
    contDiffOn_parameterChristoffel isOpen_ball
      (fun i j => contDiffOn_parameterScalar (h.contMDiff_metricEntry i j))
      (fun i j => contDiffOn_parameterScalar (h.contMDiff_inverseEntry i j)) a b c
  unfold IsChart.ricciComponent parameterRicci
  apply ContDiffOn.sum
  intro j _
  exact
    ((contDiffOn_partialDeriv isOpen_ball (hΓ (v 0) (v 1) j) j).sub
      (contDiffOn_partialDeriv isOpen_ball (hΓ (v 0) j j) (v 1))).add
      (ContDiffOn.sum fun k _ => ((hΓ j k j).mul (hΓ (v 0) (v 1) k)).sub
        ((hΓ (v 1) k j).mul (hΓ (v 0) j k)))

theorem IsChart.partial_ricciComponent (h : IsChart g o r φ) (z : coordinateBall n r)
    (d : Idx) (v : Fin 2 → Idx) :
    partialDeriv d (h.ricciComponent v) z =
      metricNablaRic h.coordinateMetric z (Fin.cons (modelBasis n d)
        (fun i => modelBasis n (v i))) +
      ∑ a, ∑ k, h.parameterConnection d (v a) k z * h.ricciComponent (Function.update v a k) z := by
  let q := h.coordinateMetric
  have hh := totalNabla0S_chartComponent q (metricRicci q) (metricNablaRic q)
    (totalNabla0S_realizes (𝕜 := ℝ) 2 (metricCov q) (metricRicci q)
      (totalNabla0S_regularity 2 _ (metricCov_smooth q) (metricRicci q))) z
    (self_mem_chartLeviCivitaGoodSet (I := 𝓡 n) (α := z)) d v
  simp only [chartBasisVecFiber_coordinateBall] at hh
  have he : EqOn (fun y : E => metricRicci q ((extChartAt (𝓡 n) z).symm y)
      (fun i => modelBasis n (v i)))
      (h.ricciComponent v) U := by
    intro y hy
    let w : coordinateBall n r := ⟨y, hy⟩
    have hw : (extChartAt (𝓡 n) z).symm y = w :=
      extChartAt_opens_symm_apply (coordinateBall n r) z w
    change metricRicci q ((extChartAt (𝓡 n) z).symm y) _ = _
    rw [hw]
    exact (h.ricciComponent_eq w v).symm
  have harg := he.eventuallyEq_of_mem (isOpen_ball.mem_nhds z.property)
  change metricNablaRic q z _ = fderiv ℝ _ (z : E) (modelBasis n d) - _ at hh
  rw [harg.fderiv_eq] at hh
  change _ = _ + _
  have hΓ a k := h.chartChristoffel_eqOn z d (v a) k z.property
  simp only [← hΓ, h.ricciComponent_eq]
  exact eq_add_of_sub_eq hh.symm

end DifferentialGeometry.HarmonicRadius
