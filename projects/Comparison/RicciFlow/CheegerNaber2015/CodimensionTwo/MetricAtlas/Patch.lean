import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.SmoothAtlas
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import DifferentialGeometry.Geometry.Metric.LocalPullDistance
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! The local pullback metrics from the smooth model charts agree on overlaps. -/
noncomputable section
open Set Manifold Metric Filter IsManifold
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.RiemannianModelChart
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Riemannian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {Z : Type*} [MetricSpace Z] {p q : Z}

def domain (C : RiemannianModelChart n p) : TopologicalSpace.Opens Z :=
  ⟨C.chart.source, C.chart.open_source⟩

def parameterMap (C : RiemannianModelChart n p) (x : C.domain) : Euc n :=
  C.chart x

variable [ChartedSpace (Euc n) Z] [IsManifold (𝓡 n) ∞ Z] (C : RiemannianModelChart n p)
  (D : RiemannianModelChart n q)

omit [IsManifold (𝓡 n) ∞ Z] in
theorem parameterMap_localDiffeomorph (hC : C.chart ∈ maximalAtlas (𝓡 n) ∞ Z) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ C.parameterMap := by
  let P : PartialDiffeomorph (𝓡 n) (𝓡 n) Z (Euc n) ∞ :=
    { C.chart with
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hC
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hC }
  apply isLocalDiffeomorph_restrict_open C.domain
  exact fun z => P.isLocalDiffeomorphAt _ _ _ z.property

def patchMetric (hC : C.chart ∈ maximalAtlas (𝓡 n) ∞ Z) :
    SmoothRiemannianMetric (𝓡 n) C.domain :=
  localPullMetric C.modelMetric C.parameterMap (C.parameterMap_localDiffeomorph hC)

theorem patchMetric_inner (hC : C.chart ∈ maximalAtlas (𝓡 n) ∞ Z) (x : C.domain)
    (v w : TangentSpace (𝓡 n) x) :
    (C.patchMetric hC).inner x v w =
      C.modelMetric.inner (C.chart x) (mfderiv (𝓡 n) (𝓡 n) C.chart (x : Z) v)
        (mfderiv (𝓡 n) (𝓡 n) C.chart (x : Z) w) := by
  have hm := ((contMDiffOn_of_mem_maximalAtlas hC).contMDiffAt
    (C.chart.open_source.mem_nhds x.property)).mdifferentiableAt (by simp)
  have hF : mfderiv (𝓡 n) (𝓡 n) C.parameterMap x = mfderiv (𝓡 n) (𝓡 n) C.chart (x : Z) := by
    change mfderiv (𝓡 n) (𝓡 n) (C.chart ∘ (Subtype.val : C.domain → Z)) x = _
    rw [mfderiv_comp x hm (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)),
      mfderiv_subtype_val]
    rfl
  rw [patchMetric, localPullMetric_inner, hF]
  rfl

theorem patchMetric_agree [NeZero (Module.finrank ℝ (Euc n))]
    (hC : C.chart ∈ maximalAtlas (𝓡 n) ∞ Z) (hD : D.chart ∈ maximalAtlas (𝓡 n) ∞ Z)
    {x : Z} (hx : x ∈ C.domain) (hy : x ∈ D.domain) (v w : TangentSpace (𝓡 n) x) :
    (C.patchMetric hC).inner ⟨x, hx⟩ v w = (D.patchMetric hD).inner ⟨x, hy⟩ v w := by
  let T := C.chart.symm.trans D.chart
  have hxT : C.chart x ∈ T.source := ⟨C.chart.map_source hx, by
    change C.chart.symm (C.chart x) ∈ D.chart.source
    rwa [C.chart.left_inv hx]⟩
  have hcx := ((contMDiffOn_of_mem_maximalAtlas hC).contMDiffAt
    (C.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hT := ((C.transition_smooth D).contMDiffAt (T.open_source.mem_nhds hxT)).mdifferentiableAt
    (by simp)
  have heq : (T ∘ C.chart) =ᶠ[𝓝 x] D.chart := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
    change D.chart (C.chart.symm (C.chart y)) = D.chart y
    rw [C.chart.left_inv hy]
  have hchain (u : Euc n) :
      mfderiv (𝓡 n) (𝓡 n) D.chart x u =
        mfderiv (𝓡 n) (𝓡 n) T (C.chart x) (mfderiv (𝓡 n) (𝓡 n) C.chart x u) := by
    have hh := DFunLike.congr_fun (mfderiv_comp x hT hcx) u
    rw [heq.mfderiv_eq] at hh
    exact hh
  refine (C.patchMetric_inner hC ⟨x, hx⟩ v w).trans (Eq.trans ?_
    (D.patchMetric_inner hD ⟨x, hy⟩ v w).symm)
  change C.modelMetric.inner (C.chart x) _ _ = D.modelMetric.inner (D.chart x) _ _
  have H := C.transition_inner D (C.chart x) hxT
    (mfderiv (𝓡 n) (𝓡 n) C.chart x v) (mfderiv (𝓡 n) (𝓡 n) C.chart x w)
  change D.modelMetric.inner (D.chart (C.chart.symm (C.chart x))) _ _ = _ at H
  rw [C.chart.left_inv hx] at H
  exact H.symm.trans (congrArg₂ (fun a b : Euc n => D.modelMetric.inner (D.chart x) a b)
    (hchain v).symm (hchain w).symm)

theorem patchMetric_ricci_eq_zero [ProperSpace Z] (hC : C.chart ∈ maximalAtlas (𝓡 n) ∞ Z)
    (hR : ∀ z ∈ C.chart.target, ricciTensor C.modelMetric z = 0) (x : C.domain) :
    ricciTensor (C.patchMetric hC) x = 0 := by
  let : LocallyCompactSpace C.domain := C.domain.isOpen.locallyCompactSpace
  ext v w
  have hh := ricciTensor_localPullMetric C.modelMetric C.parameterMap
    (C.parameterMap_localDiffeomorph hC) x v w
  have hz : ricciTensor C.modelMetric (C.parameterMap x) = 0 := hR _ (C.chart.map_source x.property)
  rw [hz] at hh
  exact hh

end DifferentialGeometry.RiemannianModelChart
