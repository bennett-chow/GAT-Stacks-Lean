import RicciFlow.CheegerNaber2015.FourManifold.RadialRegion.Transfer
import RicciFlow.CheegerNaber2015.FourManifold.RadialAtlas.Model
import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.ModelChart

/-! Smooth ambient distance charts recording the marked radial function in their own coordinates. -/
noncomputable section
open Set Manifold Filter TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  HarmonicRadius
local notation "E" => Coordinates 4
variable {Y : Type*} [MetricSpace Y] {b y : Y}

/-- An exact smooth metric chart of a metric space together with the original marked
squared distance in that chart. The model metric is defined on all of parameter space. -/
structure RadialDistanceChart (b y : Y) extends RiemannianModelChart 4 y where
  potential : E → ℝ
  marked : ∀ z ∈ chart.target, potential z = dist (chart.symm z) b ^ 2
  smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ potential chart.target
  ricci : ∀ z ∈ chart.target, ricciTensor modelMetric z = 0
  laplacian_eq : ∀ z ∈ chart.target, laplacian (LeviCivita modelMetric) modelMetric potential z = 8
  gradient_eq : ∀ z ∈ chart.target, normGradSqFun modelMetric potential z = 4 * potential z

/-- Shrinking an intrinsic radial model gives a genuine two-point chart suitable for
gluing. Its metric, radial Laplace equation and eikonal equation all use the same coordinates. -/
theorem MarkedRadialModel.nonempty_radialDistanceChart (C : MarkedRadialModel b y) :
    Nonempty (RadialDistanceChart b y) := by
  let U := coordinateBall 4 C.parameterRadius
  let O : Opens Y := ⟨ball y C.radius,isOpen_ball⟩
  let zero : C.domain := ⟨0,C.zero_mem⟩
  let j := C.domain.openPartialHomeomorphSubtypeCoe ⟨zero⟩
  let k := O.openPartialHomeomorphSubtypeCoe ⟨C.chart zero⟩
  let e := (j.symm.transHomeomorph C.chart).trans k
  have hsrc : e.source = C.domain := by simp [e,j,k]
  have hJ (z : C.domain) : e z.val = (C.chart z : Y) := by
    change (C.chart (j.symm z.val) : Y) = _
    rw [show j.symm z.val = z from j.left_inv (mem_univ z)]
  obtain ⟨g,W,hWU,hzero,hagree,hdist⟩ := exists_model_metric_extension_with_distance U C.metric
    ⟨0,C.within_disk C.zero_mem⟩
  let A := e.restr (W : Set E)
  have hAs : A.source = (C.domain : Set E) ∩ W := (e.restr_source' _ W.isOpen).trans (by rw [hsrc])
  have hA0 : (0 : E) ∈ A.source := hAs ▸ ⟨C.zero_mem,hzero⟩
  have hcent : A 0 = y := (hJ zero).trans C.center
  have hy : y ∈ A.target := hcent ▸ A.map_source hA0
  let F := parameterScalar C.potential
  let incl : W → U := Opens.inclusion hWU
  have hi : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ incl := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict (f := (Subtype.val : W → E))
      (fun z => hWU z.property) (isLocalDiffeomorph_subtype_val W x)
  have hg : g.restrictOpen W = localPullMetric C.metric incl hi := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner]
    change g.inner (z : E) v w = C.metric.inner (incl z)
      (mfderiv _ _ (Opens.inclusion hWU) z v) (mfderiv _ _ (Opens.inclusion hWU) z w)
    rw [mfderiv_opens_incl]
    exact hagree z v w
  have H := radial_equations_on_isometric_patch g C.metric W incl hi hg isOpen_univ
    (fun _ => mem_univ _) (f := F) (u := C.potential)
    (fun z => parameterScalar_apply C.potential (incl z)) C.smooth.contMDiffOn
    (fun z _ => C.ricci z) (fun z _ => C.laplacian_eq z) (fun z _ => C.gradient_eq z)
  have subW : A.source ⊆ W := hAs ▸ inter_subset_right
  have subD : A.source ⊆ C.domain := hAs ▸ inter_subset_left
  let P : RiemannianModelChart 4 y := ⟨A.symm,hy,g,fun x hx z hz => by
    let a := A.symm x
    let c := A.symm z
    have ha := A.map_target hx
    have hc := A.map_target hz
    let a' : C.domain := ⟨a,subD ha⟩
    let c' : C.domain := ⟨c,subD hc⟩
    have hp := hdist (⟨a,subW ha⟩ : W) (⟨c,subW hc⟩ : W)
    have hC := C.distance a' c'
    have hax : (C.chart a' : Y) = x := (hJ a').symm.trans (A.right_inv hx)
    have hcz : (C.chart c' : Y) = z := (hJ c').symm.trans (A.right_inv hz)
    rw [hax,hcz] at hC
    exact hp.trans hC.symm⟩
  refine ⟨⟨P,F,?_,H.1.mono subW,fun z hz => (H.2 z (subW hz)).1,
    fun z hz => (H.2 z (subW hz)).2.1,fun z hz => (H.2 z (subW hz)).2.2⟩⟩
  intro z hz
  let v : C.domain := ⟨z,subD hz⟩
  have hh := (parameterScalar_apply C.potential ⟨z,C.within_disk v.property⟩).trans (C.marked v)
  exact hh.trans (congrArg (fun x => dist x b ^ 2) (hJ v).symm)

end DifferentialGeometry.FourManifold
