module

public import DGExt.Geometry.Flow.RicciFlow.Stability.Witness
public import GenericTypeI.Defs.Blackbox5Preview
public import DifferentialGeometry.Topology.Manifold.LinearRechart
public import DifferentialGeometry.Geometry.Metric.Product
public import DifferentialGeometry.Geometry.Operator.Product
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Operator.Pullback
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciNaturalityCross
public import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
public import DifferentialGeometry.Geometry.Operator.LieDerivative.Gradient
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusOrientation
public import DifferentialGeometry.Topology.Manifold.CurveTransversality
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm

/-!
# Flat 3-Torus Non-Vacuity Witness for `BKStrongStabilityFullStatement`

This module constructs the stationary flat three-torus `RicciFlowSpacetime`
(`flatTorusSpacetime`) on `FlatTorus3 × ℝ` (formalizing Bamler--Kleiner, Acta Math. 228 (2022),
Definition 5.1; arXiv v2 lines 1026--1044) and proves that the pair
`(flatTorusSpacetime, flatTorusSpacetime)` with the identity partial diffeomorphism
`phiHatId` and the closed-slab comparison domains `{x | timeOn x <= T}` provides a
complete non-vacuity witness for `BKStrongStabilityFullStatement`, including its
terminal slice `timeOn = T` (Bamler--Kleiner Theorem 1.5; arXiv v2 Theorem 1.7,
lines 575--592).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Stability
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Stability

/-! ### The single certified curvature constant -/

/-- The single certified curvature constant used by every `RicciFlowSpacetime`
and every canonical-neighborhood model is `1 / 10`, and it satisfies
`BKCurvatureBound`.  This is the sanity check for review of `4c24bb3` Finding 2:
`RicciFlowSpacetime` has no `c₀` field, `curvatureScaleAt` and
`SatisfiesCanonicalNeighborhoodAt` mention only `BKCurvatureConstant.oneTenth`,
and therefore `flatTorusSpacetime`, `scaledFlatTorusSpacetime`, the comparison
spacetimes, and all κ-solution models use exactly this one certified value. -/
theorem bkCurvatureConstant_oneTenth_certified :
    BKCurvatureConstant.oneTenth.c0 = 1 / 10 ∧
    0 < BKCurvatureConstant.oneTenth.c0 ∧
    BKCurvatureBound (1 / 10) :=
  ⟨rfl, BKCurvatureConstant.oneTenth.c0_pos,
    BKCurvatureConstant.oneTenth.c0_bound⟩

/-- The flat three-torus spatial factor `T^3` (`GenericTypeI.BamLongFlatTorus.FlatTorus3`),
providing the constant time slices of the stationary spacetime in BK Definition 5.1
(arXiv v2 lines 1026--1044). -/
abbrev FTorus3 : Type := GenericTypeI.BamLongFlatTorus.FlatTorus3

/-- The ambient four-manifold carrier `T^3 × ℝ` for the stationary flat-torus Ricci flow
spacetime (BK Definition 5.1, arXiv v2 lines 1026--1044). -/
abbrev FTorusX : Type := FTorus3 × ℝ

/-- The product Euclidean model `ℝ^3 × ℝ` for `FTorusX` before linear recharting to
`BKModel4` (BK Definition 5.1, arXiv v2 lines 1026--1044). -/
abbrev ProdModel : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The boundaryless model-with-corners `𝓘(ℝ, ProdModel)` on `ProdModel`
(BK Definition 5.1, arXiv v2 lines 1026--1044). -/
abbrev ISelf : ModelWithCorners ℝ ProdModel ProdModel := 𝓘(ℝ, ProdModel)

/-- The product model-with-corners `(𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).prod 𝓘(ℝ, ℝ)` on
`ProdModel` (BK Definition 5.1, arXiv v2 lines 1026--1044). -/
abbrev IProd : ModelWithCorners ℝ ProdModel ProdModel :=
  (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).prod 𝓘(ℝ, ℝ)

private theorem iself_eq_iprod : ISelf = IProd :=
  modelWithCornersSelf_prod (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)

instance : TopologicalSpace ProdModel := inferInstance

instance : ChartedSpace ProdModel FTorusX :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) ℝ) (FTorus3 × ℝ))

instance : IsManifold IProd ∞ FTorusX := by
  change IsManifold ((𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).prod 𝓘(ℝ, ℝ)) ∞
    (GenericTypeI.BamLongFlatTorus.FlatTorus3 × ℝ)
  infer_instance

instance : IsManifold ISelf ∞ FTorusX := by
  rw [iself_eq_iprod]
  infer_instance

/-- An explicit linear equivalence which sends `(x, t)` to the vector
with first coordinate `t` and remaining coordinates those of `x`.
This is the product chart used for the ambient four-manifold. -/
noncomputable def productToBK4 : ProdModel ≃L[ℝ] BKModel4 :=
  (ContinuousLinearEquiv.prodCongr (EuclideanSpace.equiv (Fin 3) ℝ)
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans
  ((ContinuousLinearEquiv.prodComm ℝ (Fin 3 → ℝ) ℝ).trans
    (Fin.consEquivL ℝ (fun _ : Fin 4 => ℝ)))

/-- `ChartedSpace BKModel4 FTorusX` obtained by linearly recharting `ProdModel` onto `BKModel4`
via `productToBK4` (BK Definition 5.1, arXiv v2 lines 1026--1044). -/
instance ftorusChart : ChartedSpace BKModel4 FTorusX :=
  linearRechart (M := FTorusX) productToBK4

/-- Smooth manifold structure `IsManifold BKI4 ∞ FTorusX` induced by the linear rechart
`ftorusChart` (BK Definition 5.1, arXiv v2 lines 1026--1044). -/
instance ftorusSmooth : IsManifold BKI4 ∞ FTorusX :=
  linearRechart_isManifold (M := FTorusX) productToBK4 ∞

/-- The chart formula `ambientLieDeriv` agrees with the intrinsic Lie
derivative `lieDerivMetric` of a smooth vector field.  The only difference
between the two definitions is that `ambientLieDeriv` uses the chart
coefficient `vecChartCoeff` instead of the section coefficient `chartCoeff`;
the two coefficient functions are definitionally the same. -/
theorem ambientLieDeriv_eq_lieDerivMetric {X : Type} [TopologicalSpace X]
    [ChartedSpace BKModel4 X] [IsManifold BKI4 ((⊤ : ℕ∞) : WithTop ℕ∞) X]
    (g : SmoothRiemannianMetric BKI4 X)
    (W : Cₛ^∞⟮BKI4; BKModel4, (TangentSpace BKI4 : X → Type _)⟯)
    (x : X) (v w : TangentSpace BKI4 x) :
    ambientLieDeriv g (fun y => W y) x v w =
      DifferentialGeometry.RicciFlow.DeTurck.lieDerivMetric g W x v w := by
  have hvec : ∀ k, vecChartCoeffOnE (X := X) x (fun y => W y) k =
      DifferentialGeometry.Tensor.Coordinates.chartCoeffOnE x W k := by
    intro k
    rfl
  simp only [ambientLieDeriv, ambientLieDerivMatrix,
    DifferentialGeometry.RicciFlow.DeTurck.lieDerivMetric_apply,
    DifferentialGeometry.RicciFlow.DeTurck.lieDerivMetricMatrix_def,
    DifferentialGeometry.Tensor.Coordinates.chartCoeff_def,
    vecChartCoeff, hvec]

/-- `linearRechart` is the same charted-space structure as the one obtained
by transporting charts along the corresponding homeomorphism. -/
theorem ftorusChart_eq_trans :
    ftorusChart =
      DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph
        (M := FTorusX) productToBK4.toHomeomorph := by
  let C : ChartedSpace BKModel4 ProdModel :=
    productToBK4.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  change linearRechart (M := FTorusX) productToBK4 =
    @ChartedSpace.comp BKModel4 _ ProdModel _ FTorusX _ C _
  refine ChartedSpace.ext ?_ ?_
  · change ((fun e : OpenPartialHomeomorph FTorusX ProdModel =>
        e.trans productToBK4.toHomeomorph.toOpenPartialHomeomorph) '' atlas ProdModel FTorusX) =
      Set.image2 OpenPartialHomeomorph.trans (atlas ProdModel FTorusX)
        (@atlas BKModel4 _ ProdModel _ C)
    have hAtlas : @atlas BKModel4 _ ProdModel _ C =
        {productToBK4.toHomeomorph.toOpenPartialHomeomorph} := rfl
    rw [hAtlas]
    ext c
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, productToBK4.toHomeomorph.toOpenPartialHomeomorph, by simp, rfl⟩
    · rintro ⟨e, he, e', he', rfl⟩
      rw [Set.mem_singleton_iff] at he'
      subst e'
      exact ⟨e, he, rfl⟩
  · rfl

namespace FlatTorusWitness

/-- The product metric `g_{T^3} + dt^2` on the product chart. -/
def prodMetric : SmoothRiemannianMetric IProd FTorusX :=
  GenericTypeI.BamLongFlatTorus.flatTorusMetric.prod
    (DifferentialGeometry.euclideanMetric (E := ℝ))

/-- The identity map, viewed as a diffeomorphism from the BK chart to the
product chart. -/
def toProd : FTorusX ≃ₘ⟮BKI4, IProd⟯ FTorusX where
  toEquiv := Equiv.refl FTorusX
  contMDiff_toFun := by
    rw [← iself_eq_iprod]
    exact (linearRechartDiffeomorph (M := FTorusX) productToBK4 ∞).symm.contMDiff
  contMDiff_invFun := by
    rw [← iself_eq_iprod]
    exact (linearRechartDiffeomorph (M := FTorusX) productToBK4 ∞).contMDiff

/-- The flat product metric in the BK chart. -/
def metric : SmoothRiemannianMetric BKI4 FTorusX :=
  Diffeomorph.pullbackMetricCross prodMetric toProd

@[simp] theorem toProd_apply (x : FTorusX) : toProd x = x := rfl

@[simp] theorem toProd_symm_apply (x : FTorusX) : toProd.symm x = x := rfl

@[simp] theorem productToBK4_apply (p : ProdModel) :
    productToBK4 p = Fin.cons p.2 (EuclideanSpace.equiv (Fin 3) ℝ p.1) := rfl

@[simp] theorem productToBK4_symm_apply (v : BKModel4) :
    productToBK4.symm v =
      (((EuclideanSpace.equiv (Fin 3) ℝ).symm (Fin.tail v), v 0) : ProdModel) := rfl

/-- The Euclidean metric on the real line, written in terms of the canonical
tangent-space/model identification. -/
theorem euclideanMetric_real_inner (x : ℝ) (v w : TangentSpace (𝓘(ℝ, ℝ)) x) :
    (DifferentialGeometry.euclideanMetric (E := ℝ)).inner x v w =
      (tangentSpaceCastModel (𝓘(ℝ, ℝ)) x v) *
        (tangentSpaceCastModel (𝓘(ℝ, ℝ)) x w) := by
  rw [DifferentialGeometry.euclideanMetric_inner]
  let e := tangentSpaceCastModel (𝓘(ℝ, ℝ)) x
  let a : ℝ := e v
  let b : ℝ := e w
  have hv : v = e.symm a := by
    change v = e.symm (e v)
    exact (ContinuousLinearEquiv.symm_apply_apply e v).symm
  have hw : w = e.symm b := by
    change w = e.symm (e w)
    exact (ContinuousLinearEquiv.symm_apply_apply e w).symm
  rw [hv, hw]
  change inner ℝ a b = a * b
  rw [Real.inner_apply]

@[simp] theorem tangentSpaceCastModel_real_apply (x : ℝ)
    (v : TangentSpace (𝓘(ℝ, ℝ)) x) :
    tangentSpaceCastModel (𝓘(ℝ, ℝ)) x v = v := rfl

@[simp] theorem tangentSpaceCastModel_prod_fst (x : FTorusX) (v : ProdModel) :
    ((tangentSpaceCastModel IProd x).symm v).1 = v.1 := rfl

@[simp] theorem tangentSpaceCastModel_prod_snd (x : FTorusX) (v : ProdModel) :
    ((tangentSpaceCastModel IProd x).symm v).2 = v.2 := rfl

/-- Pointwise product-metric formula in product coordinates. -/
theorem prodMetric_inner_apply (x : FTorusX) (v w : ProdModel) :
    prodMetric.inner x ((tangentSpaceCastModel IProd x).symm v)
        ((tangentSpaceCastModel IProd x).symm w) =
      GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1 v.1 w.1 +
        v.2 * w.2 := by
  rw [prodMetric, SmoothRiemannianMetric.prod_inner]
  simp only [tangentSpaceCastModel_prod_fst, tangentSpaceCastModel_prod_snd]
  have hE := euclideanMetric_real_inner x.2
    (show TangentSpace (𝓘(ℝ, ℝ)) x.2 from v.2)
    (show TangentSpace (𝓘(ℝ, ℝ)) x.2 from w.2)
  rw [hE]
  rw [show tangentSpaceCastModel (𝓘(ℝ, ℝ)) x.2 v.2 = v.2 from rfl,
    show tangentSpaceCastModel (𝓘(ℝ, ℝ)) x.2 w.2 = w.2 from rfl]

/-- The gradient of the identity on the real line for the Euclidean metric. -/
theorem gradFun_id_real (x : ℝ) :
    Geometry.Operator.gradFun
      (DifferentialGeometry.euclideanMetric (E := ℝ)) id x = 1 := by
  refine (DifferentialGeometry.Geometry.Connection.gradFun_unique
    (DifferentialGeometry.euclideanMetric (E := ℝ)) id (x := x) (w := 1) ?_).symm
  intro v
  rw [euclideanMetric_real_inner]
  have hmf : (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) id x) v =
      (tangentSpaceCastModel (𝓘(ℝ, ℝ)) x v : ℝ) := by
    rw [mfderiv_id]
    rfl
  rw [hmf]
  rw [show tangentSpaceCastModel (𝓘(ℝ, ℝ)) x 1 = (1 : ℝ) from rfl, one_mul]

theorem mfderiv_toProd_symm_self (x : FTorusX) :
    mfderiv ISelf BKI4 (id : FTorusX → FTorusX) x =
      productToBK4.toContinuousLinearMap := by
  let : ChartedSpace BKModel4 FTorusX :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph
      (M := FTorusX) productToBK4.toHomeomorph
  have h := DifferentialGeometry.Manifold.mfderiv_chartedSpaceTransHomeomorph
    (M := FTorusX) (N := FTorusX) (I := ISelf) (J := BKI4)
    productToBK4.toHomeomorph productToBK4 (fun _ => rfl) (I₀ := ISelf)
    (f := id) (x := x)
  rw [mfderiv_id] at h
  rw [DifferentialGeometry.RicciFlow.Stability.ftorusChart_eq_trans]
  rw [h]
  ext v
  rfl

theorem mfderiv_toProd_symm (x : FTorusX) :
    mfderiv IProd BKI4 toProd.symm x = productToBK4.toContinuousLinearMap := by
  have hfun : (toProd.symm : FTorusX → FTorusX) = id := by
    funext y
    exact toProd_symm_apply y
  rw [hfun]
  exact mfderiv_toProd_symm_self x


/-- The derivative of the identity from the `BKModel4` chart to the product
chart is the inverse linear chart transition. -/
theorem mfderiv_toProd (x : FTorusX) :
    mfderiv BKI4 IProd toProd x = productToBK4.symm.toContinuousLinearMap := by
  have hfun : (toProd.symm ∘ toProd : FTorusX → FTorusX) = id := by
    funext y
    simp [toProd_symm_apply, toProd_apply]
  have hcomp := mfderiv_comp x
    (toProd.symm.mdifferentiable (by simp) (toProd x))
    (toProd.mdifferentiable (by simp) x)
  rw [hfun, mfderiv_id] at hcomp
  rw [toProd_apply, toProd_symm_apply] at hcomp
  have hsymm : mfderiv IProd BKI4 toProd.symm x =
      productToBK4.toContinuousLinearMap := mfderiv_toProd_symm x
  rw [hsymm] at hcomp
  have hcomp' : productToBK4.toContinuousLinearMap.comp
      (mfderiv BKI4 IProd toProd x) = ContinuousLinearMap.id ℝ BKModel4 :=
    hcomp.symm
  ext v
  have h := congrArg (fun L => L v) hcomp'
  change productToBK4 ((mfderiv BKI4 IProd toProd x) v) = v at h
  have h' := congrArg (fun z => productToBK4.symm z) h
  have hcancel : productToBK4.symm
      (productToBK4 ((mfderiv BKI4 IProd toProd x) v)) =
        ((mfderiv BKI4 IProd toProd x) v : ProdModel) :=
    ContinuousLinearEquiv.symm_apply_apply productToBK4 _
  change ((mfderiv BKI4 IProd toProd x) v : ProdModel) = productToBK4.symm v
  rw [← hcancel]
  exact h'

/-- Pointwise formula for the transported product metric. -/
theorem metric_inner (x : FTorusX) (v w : TangentSpace BKI4 x) :
    metric.inner x v w =
      prodMetric.inner x (productToBK4.symm v) (productToBK4.symm w) := by
  rw [metric, Diffeomorph.pullbackMetricCross_inner, mfderiv_toProd]
  rfl

/-- The time function on the ambient manifold. -/
def time (x : FTorusX) : ℝ := x.2

theorem time_contMDiff_self : ContMDiff ISelf 𝓘(ℝ, ℝ) ∞ time := by
  rw [iself_eq_iprod]
  exact contMDiff_snd

theorem time_contMDiff : ContMDiff BKI4 𝓘(ℝ, ℝ) ∞ time :=
  (DifferentialGeometry.Topology.contMDiff_linearRechart_iff (M := FTorusX)
    productToBK4 ∞).2 time_contMDiff_self

theorem time_mfderiv_vertical (x : FTorusX) :
    mfderiv IProd 𝓘(ℝ, ℝ) time x (0, 1) = 1 := by
  change mfderiv IProd 𝓘(ℝ, ℝ) Prod.snd x (0, 1) = 1
  rw [mfderiv_snd]
  rfl

theorem time_mfderiv_vertical_self (x : FTorusX) :
    mfderiv ISelf 𝓘(ℝ, ℝ) time x (0, 1) = 1 := by
  rw [iself_eq_iprod]
  exact time_mfderiv_vertical x

theorem time_regular (x : FTorusX) (_hx : 0 ≤ time x) :
    ¬ IsCriticalPointAt BKI4 time x := by
  rw [DifferentialGeometry.Topology.isCriticalPointAt_linearRechart_iff
    (M := FTorusX) productToBK4 time_contMDiff_self x]
  intro hcrit
  have h : mfderiv ISelf 𝓘(ℝ, ℝ) time x (0, 1) = 0 := by
    rw [hcrit]
    rfl
  rw [time_mfderiv_vertical_self x] at h
  exact (by norm_num : (1 : ℝ) ≠ 0) h

/-- The time vector field, the metric gradient of `time`. -/
def timeVec (x : FTorusX) : TangentSpace BKI4 x :=
  Geometry.Operator.gradFun metric time x

theorem timeVec_contMDiff : ContMDiff BKI4 BKI4.tangent ∞
    (fun x => (⟨x, timeVec x⟩ : TangentBundle BKI4 FTorusX)) :=
  Geometry.Operator.gradFun_contMDiff_total metric time_contMDiff

/-- The gradient of `time` for the product metric is the vertical unit vector. -/
theorem grad_time_prod (x : FTorusX) :
    Geometry.Operator.gradFun prodMetric time x = ((0, 1) : ProdModel) := by
  let f : ContMDiffMap (𝓡 3) (𝓘(ℝ, ℝ)) FTorus3 ℝ (⊤ : ℕ∞) :=
    ⟨fun _ => (0 : ℝ), contMDiff_const⟩
  let k : ContMDiffMap (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ℝ ℝ (⊤ : ℕ∞) :=
    ⟨fun y => y, contMDiff_id⟩
  have h := DifferentialGeometry.Geometry.Operator.gradFun_prod
    GenericTypeI.BamLongFlatTorus.flatTorusMetric
    (DifferentialGeometry.euclideanMetric (E := ℝ)) f k x
  have hfun : (fun q : FTorusX => f q.1 + k q.2) = time := by
    funext q
    simp [f, k, time]
  rw [hfun] at h
  change Geometry.Operator.gradFun prodMetric time x =
    (Geometry.Operator.gradFun GenericTypeI.BamLongFlatTorus.flatTorusMetric
        (fun _ => (0 : ℝ)) x.1,
      Geometry.Operator.gradFun (DifferentialGeometry.euclideanMetric (E := ℝ)) id x.2) at h
  rw [Geometry.Operator.gradFun_const, gradFun_id_real] at h
  exact h



/-- Any spacetime satisfying `SatisfiesCanonicalNeighborhood` at scales `(r1, r2)`
must satisfy the strict scale inequality `r1 < r2` (`Spacetime.lean` lines 629--631;
BK Definition 5.6, arXiv v2 lines 1146--1156).  When instantiated with `(ε * r, 1)`
in `BKStrongStabilityFullStatement`, this forces `ε * r < 1`. -/
theorem satisfiesCanonicalNeighborhood_scale_lt (S : RicciFlowSpacetime)
    (ε : ℝ) (hε : 0 < ε) (r1 r2 : ℝ) (X : Set S.Space)
    (h : SatisfiesCanonicalNeighborhood S ε hε r1 r2 X) : r1 < r2 :=
  h.2.1

/-- The literal scale condition in the packet is false for `r = 2`, `r2 = 1`:
`SatisfiesCanonicalNeighborhood` itself requires `r1 < r2`. -/
theorem not_satisfiesCanonicalNeighborhood_two_one (S : RicciFlowSpacetime) :
    ¬ SatisfiesCanonicalNeighborhood S 1 (by norm_num) 2 1 Set.univ := by
  intro h
  exact (not_lt_of_ge (by norm_num : (1 : ℝ) ≤ 2)) h.2.1

/-- Corrected canonical-neighborhood statement: if the curvature scale is
everywhere `⊤`, then the pointwise part is vacuous, and only the scale
condition `r1 < r2` remains. -/
theorem satisfiesCanonicalNeighborhood_of_rho_top (S : RicciFlowSpacetime)
    (hρ : ∀ x, S.rho x = ⊤) (ε : ℝ) (hε : 0 < ε) {r1 r2 : ℝ}
    (h0 : 0 ≤ r1) (hlt : r1 < r2) (X : Set S.Space) :
    SatisfiesCanonicalNeighborhood S ε hε r1 r2 X := by
  refine ⟨h0, hlt, ?_⟩
  intro x _ hx1 hx2
  rw [hρ x] at hx2
  exact (not_top_lt hx2).elim

private theorem time_contMDiff_iprod : ContMDiff IProd 𝓘(ℝ, ℝ) ∞ time := by
  rw [← iself_eq_iprod]
  exact time_contMDiff_self

/-- Formula for the differential of `time` in the `BKModel4` chart. -/
theorem time_mfderiv_eq (x : FTorusX) (v : TangentSpace BKI4 x) :
    mfderiv BKI4 𝓘(ℝ, ℝ) time x v = (productToBK4.symm v).2 := by
  have hcomp := mfderiv_comp x
    (time_contMDiff_iprod.mdifferentiableAt (x := toProd x) (by simp))
    (toProd.contMDiff.mdifferentiableAt (x := x) (by simp))
  have hfun : (time ∘ (toProd : FTorusX → FTorusX)) = time := rfl
  rw [hfun] at hcomp
  have happ := congrArg (fun L => L v) hcomp
  rw [happ]
  change mfderiv IProd 𝓘(ℝ, ℝ) Prod.snd (toProd x) (mfderiv BKI4 IProd toProd x v) = _
  rw [mfderiv_toProd, mfderiv_snd]
  rfl

/-- Explicit identification of the time vector field `gradFun metric time`
with `productToBK4 (0, 1) = ∂_t`. -/
theorem timeVec_eq (x : FTorusX) :
    timeVec x = (productToBK4 (0, 1) : TangentSpace BKI4 x) := by
  let w0 : TangentSpace BKI4 x := productToBK4 (0, 1)
  refine (Geometry.Connection.gradFun_unique metric time (x := x) (w := w0) ?_).symm
  intro v
  rw [metric_inner]
  change prodMetric.inner x ((tangentSpaceCastModel IProd x).symm (0, 1))
      ((tangentSpaceCastModel IProd x).symm (productToBK4.symm v)) = _
  rw [prodMetric_inner_apply]
  change GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1)
      ((productToBK4.symm v).1 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1) +
    1 * (productToBK4.symm v).2 = mfderiv BKI4 𝓘(ℝ, ℝ) time x v
  rw [time_mfderiv_eq]
  have h0 : GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1)
      ((productToBK4.symm v).1 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1) = 0 := by
    rw [map_zero]
    rfl
  rw [h0, zero_add, one_mul]

/-- `timeVec` has `d(time)(timeVec) = 1`. -/
theorem timeVec_time (x : FTorusX) :
    mfderiv BKI4 𝓘(ℝ, ℝ) time x (timeVec x) = 1 := by
  rw [time_mfderiv_eq, timeVec_eq, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- `timeVec` is orthogonal to the kernel of `d(time)`. -/
theorem metric_spatial (x : FTorusX) (v : TangentSpace BKI4 x)
    (hv : mfderiv BKI4 𝓘(ℝ, ℝ) time x v = 0) :
    metric.inner x (timeVec x) v = 0 := by
  rw [time_mfderiv_eq] at hv
  let w0 : TangentSpace BKI4 x := productToBK4 (0, 1)
  have hw : timeVec x = w0 := timeVec_eq x
  rw [hw, metric_inner]
  change prodMetric.inner x ((tangentSpaceCastModel IProd x).symm (0, 1))
      ((tangentSpaceCastModel IProd x).symm (productToBK4.symm v)) = 0
  rw [prodMetric_inner_apply]
  change GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1)
      ((productToBK4.symm v).1 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1) +
    1 * (productToBK4.symm v).2 = 0
  rw [hv]
  have h0 : GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1)
      ((productToBK4.symm v).1 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1) = 0 := by
    rw [map_zero]
    rfl
  rw [h0, zero_add]
  exact mul_zero (1 : ℝ)

/-- `timeVec` has unit length with respect to `metric`. -/
theorem metric_unit (x : FTorusX) :
    metric.inner x (timeVec x) (timeVec x) = 1 := by
  let w0 : TangentSpace BKI4 x := productToBK4 (0, 1)
  have hw : timeVec x = w0 := timeVec_eq x
  rw [hw, metric_inner]
  change prodMetric.inner x ((tangentSpaceCastModel IProd x).symm (0, 1))
      ((tangentSpaceCastModel IProd x).symm (0, 1)) = 1
  rw [prodMetric_inner_apply]
  change GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1)
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1) + 1 * 1 = 1
  simp

private theorem hessFun_id_real (x : ℝ) :
    Geometry.Operator.hessFun (I := 𝓘(ℝ, ℝ))
      (DifferentialGeometry.euclideanMetric (E := ℝ)) id x = 0 := by
  apply Module.Basis.ext
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := 𝓘(ℝ, ℝ)) x)
  intro i
  apply Module.Basis.ext
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := 𝓘(ℝ, ℝ)) x)
  intro j
  rw [Geometry.Operator.hessFun_basis_apply, Geometry.Operator.chartHessianTensor_def,
    Geometry.Operator.chartIteratedPartialDeriv_def]
  have he : DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := 𝓘(ℝ, ℝ)) x id = id := by
    funext y
    rw [DifferentialGeometry.Tensor.Coordinates.scalarOnE_def, extChartAt_model_space_eq_id]
    rfl
  rw [he]
  simp_rw [Geometry.Connection.chartChristoffel_euclideanMetric]
  have hd : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ℝ) j id =
      fun _ : ℝ => DifferentialGeometry.Tensor.Coordinates.chartModelBasis ℝ j := by
    funext y
    simp [DifferentialGeometry.Tensor.Coordinates.partialDeriv]
  rw [hd]
  simp [DifferentialGeometry.Tensor.Coordinates.partialDeriv]
  rfl

/-- The Hessian of `time` with respect to the stationary product metric vanishes. -/
theorem hessFun_time_eq_zero (x : FTorusX) (v w : TangentSpace BKI4 x) :
    Geometry.Operator.hessFun metric time x v w = 0 := by
  have : IProd.Boundaryless := iself_eq_iprod ▸ inferInstance
  let timeProd : C^∞⟮IProd, FTorusX; ℝ⟯ := ⟨time, time_contMDiff_iprod⟩
  have hpull := Geometry.Operator.hessFun_pullbackCross prodMetric toProd timeProd x v w
  rw [← metric] at hpull
  change Geometry.Operator.hessFun metric time x v w =
    Geometry.Operator.hessFun prodMetric timeProd (toProd x)
      (mfderiv BKI4 IProd toProd x v) (mfderiv BKI4 IProd toProd x w) at hpull
  rw [hpull]
  let f0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), FTorus3; ℝ⟯ :=
    ⟨fun _ => (0 : ℝ), contMDiff_const⟩
  let k0 : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
  have hprod := Geometry.Operator.hessFun_prod
    GenericTypeI.BamLongFlatTorus.flatTorusMetric
    (DifferentialGeometry.euclideanMetric (E := ℝ)) f0 k0
    (toProd x) (mfderiv BKI4 IProd toProd x v) (mfderiv BKI4 IProd toProd x w)
  have hfun : (fun q : FTorusX => f0 q.1 + k0 q.2) = (timeProd : FTorusX → ℝ) := by
    funext q
    simp [f0, k0, timeProd, time]
  rw [hfun] at hprod
  change Geometry.Operator.hessFun
      (GenericTypeI.BamLongFlatTorus.flatTorusMetric.prod
        (DifferentialGeometry.euclideanMetric (E := ℝ)))
      timeProd (toProd x) (mfderiv BKI4 IProd toProd x v) (mfderiv BKI4 IProd toProd x w) = 0
  rw [hprod]
  have hf0 : Geometry.Operator.hessFun
      GenericTypeI.BamLongFlatTorus.flatTorusMetric f0 (toProd x).1 = 0 := by
    have hsm := congrFun (Geometry.Operator.hessFun_smul
      GenericTypeI.BamLongFlatTorus.flatTorusMetric (0 : ℝ)
      (fun _ : FTorus3 => (1 : ℝ))) (toProd x).1
    have hfun0 : (0 : ℝ) • (fun _ : FTorus3 => (1 : ℝ)) = (f0 : FTorus3 → ℝ) := by
      funext q
      simp [f0]
    rw [hfun0, zero_smul] at hsm
    exact hsm
  have hk0 : Geometry.Operator.hessFun (DifferentialGeometry.euclideanMetric (E := ℝ))
      k0 (toProd x).2 = 0 := hessFun_id_real (toProd x).2
  rw [hf0, hk0]
  change (0 : ℝ) + 0 = 0
  exact add_zero 0

private theorem ambientLieDeriv_gradFun_eq_two_hessFun
    {X : Type} [TopologicalSpace X] [ChartedSpace BKModel4 X] [IsManifold BKI4 ∞ X]
    [T2Space X] [BoundarylessManifold BKI4 X]
    (g : SmoothRiemannianMetric BKI4 X) (f : C^∞⟮BKI4, X; ℝ⟯)
    (x : X) (v w : TangentSpace BKI4 x) :
    ambientLieDeriv g (fun y => Geometry.Operator.gradFun g f y) x v w =
      2 * Geometry.Operator.hessFun g f x v w := by
  let W : Cₛ^∞⟮BKI4; BKModel4, (TangentSpace BKI4 : X → Type _)⟯ :=
    ⟨fun y => Geometry.Operator.gradFun g f y,
      Geometry.Operator.gradFun_contMDiff_total g f.contMDiff⟩
  change ambientLieDeriv g (fun y => W y) x v w = _
  rw [ambientLieDeriv_eq_lieDerivMetric,
    DifferentialGeometry.RicciFlow.Pullback.cartan_formula_for_lie_deriv_metric]
  change g.inner x
      ((Geometry.Connection.leviCivitaConnection g)
        (fun y => Geometry.Operator.gradFun g f y) x v) w +
    g.inner x v
      ((Geometry.Connection.leviCivitaConnection g)
        (fun y => Geometry.Operator.gradFun g f y) x w) = _
  rw [← Geometry.Connection.hessFun_eq_cov_grad (I := BKI4) g f.contMDiff x v w,
    g.symm x v,
    ← Geometry.Connection.hessFun_eq_cov_grad (I := BKI4) g f.contMDiff x w v,
    Geometry.Operator.hessFun_symm_of_boundaryless (I := BKI4) g f.contMDiff x w v, two_mul]

/-- The ambient Lie derivative of the stationary product metric along `timeVec` vanishes. -/
theorem ambientLieDeriv_timeVec_eq_zero (x : FTorusX) (v w : TangentSpace BKI4 x) :
    ambientLieDeriv metric timeVec x v w = 0 := by
  let timeMap : C^∞⟮BKI4, FTorusX; ℝ⟯ := ⟨time, time_contMDiff⟩
  change ambientLieDeriv metric
    (fun y => Geometry.Operator.gradFun metric timeMap y) x v w = 0
  refine (ambientLieDeriv_gradFun_eq_two_hessFun metric timeMap x v w).trans ?_
  change 2 * Geometry.Operator.hessFun metric time x v w = 0
  rw [hessFun_time_eq_zero, mul_zero]

/-- Regularity of `time` on every time-`t` slice (`t ≥ 0`). -/
theorem time_regular_on_slice (t : ℝ) (ht : 0 ≤ t) :
    ∀ x : FTorusX, time x = t → ¬ IsCriticalPointAt BKI4 time x :=
  fun x hx => time_regular x (by rw [hx]; exact ht)

/-- Charted-space instance on the time-`t` slice of `FTorusX`. -/
@[instance_reducible] noncomputable def sliceCharted (t : ℝ) (ht : 0 ≤ t) :
    ChartedSpace BKModel3 (DifferentialGeometry.Topology.Morse.LevelSetSpace time t) :=
  @DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace 3 BKModel4 _ FTorusX _
    ftorusChart BKI4 inferInstance ftorusSmooth time t time_contMDiff
    (time_regular_on_slice t ht)

/-- Smooth manifold instance on the time-`t` slice of `FTorusX`. -/
theorem sliceManifold (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    IsManifold BKI3 ∞ (DifferentialGeometry.Topology.Morse.LevelSetSpace time t) :=
  @DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold 3 BKModel4 _ FTorusX _
    ftorusChart BKI4 inferInstance ftorusSmooth time t time_contMDiff
    (time_regular_on_slice t ht)

private theorem contMDiff_sliceInclusion (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    ContMDiff BKI3 BKI4 ∞
      (fun y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => y.1) :=
  @DifferentialGeometry.Topology.Morse.contMDiff_levelSetInclusion 3 BKModel4 _ FTorusX _
    ftorusChart BKI4 inferInstance ftorusSmooth time t time_contMDiff
    (time_regular_on_slice t ht) (sliceCharted t ht) (fun _ => rfl)

/-- Projection from the time-`t` slice of `FTorusX` onto `FlatTorus3`. -/
def sliceProj (t : ℝ) (y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t) :
    FTorus3 :=
  y.1.1

theorem sliceProj_contMDiff (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    letI := sliceManifold t ht
    ContMDiff BKI3 (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (sliceProj t) := by
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  have hinc := contMDiff_sliceInclusion t ht
  have hprod : ContMDiff BKI3 IProd ∞
      (fun y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => toProd y.1) :=
    toProd.contMDiff.comp hinc
  exact contMDiff_fst.comp hprod

theorem sliceProj_bijective (t : ℝ) : Function.Bijective (sliceProj t) := by
  constructor
  · intro y1 y2 h
    ext1
    exact Prod.ext h (y1.2.trans y2.2.symm)
  · intro x
    exact ⟨⟨(x, t), rfl⟩, rfl⟩

theorem mfderiv_sliceProj_eq (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    letI := sliceManifold t ht
    ∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
      (v : TangentSpace BKI3 y),
      mfderiv BKI3 (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (sliceProj t) y v =
        (productToBK4.symm
          (mfderiv BKI3 BKI4
            (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) y v)).1 := by
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  intro y v
  have hinc := (contMDiff_sliceInclusion t ht).mdifferentiableAt (x := y) (by simp)
  have hprod := toProd.contMDiff.mdifferentiableAt (x := y.1) (by simp)
  have hfst : MDifferentiableAt IProd (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (Prod.fst : FTorusX → FTorus3) (toProd y.1) := mdifferentiableAt_fst
  have h1 := mfderiv_comp y (hfst.comp y.1 hprod) hinc
  have h2 := mfderiv_comp y.1 hfst hprod
  have hfun : (sliceProj t) =
      (Prod.fst ∘ (toProd : FTorusX → FTorusX)) ∘
        (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) := rfl
  rw [hfun, h1, ContinuousLinearMap.comp_apply, h2, ContinuousLinearMap.comp_apply,
    toProd_apply, mfderiv_toProd, mfderiv_fst]
  rfl

theorem mfderiv_sliceProj_time_zero (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    letI := sliceManifold t ht
    ∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
      (v : TangentSpace BKI3 y),
      (productToBK4.symm
        (mfderiv BKI3 BKI4
          (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1)
          y v)).2 = 0 := by
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  intro y v
  rw [← time_mfderiv_eq]
  have hinc := (contMDiff_sliceInclusion t ht).mdifferentiableAt (x := y) (by simp)
  have ht_diff := time_contMDiff.mdifferentiableAt (x := y.1) (by simp)
  have hcomp := mfderiv_comp y ht_diff hinc
  have hconst : (time ∘
      (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1)) =
      fun _ => t := by
    funext z
    exact z.2
  rw [hconst, mfderiv_const] at hcomp
  have happ : ((mfderiv BKI4 𝓘(ℝ, ℝ) time y.1).comp
      (mfderiv BKI3 BKI4
        (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) y)) v =
      (0 : ℝ) :=
    congrArg (fun L => L v) hcomp.symm
  exact happ

theorem mfderiv_sliceProj_injective (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    letI := sliceManifold t ht
    ∀ y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t,
      Function.Injective (mfderiv BKI3 (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (sliceProj t) y) := by
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  intro y v1 v2 hv
  have hinj := @DifferentialGeometry.Topology.Morse.mfderiv_manifoldLevelSetInclusion_injective 3
    BKModel4 _ FTorusX _ ftorusChart BKI4 inferInstance ftorusSmooth time t time_contMDiff
    (time_regular_on_slice t ht) y
  apply hinj
  apply productToBK4.symm.injective
  ext1
  · rw [← mfderiv_sliceProj_eq t ht y v1, ← mfderiv_sliceProj_eq t ht y v2]
    exact hv
  · rw [mfderiv_sliceProj_time_zero t ht y v1, mfderiv_sliceProj_time_zero t ht y v2]

/-- Global diffeomorphism from the time-`t` slice onto `FlatTorus3`. -/
def sliceToTorus (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    letI := sliceManifold t ht
    DifferentialGeometry.Topology.Morse.LevelSetSpace time t ≃ₘ⟮BKI3,
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ FTorus3 :=
  letI := sliceCharted t ht
  letI := sliceManifold t ht
  have hdim : Module.finrank ℝ BKModel3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [BKModel3]
  have hloc := DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
    (sliceProj t) (sliceProj_contMDiff t ht) (mfderiv_sliceProj_injective t ht) hdim
  let e := Equiv.ofBijective (sliceProj t) (sliceProj_bijective t)
  { toEquiv := e
    contMDiff_toFun := sliceProj_contMDiff t ht
    contMDiff_invFun := by
      intro y'
      let x := e.symm y'
      have hx : sliceProj t x = y' :=
        (Equiv.ofBijective_apply (sliceProj t) (sliceProj_bijective t) x).symm.trans
          (e.apply_symm_apply y')
      have hlocAt := hloc x
      have hcont := hlocAt.contMDiffAt_localInverse
      rw [hx] at hcont
      refine hcont.congr_of_eventuallyEq ?_
      have hev := hlocAt.localInverse_eventuallyEq_right
      rw [hx] at hev
      filter_upwards [hev] with z hz
      change sliceProj t (hlocAt.localInverse z) = z at hz
      have hz' : e (hlocAt.localInverse z) = z :=
        (Equiv.ofBijective_apply (sliceProj t) (sliceProj_bijective t)
          (hlocAt.localInverse z)).trans hz
      calc e.symm z = e.symm (e (hlocAt.localInverse z)) := congrArg e.symm hz'.symm
        _ = hlocAt.localInverse z := e.left_inv _ }

@[simp] theorem sliceToTorus_apply (t : ℝ) (ht : 0 ≤ t)
    (y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t) :
    letI := sliceCharted t ht
    letI := sliceManifold t ht
    sliceToTorus t ht y = y.1.1 :=
  rfl

/-- The induced metric on the time-`t` slice is the pullback of `flatTorusMetric`
along `sliceToTorus t ht`. -/
theorem sliceMetric_eq_pullback (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    letI := sliceManifold t ht
    (@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _ ftorusChart BKI4
      inferInstance ftorusSmooth metric time t time_contMDiff (time_regular_on_slice t ht)) =
    Diffeomorph.pullbackMetricCross
      GenericTypeI.BamLongFlatTorus.flatTorusMetric (sliceToTorus t ht) := by
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  apply SmoothRiemannianMetric.ext_inner
  intro y u w
  rw [DifferentialGeometry.Topology.Morse.levelSetMetric_inner,
    Diffeomorph.pullbackMetricCross_inner, metric_inner]
  change prodMetric.inner y.1
      ((tangentSpaceCastModel IProd y.1).symm
        (productToBK4.symm (mfderiv BKI3 BKI4 (fun z => z.1) y u)))
      ((tangentSpaceCastModel IProd y.1).symm
        (productToBK4.symm (mfderiv BKI3 BKI4 (fun z => z.1) y w))) = _
  rw [prodMetric_inner_apply]
  have hto : (sliceToTorus t ht :
      DifferentialGeometry.Topology.Morse.LevelSetSpace time t → FTorus3) = sliceProj t :=
    funext (sliceToTorus_apply t ht)
  rw [hto, mfderiv_sliceProj_eq t ht y u, mfderiv_sliceProj_eq t ht y w,
    mfderiv_sliceProj_time_zero t ht y u, mfderiv_sliceProj_time_zero t ht y w]
  simp [sliceProj]
  rfl

/-- The Ricci flow equation holds on every time slice `t ≥ 0` (both sides vanish). -/
theorem ricci_flow (t : ℝ) (ht : 0 ≤ t) :
    letI := @DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace 3 BKModel4 _
      FTorusX _ ftorusChart BKI4 inferInstance ftorusSmooth time t time_contMDiff
      (fun x hx => time_regular x (by rw [hx]; exact ht))
    letI := @DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold 3 BKModel4 _
      FTorusX _ ftorusChart BKI4 inferInstance ftorusSmooth time t time_contMDiff
      (fun x hx => time_regular x (by rw [hx]; exact ht))
    ∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
      (u w : TangentSpace BKI3 y),
      ambientLieDeriv metric timeVec y.1
        (mfderiv BKI3 BKI4
          (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) y u)
        (mfderiv BKI3 BKI4
          (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) y w)
      = -2 * ricciTensor (I := BKI3)
          (M := DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
          (@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _ ftorusChart
            BKI4 inferInstance ftorusSmooth metric time t time_contMDiff
            (fun x hx => time_regular x (by rw [hx]; exact ht))) y u w := by
  intro y u w
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  rw [ambientLieDeriv_timeVec_eq_zero]
  change (0 : ℝ) = -2 * ricciTensor (I := BKI3)
    (M := DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
    (@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _ ftorusChart BKI4
      inferInstance ftorusSmooth metric time t time_contMDiff (time_regular_on_slice t ht)) y u w
  rw [sliceMetric_eq_pullback t ht,
    Geometry.Curvature.ricciTensor_pullbackCross,
    GenericTypeI.BamLongFlatTorus.flatTorus_ricci_zero, mul_zero]

/-- Stationary flat 3-torus `RicciFlowSpacetime` witness on `FlatTorus3 × ℝ`,
with `time (x, t) = t`, `timeVec = ∂_t`, and `metric = g_{T^3} + dt^2`.  The
spacetime has no `c₀` field: all curvature scales use the single certified
`BKCurvatureConstant.oneTenth`, whose value is `1 / 10`. -/
def flatTorusSpacetime : RicciFlowSpacetime where
  X := FTorusX
  time := time
  time_contMDiff := time_contMDiff
  time_regular := time_regular
  timeVec := timeVec
  timeVec_contMDiff := timeVec_contMDiff
  timeVec_time := timeVec_time
  metric := metric
  metric_spatial := metric_spatial
  metric_unit := metric_unit
  ricci_flow := ricci_flow

/-- Every time slice of `flatTorusSpacetime` is orientable, by pulling back
`torOrientation` along `sliceToTorus`. -/
theorem flatTorusSpacetime_orientable :
    RicciFlowSpacetime.IsOrientableSpacetime flatTorusSpacetime := by
  intro t ht
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  let Φ := sliceToTorus t ht
  have hbij : ∀ x : DifferentialGeometry.Topology.Morse.LevelSetSpace time t,
      Function.Bijective
        (mfderiv BKI3 (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (Φ : _ → FTorus3) x) := by
    intro x
    rw [← Φ.mfderivToContinuousLinearEquiv_coe (by decide : (∞ : WithTop ℕ∞) ≠ 0)]
    exact (Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x).bijective
  let oSmooth := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation
    BKI3 (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (Φ : _ → FTorus3) Φ.contMDiff hbij
    (DifferentialGeometry.Geometry.Collapse.torSmoothOrientation
      GenericTypeI.BamLongFlatTorus.periods)
  obtain ⟨o, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      BKI3 oSmooth
  exact ⟨cast (congrArg (fun n : ℕ =>
      ManifoldOrientation BKI3 (DifferentialGeometry.Topology.Morse.LevelSetSpace time t) n)
      finrank_BKModel3) o⟩

/-- Every time slice of `flatTorusSpacetime` has vanishing Riemann curvature tensor. -/
theorem flatTorusSpacetime_slice_metricRm04At_zero (t : ℝ) (ht : 0 ≤ t)
    (y : flatTorusSpacetime.Slice t) :
    letI := flatTorusSpacetime.sliceChartedSpace t ht
    letI := flatTorusSpacetime.sliceIsManifold t ht
    metricRm04At (I := BKI3) (flatTorusSpacetime.sliceMetric t ht) y = 0 := by
  let _ := flatTorusSpacetime.sliceChartedSpace t ht
  let _ := flatTorusSpacetime.sliceIsManifold t ht
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = DifferentialGeometry.Geometry.Curvature.vec4 (I := BKI3)
      (v 0) (v 1) (v 2) (v 3) := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  have hzero : ∀ (z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
      (u : Fin 4 → TangentSpace BKI3 z),
      metricRm04StandardAt (I := BKI3)
          (@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _
            ftorusChart BKI4 inferInstance ftorusSmooth metric time t time_contMDiff
            (time_regular_on_slice t ht))
          z (u 0) (u 1) (u 2) (u 3) = 0 := by
    intro z u
    rw [sliceMetric_eq_pullback t ht,
      Geometry.Curvature.metricRm04Standard_pullbackCross,
      metricRm04StandardAt_apply,
      GenericTypeI.BamLongFlatTorus.flatTorus_metricRm04At_eq_zero]
    rfl
  exact hzero y v

/-- Every time slice of `flatTorusSpacetime` has `rmNorm = 0`. -/
theorem flatTorusSpacetime_slice_rmNorm_zero (t : ℝ) (ht : 0 ≤ t)
    (y : flatTorusSpacetime.Slice t) :
    letI := flatTorusSpacetime.sliceChartedSpace t ht
    letI := flatTorusSpacetime.sliceIsManifold t ht
    rmNorm (flatTorusSpacetime.sliceMetric t ht) y = 0 := by
  let _ := flatTorusSpacetime.sliceChartedSpace t ht
  let _ := flatTorusSpacetime.sliceIsManifold t ht
  rw [rmNorm, flatTorusSpacetime_slice_metricRm04At_zero t ht y]
  have hzero : Tensor0SBundle.normSq0S (I := BKI3) (M := flatTorusSpacetime.Slice t)
      (flatTorusSpacetime.sliceMetric t ht) y 4 0 = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff (I := BKI3)
      (flatTorusSpacetime.sliceMetric t ht) y 4 0).mpr rfl
  rw [hzero, Real.sqrt_zero]

/-- Every time slice of `flatTorusSpacetime` has `metricScalarAt = 0`. -/
theorem flatTorusSpacetime_slice_scalar_zero (t : ℝ) (ht : 0 ≤ t)
    (y : flatTorusSpacetime.Slice t) :
    letI := flatTorusSpacetime.sliceChartedSpace t ht
    letI := flatTorusSpacetime.sliceIsManifold t ht
    metricScalarAt (I := BKI3) (flatTorusSpacetime.sliceMetric t ht) y = 0 := by
  let _ := flatTorusSpacetime.sliceChartedSpace t ht
  let _ := flatTorusSpacetime.sliceIsManifold t ht
  exact Geometry.Curvature.metricScalarAt_eq_zero_of_metricRm04At_eq_zero
    (flatTorusSpacetime.sliceMetric t ht) y
    (flatTorusSpacetime_slice_metricRm04At_zero t ht y)

/-- Every point of `flatTorusSpacetime` has curvature scale `ρ = ⊤`. -/
theorem flatTorusSpacetime_rho_eq_top (x : flatTorusSpacetime.Space) :
    flatTorusSpacetime.rho x = ⊤ := by
  let t := flatTorusSpacetime.time x.1
  let ht : 0 ≤ t := flatTorusSpacetime.timeOn_nonneg x
  let _ := flatTorusSpacetime.sliceChartedSpace t ht
  let _ := flatTorusSpacetime.sliceIsManifold t ht
  have hscalar : scalarPlus (flatTorusSpacetime.sliceMetric t ht) ⟨x.1, rfl⟩ = 0 := by
    rw [scalarPlus, flatTorusSpacetime_slice_scalar_zero t ht ⟨x.1, rfl⟩, max_self]
  exact curvatureScaleAt_eq_top_of_flat
    (flatTorusSpacetime.sliceMetric t ht) ⟨x.1, rfl⟩ hscalar
    (flatTorusSpacetime_slice_rmNorm_zero t ht ⟨x.1, rfl⟩)

/-- `flatTorusSpacetime` satisfies the canonical neighborhood condition on `Set.univ`
for all `εcan > 0` and all scales `0 ≤ r1 < r2`. -/
theorem flatTorusSpacetime_canonicalNeighborhood (εcan : ℝ) (hε : 0 < εcan)
    {r1 r2 : ℝ} (h0 : 0 ≤ r1) (hlt : r1 < r2) :
    SatisfiesCanonicalNeighborhood flatTorusSpacetime εcan hε r1 r2 Set.univ :=
  satisfiesCanonicalNeighborhood_of_rho_top flatTorusSpacetime
    flatTorusSpacetime_rho_eq_top εcan hε h0 hlt Set.univ

/-- The `C^j` norm of `g - g` with respect to any reference metric vanishes identically. -/
theorem metricDerivNorm_self {M : Type*} [TopologicalSpace M]
    [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M] [T2Space M]
    (j : ℕ) (g gRef : SmoothRiemannianMetric BKI3 M) (x : M) :
    DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm (I := BKI3) j g g gRef x = 0 := by
  unfold DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm
    DifferentialGeometry.CheegerGromovCompactness.metricDiffCovDerivAt
  rw [sub_self]
  have hzero : Tensor0SBundle.normSq0S (I := BKI3) (M := M) gRef x (j + 2) 0 = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff (I := BKI3) gRef x (j + 2) 0).mpr rfl
  rw [hzero, Real.sqrt_zero]

private theorem pullbackMetricOn_refl_eq_restrictOpen
    {M : Type} [TopologicalSpace M] [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M]
    [T2Space M] (g : SmoothRiemannianMetric BKI3 M)
    (Uop : TopologicalSpace.Opens M)
    (hU : (Uop : Set M) ⊆ (DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3) M).source) :
    DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn
        (DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3) M) Uop hU g =
      g.restrictOpen Uop := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  have hfn : (DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3) M : M → M) = id := rfl
  rw [hfn, id_eq, mfderiv_id]
  rfl

private theorem metricDerivNorm_eq_zero_of_eq
    {M : Type} [TopologicalSpace M] [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M]
    [T2Space M] (j : ℕ) (g₁ g₂ gRef : SmoothRiemannianMetric BKI3 M)
    (h : g₁ = g₂) (x : M) :
    DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm
      (I := BKI3) j g₁ g₂ gRef x = 0 := by
  subst h
  exact metricDerivNorm_self j g₁ gRef x

/-! ### Non-identity, nonzero-error witnesses for the order-zero estimate

The Bamler--Kleiner estimate of Theorem 1.5 bounds only the order-zero
pointwise tensor norm `|g(t) - phiHat^* g'(t)|`, not the higher-order
`C^{floor E}` norm.  The lemmas below give a concrete, non-identity metric
error on the flat-torus slices and compute it exactly: a constant rescaling of
a metric by `c > 0` has order-zero error `|c - 1| * sqrt 3` in dimension three
and, being constant, no higher-order error at all.  This shows that the
order-zero bound in `MetricCloseOnCE` is satisfied by genuinely non-equal
metrics (so the axiom is not trivially about the identity map), that the
estimate is a real constraint which can fail, and that on this family the
old `C^k` bound `ckNormAt ... k` and the order-zero bound coincide. -/

/-- The order-zero pointwise tensor norm of the difference between a constant
rescaling of a metric and the metric itself, on a three-dimensional manifold:
`metricDerivNorm 0 (c * g) g g x = |c - 1| * sqrt 3`.  This is the exact
pointwise norm of `c g - g` appearing in `MetricCloseOnCE`
(BK Theorem 1.5; `DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm`,
`DGprod/.../Metric/Convergence/Defs.lean:41`), computed in dimension three. -/
theorem metricDerivNorm_zero_scaleMetric_self
    {M : Type*} [TopologicalSpace M] [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M]
    [T2Space M] (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric BKI3 M) (x : M) :
    DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0
        (DifferentialGeometry.scaleMetric c hc g) g g x
      = |c - 1| * Real.sqrt 3 := by
  rw [DifferentialGeometry.Geometry.Metric.metricDerivNorm_scaleMetric_self, finrank_BKModel3]
  norm_num

/-- A constant rescaling by `c != 1` has strictly positive order-zero error, so
an identity-map comparison cannot account for it. -/
theorem metricDerivNorm_zero_scaleMetric_self_pos
    {M : Type*} [TopologicalSpace M] [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M]
    [T2Space M] (c : ℝ) (hc : 0 < c) (hc1 : c ≠ 1)
    (g : SmoothRiemannianMetric BKI3 M) (x : M) :
    0 < DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0
        (DifferentialGeometry.scaleMetric c hc g) g g x := by
  rw [metricDerivNorm_zero_scaleMetric_self c hc g x]
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcne : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  exact mul_pos (abs_pos.mpr hcne) h3

/-- For a constant rescaling of a metric, all covariant derivatives of order
`>= 1` of the metric difference vanish, so the `C^k` norm `ckNormAt` coincides
with the order-zero norm `|c - 1| * sqrt 3`.  In particular the old
`C^{floor E}` axiom and the repaired order-zero axiom impose the same
constraint on this family (the difference only appears for non-constant
perturbations). -/
theorem ckNormAt_scaleMetric_self
    {M : Type} [TopologicalSpace M] [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M]
    [T2Space M] (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric BKI3 M)
    (k : ℕ) (x : M) :
    ckNormAt (DifferentialGeometry.scaleMetric c hc g) g k x
      = |c - 1| * Real.sqrt 3 := by
  unfold ckNormAt
  rw [Finset.sum_eq_single 0]
  · rw [metricDerivNorm_zero_scaleMetric_self c hc g x]
  · intro j _ hj
    rw [DifferentialGeometry.Geometry.Metric.metricDerivNorm_scaleMetric_self]
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h

/-- The `C^k` norm dominates each of its summands, in particular the order-one
term.  Hence an order-one pointwise error larger than a bound `B` already
makes the old `C^{floor E}` estimate fail, while the order-zero estimate of
`MetricCloseOnCE` can still hold; this is exactly the gap repaired by stating
the axiom with `metricDerivNorm 0`. -/
theorem metricDerivNorm_le_ckNormAt
    {M : Type} [TopologicalSpace M] [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M]
    [T2Space M] (g' g : SmoothRiemannianMetric BKI3 M) (k j : ℕ) (hj : j ≤ k) (x : M) :
    DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm j g' g g x
      ≤ ckNormAt g' g k x := by
  unfold ckNormAt
  exact Finset.single_le_sum
    (f := fun i => DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm i g' g g x)
    (fun i _ => show (0 : ℝ) ≤
      DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm i g' g g x from
        Real.sqrt_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- If the order-one pointwise error of `g' - g` exceeds `B`, then the old
`C^k` bound `ckNormAt g' g k x <= B` fails for every `k >= 1`.  The repaired
order-zero axiom does not test these higher-order terms. -/
theorem not_ckNormAt_le_of_metricDerivNorm_one_gt
    {M : Type} [TopologicalSpace M] [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M]
    [T2Space M] (g' g : SmoothRiemannianMetric BKI3 M) (k : ℕ) (B : ℝ) (x : M)
    (h : B < DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 1 g' g g x)
    (hk : 1 ≤ k) :
    ¬ (ckNormAt g' g k x ≤ B) := by
  intro hle
  have hdom := metricDerivNorm_le_ckNormAt g' g k 1 hk x
  exact absurd hle (not_le.mpr (h.trans_le hdom))

/-- The order-zero estimate required pointwise by `MetricCloseOnCE`, at a point
of a flat-torus slice (`|Rm| = 0`), for a constant rescaling of the slice
metric by `c > 0`: it holds exactly when `|c - 1| * sqrt 3 <= δ r^{2E}`. -/
theorem flatTorusSpacetime_slice_orderZero_estimate_iff
    (t : ℝ) (ht : 0 ≤ t) (c δ r E : ℝ) (hc : 0 < c)
    (x : flatTorusSpacetime.Slice t) :
    letI := flatTorusSpacetime.sliceChartedSpace t ht
    letI := flatTorusSpacetime.sliceIsManifold t ht
    (DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0
        (DifferentialGeometry.scaleMetric c hc
          (flatTorusSpacetime.sliceMetric t ht))
        (flatTorusSpacetime.sliceMetric t ht) (flatTorusSpacetime.sliceMetric t ht) x
      ≤ δ * r ^ (2 * E) *
          (rmNorm (flatTorusSpacetime.sliceMetric t ht) x + 1) ^ E)
      ↔ (|c - 1| * Real.sqrt 3 ≤ δ * r ^ (2 * E)) := by
  let _ := flatTorusSpacetime.sliceChartedSpace t ht
  let _ := flatTorusSpacetime.sliceIsManifold t ht
  rw [metricDerivNorm_zero_scaleMetric_self c hc,
    flatTorusSpacetime_slice_rmNorm_zero t ht x]
  simp

/-- Nonzero-error witness for the order-zero estimate: rescaling the flat-torus
slice metric by `lam ^ 2` with `lam > 1` produces a genuinely nonzero error
`(lam ^ 2 - 1) * sqrt 3`, and the estimate holds whenever that error is at most
`δ r^{2E}` (the flat slice has `|Rm| = 0`, so `(|Rm| + 1)^E = 1`). -/
theorem flatTorusSpacetime_slice_nonzero_error_orderZero
    (t : ℝ) (ht : 0 ≤ t) (δ r E lam : ℝ) (_hδ : 0 < δ) (_hr : 0 < r) (hlam : 1 < lam)
    (hsmall : (lam ^ 2 - 1) * Real.sqrt 3 ≤ δ * r ^ (2 * E))
    (x : flatTorusSpacetime.Slice t) :
    letI := flatTorusSpacetime.sliceChartedSpace t ht
    letI := flatTorusSpacetime.sliceIsManifold t ht
    let g := flatTorusSpacetime.sliceMetric t ht
    let g' := DifferentialGeometry.scaleMetric (lam ^ 2)
      (pow_pos (by linarith : (0 : ℝ) < lam) 2) g
    (DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 g' g g x
        ≤ δ * r ^ (2 * E) * (rmNorm g x + 1) ^ E) ∧
      (0 < DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 g' g g x) := by
  let _ := flatTorusSpacetime.sliceChartedSpace t ht
  let _ := flatTorusSpacetime.sliceIsManifold t ht
  let g := flatTorusSpacetime.sliceMetric t ht
  have hc : 0 < lam ^ 2 := pow_pos (by linarith : (0 : ℝ) < lam) 2
  have hc1 : lam ^ 2 ≠ 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · exact (flatTorusSpacetime_slice_orderZero_estimate_iff t ht (lam ^ 2) δ r E hc x).mpr
      (by rw [abs_of_pos (by nlinarith)]; exact hsmall)
  · exact metricDerivNorm_zero_scaleMetric_self_pos (lam ^ 2) hc hc1 g x

/-- Large-error witness: rescaling the flat-torus slice metric by `lam ^ 2` with
`lam > 1` violates the order-zero estimate at every slice point as soon as
`δ r^{2E} < (lam ^ 2 - 1) * sqrt 3`.  Hence the estimate in `MetricCloseOnCE`
is a genuine constraint, not a vacuous inequality. -/
theorem flatTorusSpacetime_slice_large_error_fails
    (t : ℝ) (ht : 0 ≤ t) (δ r E lam : ℝ) (hlam : 1 < lam)
    (hbig : δ * r ^ (2 * E) < (lam ^ 2 - 1) * Real.sqrt 3)
    (x : flatTorusSpacetime.Slice t) :
    letI := flatTorusSpacetime.sliceChartedSpace t ht
    letI := flatTorusSpacetime.sliceIsManifold t ht
    let g := flatTorusSpacetime.sliceMetric t ht
    ¬ (DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0
        (DifferentialGeometry.scaleMetric (lam ^ 2)
          (pow_pos (by linarith : (0 : ℝ) < lam) 2) g) g g x
        ≤ δ * r ^ (2 * E) * (rmNorm g x + 1) ^ E) := by
  let _ := flatTorusSpacetime.sliceChartedSpace t ht
  let _ := flatTorusSpacetime.sliceIsManifold t ht
  let g := flatTorusSpacetime.sliceMetric t ht
  have hc : 0 < lam ^ 2 := pow_pos (by linarith : (0 : ℝ) < lam) 2
  have hbig' : δ * r ^ (2 * E) < |lam ^ 2 - 1| * Real.sqrt 3 := by
    rw [abs_of_pos (by nlinarith)]
    exact hbig
  dsimp only
  intro h
  exact absurd ((flatTorusSpacetime_slice_orderZero_estimate_iff t ht (lam ^ 2) δ r E hc x).mp h)
    (not_le.mpr hbig')

/-- Concrete nonzero-error witness with an explicit constant: rescaling the
flat-torus slice metric by `1 + δ r^{2E} / 2` has order-zero error exactly
`(δ r^{2E} / 2) * sqrt 3`, which is strictly positive and at most the bound
`δ r^{2E}` (because `sqrt 3 < 2`).  This is the `MetricCloseOnCE` inequality
`metricDerivNorm 0 > 0` and `≤ δ r^{2E} * (0 + 1)^E` with a genuinely
non-identity metric. -/
theorem flatTorusSpacetime_slice_nonzero_error_concrete
    (t : ℝ) (ht : 0 ≤ t) (δ r E : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (x : flatTorusSpacetime.Slice t) :
    letI := flatTorusSpacetime.sliceChartedSpace t ht
    letI := flatTorusSpacetime.sliceIsManifold t ht
    let g := flatTorusSpacetime.sliceMetric t ht
    let lam2 := 1 + δ * r ^ (2 * E) / 2
    let g' := DifferentialGeometry.scaleMetric lam2 (by positivity) g
    DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 g' g g x
        = δ * r ^ (2 * E) / 2 * Real.sqrt 3 ∧
      0 < DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 g' g g x ∧
      DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 g' g g x
        ≤ δ * r ^ (2 * E) * (rmNorm g x + 1) ^ E := by
  let _ := flatTorusSpacetime.sliceChartedSpace t ht
  let _ := flatTorusSpacetime.sliceIsManifold t ht
  let g := flatTorusSpacetime.sliceMetric t ht
  have hrE : 0 < r ^ (2 * E) := Real.rpow_pos_of_pos hr _
  have hc : 0 < 1 + δ * r ^ (2 * E) / 2 := by positivity
  have hpos : 0 < δ * r ^ (2 * E) / 2 := by positivity
  have hkey : (1 + δ * r ^ (2 * E) / 2) - 1 = δ * r ^ (2 * E) / 2 := by ring
  have h3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  dsimp only
  have herr := metricDerivNorm_zero_scaleMetric_self (1 + δ * r ^ (2 * E) / 2) hc g x
  rw [hkey, abs_of_pos hpos] at herr
  refine ⟨herr, ?_, ?_⟩
  · rw [herr]
    positivity
  · rw [herr, flatTorusSpacetime_slice_rmNorm_zero t ht x]
    have h2 : δ * r ^ (2 * E) / 2 * Real.sqrt 3 ≤ δ * r ^ (2 * E) / 2 * 2 := by
      exact mul_le_mul_of_nonneg_left h3.le (le_of_lt hpos)
    calc δ * r ^ (2 * E) / 2 * Real.sqrt 3
        ≤ δ * r ^ (2 * E) / 2 * 2 := h2
      _ = δ * r ^ (2 * E) := by ring
      _ = δ * r ^ (2 * E) * (0 + 1) ^ E := by simp

/-- Concrete large-error witness with an explicit constant: rescaling the
flat-torus slice metric by `1 + δ r^{2E}` has order-zero error
`δ r^{2E} * sqrt 3`, which exceeds the bound `δ r^{2E}` (because
`sqrt 3 > 1`), so the order-zero inequality of `MetricCloseOnCE` fails. -/
theorem flatTorusSpacetime_slice_large_error_concrete
    (t : ℝ) (ht : 0 ≤ t) (δ r E : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (x : flatTorusSpacetime.Slice t) :
    letI := flatTorusSpacetime.sliceChartedSpace t ht
    letI := flatTorusSpacetime.sliceIsManifold t ht
    let g := flatTorusSpacetime.sliceMetric t ht
    let lam2 := 1 + δ * r ^ (2 * E)
    let g' := DifferentialGeometry.scaleMetric lam2 (by positivity) g
    ¬ (DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 g' g g x
        ≤ δ * r ^ (2 * E) * (rmNorm g x + 1) ^ E) := by
  let _ := flatTorusSpacetime.sliceChartedSpace t ht
  let _ := flatTorusSpacetime.sliceIsManifold t ht
  let g := flatTorusSpacetime.sliceMetric t ht
  have hrE : 0 < r ^ (2 * E) := Real.rpow_pos_of_pos hr _
  have hc : 0 < 1 + δ * r ^ (2 * E) := by positivity
  have hpos : 0 < δ * r ^ (2 * E) := by positivity
  have hkey : (1 + δ * r ^ (2 * E)) - 1 = δ * r ^ (2 * E) := by ring
  have h3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp only
  intro hle
  have herr := metricDerivNorm_zero_scaleMetric_self (1 + δ * r ^ (2 * E)) hc g x
  rw [hkey, abs_of_pos hpos] at herr
  rw [herr, flatTorusSpacetime_slice_rmNorm_zero t ht x] at hle
  have hgt : δ * r ^ (2 * E) * (0 + 1) ^ E < δ * r ^ (2 * E) * Real.sqrt 3 := by
    have h1 : δ * r ^ (2 * E) * (0 + 1) ^ E = δ * r ^ (2 * E) := by simp
    rw [h1]
    simpa using mul_lt_mul_of_pos_left h3 hpos
  exact absurd hle (not_le.mpr hgt)

/-- `(flatTorusSpacetime, flatTorusSpacetime)` satisfies `InitialMetricClose`
for `U0 = Set.univ`, `phi0 = PartialDiffeomorph.refl`, and all `ε > 0`, `r > 0`, `E ≥ 0`. -/
theorem flatTorusSpacetime_initialClose (ε r E : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    InitialMetricClose flatTorusSpacetime flatTorusSpacetime Set.univ
      (DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3) (flatTorusSpacetime.Slice 0))
      ε r E := by
  refine ⟨fun _ _ => Set.mem_univ _, fun y _ => ?_⟩
  let _ := flatTorusSpacetime.sliceChartedSpace 0 le_rfl
  let _ := flatTorusSpacetime.sliceIsManifold 0 le_rfl
  let Uop : TopologicalSpace.Opens (flatTorusSpacetime.Slice 0) :=
    ⟨(DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3)
      (flatTorusSpacetime.Slice 0)).source,
      (DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3)
      (flatTorusSpacetime.Slice 0)).open_source⟩
  have hscaled := pullbackMetricOn_refl_eq_restrictOpen
    (flatTorusSpacetime.sliceMetric 0 le_rfl) Uop Set.Subset.rfl
  change DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm (I := BKI3) 0
      (DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn
        (DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3)
          (flatTorusSpacetime.Slice 0))
        Uop Set.Subset.rfl (flatTorusSpacetime.sliceMetric 0 le_rfl))
      ((flatTorusSpacetime.sliceMetric 0 le_rfl).restrictOpen Uop)
      ((flatTorusSpacetime.sliceMetric 0 le_rfl).restrictOpen Uop)
      ⟨y, Set.mem_univ y⟩ ≤ _
  rw [metricDerivNorm_eq_zero_of_eq 0 _ _ _ hscaled ⟨y, Set.mem_univ y⟩]
  have hrm : 0 ≤ rmNorm (flatTorusSpacetime.sliceMetric 0 le_rfl) y := Real.sqrt_nonneg _
  positivity

private theorem torMetric_inner_self_eq_norm_sq
    (q : FTorus3) (v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q) :
    GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner q v v = ‖v‖ ^ 2 := by
  let Λ := GenericTypeI.BamLongFlatTorus.periods
  let x₁ : EuclideanSpace ℝ (Fin 3) :=
    extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q q
  have hsymm : ∀ z : EuclideanSpace ℝ (Fin 3),
      (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q).symm z =
        DifferentialGeometry.FlatTorus.torPi Λ z := by
    intro z
    change ((chartAt (EuclideanSpace ℝ (Fin 3)) q).symm) z = _
    dsimp only [chartAt, ChartedSpace.chartAt, MulAction.instChartedSpaceQuotient,
      IsLocalHomeomorph.chartedSpace, IsLocalHomeomorph.chartedSpaceOfRightInverse]
    rw [OpenPartialHomeomorph.trans_refl, IsLocalHomeomorph.localInverseAt_symm]
    rfl
  have hx₁ : DifferentialGeometry.FlatTorus.torPi Λ x₁ = q := by
    rw [← hsymm x₁]
    exact (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q).left_inv
      (mem_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q)
  have hev : DifferentialGeometry.FlatTorus.torPi Λ =ᶠ[𝓝 x₁]
      (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q).symm :=
    Filter.Eventually.of_forall fun z => (hsymm z).symm
  have hsymm_mf : HasMFDerivAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q).symm x₁
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q).symm x₁) := by
    have hmd := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (x := q) (mem_extChartAt_target (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q)
    rw [ModelWithCorners.range_eq_univ] at hmd
    exact (hmd.mdifferentiableAt Filter.univ_mem).hasMFDerivAt
  have hmf_id : mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q).symm x₁ =
      ContinuousLinearMap.id ℝ _ := by
    simpa [x₁] using mfderivWithin_range_extChartAt_symm
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (x := q)
  let v₀ : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x₁ := v
  have hmv : mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (DifferentialGeometry.FlatTorus.torPi Λ) x₁ v₀ =
      (v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (DifferentialGeometry.FlatTorus.torPi Λ x₁)) := by
    have hsymm_id : HasMFDerivAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q).symm x₁
        (ContinuousLinearMap.id ℝ _) := by
      rwa [hmf_id] at hsymm_mf
    have hmf' := hsymm_id.congr_of_eventuallyEq hev
    exact congrArg (fun M => M v₀) hmf'.mfderiv
  have hpull := localPullMetric_inner
    (DifferentialGeometry.FlatTorus.torMetric Λ)
    (DifferentialGeometry.FlatTorus.torPi Λ)
    (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ) x₁ v₀ v₀
  rw [DifferentialGeometry.FlatTorus.torMetric_localPull, hmv] at hpull
  have heq : (DifferentialGeometry.FlatTorus.torMetric Λ).inner
      (DifferentialGeometry.FlatTorus.torPi Λ x₁) v v =
      GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner q v v := by
    rw [hx₁]
  rw [← heq, ← hpull]
  let v₁ : EuclideanSpace ℝ (Fin 3) := v₀
  exact real_inner_self_eq_norm_sq v₁

private theorem norm_levelSetReindex (e : Fin 4 ≃ Fin 4) (v : BKModel4) :
    ‖levelSetReindex e v‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro j
    exact norm_le_pi_norm v (e.symm j)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (levelSetReindex e v))]
    intro j
    have h1 := norm_le_pi_norm (levelSetReindex e v) (e j)
    simpa [levelSetReindex_apply] using h1

private theorem norm_levelSetSplit_zero (u : MorseModel 3) :
    ‖levelSetSplit 3 (u, 0)‖ ≤ ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro j
  by_cases hj : j = Fin.last 3
  · subst hj
    simp [levelSetSplit]
  · change |(if h : j = Fin.last 3 then (0 : ℝ) else u (Fin.castPred j h))| ≤ ‖u‖
    rw [dite_eq_right hj]
    exact norm_le_pi_norm u _

private theorem norm_mfderiv_sliceProj_le (t : ℝ) (ht : 0 ≤ t) :
    let _ := sliceCharted t ht
    let _ := sliceManifold t ht
    ∃ C : ℝ, 0 < C ∧ ∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
      (v : TangentSpace BKI3 y),
      ‖mfderiv BKI3 (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (sliceProj t) y v‖ ≤ C * ‖v‖ := by
  let _ := ftorusChart
  let _ := ftorusSmooth
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  let L₀ : BKModel4 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
      productToBK4.symm.toContinuousLinearMap
  let eVec : Fin 4 → BKModel4 := fun i j => if j = i then (1 : ℝ) else 0
  let cMax : ℝ := 1 + ∑ i : Fin 4, if L₀ (eVec i) = 0 then 0 else ‖L₀‖ / |L₀ (eVec i)|
  refine ⟨max 1 (‖productToBK4.symm.toContinuousLinearMap‖ * cMax), by positivity, ?_⟩
  intro y u
  let w : TangentSpace BKI4 y.1 :=
    mfderiv BKI3 BKI4 (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) y u
  have hL₀w : L₀ w = 0 := mfderiv_sliceProj_time_zero t ht y u
  let b := sublevelPullbackBump BKI4 y.1
  have hb : Metric.closedBall ((extChartAt BKI4 y.1) y.1) b.rOut ⊆ (extChartAt BKI4 y.1).target :=
    sublevelPullbackBump_closedBall_target (I := BKI4) y.1
  let g : MorseModel 4 → ℝ := sublevelPullbackCutoff BKI4 time y.1 b
  let p : LevelSetSpace g t := levelSetPullbackCutoffPoint BKI4 time t y b
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_sublevelPullbackCutoff BKI4 time time_contMDiff y.1 b hb
  have hr : fderiv ℝ g p.1 ≠ 0 :=
    fderiv_levelSetPullbackCutoffPoint_ne_zero BKI4 time time_contMDiff t
      (time_regular_on_slice t ht) y b
  let d := levelSetChartData.mk g t p hg hr
  let Lmap : BKModel4 →L[ℝ] MorseModel 3 := (levelSetSplitFst 3).comp
    (levelSetReindex d.e).toContinuousLinearEquiv.toContinuousLinearMap
  have hchart_eq : extChartAt BKI3 y =ᶠ[𝓝 y] fun z : LevelSetSpace time t =>
      Lmap ((extChartAt BKI4 y.1) z.1) := by
    let chartY := manifoldLevelSetChart BKI4 time t time_contMDiff (time_regular_on_slice t ht) y
    have hmem : y ∈ chartY.source :=
      mem_manifoldLevelSetChart_source BKI4 time t time_contMDiff (time_regular_on_slice t ht) y
    filter_upwards [chartY.open_source.mem_nhds hmem] with z hz
    change (chartAt BKModel3 y) z = _
    dsimp only [chartY, manifoldLevelSetChart] at hz
    have hz1 : z ∈ (levelSetPullbackChart BKI4 time t y b hb).source := hz.1
    change ((levelSetPullbackChart BKI4 time t y b hb ≫ₕ levelSetChart g t p hg hr) z) = _
    rw [OpenPartialHomeomorph.trans_apply, levelSetChart_apply_value g t p hg hr]
    change levelSetSplitFst 3 (levelSetReindex d.e
      ((levelSetPullbackChart BKI4 time t y b hb z).1)) = _
    rw [levelSetPullbackChart_apply_of_mem BKI4 time t y b hb hz1]
    rfl
  have hmf_lhs : HasMFDerivAt BKI3 (𝓘(ℝ, MorseModel 3)) (extChartAt BKI3 y) y
      (ContinuousLinearMap.id ℝ (MorseModel 3)) := by
    have hd := hasMFDerivAt_extChartAt (I := BKI3) (x := y) (y := y)
      (mem_chart_source BKModel3 y)
    have hid : mfderiv BKI3 (𝓘(ℝ, MorseModel 3)) (chartAt BKModel3 y) y =
        ContinuousLinearMap.id ℝ (MorseModel 3) := by
      change mfderiv BKI3 (𝓘(ℝ, MorseModel 3)) (extChartAt BKI3 y) y = _
      exact mfderiv_extChartAt_self
    rwa [hid] at hd
  have hmf_rhs : HasMFDerivAt BKI3 (𝓘(ℝ, MorseModel 3)) (extChartAt BKI3 y) y
      (Lmap.comp
        (mfderiv BKI3 BKI4 (fun z : LevelSetSpace time t => z.1) y)) := by
    have hL : HasMFDerivAt (𝓘(ℝ, BKModel4)) (𝓘(ℝ, MorseModel 3)) Lmap
        ((extChartAt BKI4 y.1) y.1) Lmap := Lmap.hasFDerivAt.hasMFDerivAt
    have hext : HasMFDerivAt BKI4 (𝓘(ℝ, BKModel4)) (extChartAt BKI4 y.1) y.1
        (ContinuousLinearMap.id ℝ BKModel4) := by
      have hd := hasMFDerivAt_extChartAt (I := BKI4) (x := y.1) (y := y.1)
        (mem_chart_source BKModel4 y.1)
      have hid : mfderiv BKI4 (𝓘(ℝ, BKModel4)) (chartAt BKModel4 y.1) y.1 =
          ContinuousLinearMap.id ℝ BKModel4 := by
        change mfderiv BKI4 (𝓘(ℝ, BKModel4)) (extChartAt BKI4 y.1) y.1 = _
        exact mfderiv_extChartAt_self
      rwa [hid] at hd
    have hinc := ((contMDiff_sliceInclusion t ht).mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt (x := y)
    have hcomp := (hL.comp y.1 hext).comp y hinc
    refine (hcomp.congr_of_eventuallyEq hchart_eq).congr_mfderiv ?_
    ext x
    rfl
  have hu_eq : u = Lmap w := by
    have huniq := hmf_lhs.mfderiv.symm.trans hmf_rhs.mfderiv
    exact congrArg (fun M => M u) huniq
  have hg_deriv : fderiv ℝ g p.1 = L₀ := by
    have hp1 : p.1 = (extChartAt BKI4 y.1) y.1 := rfl
    have hev : g =ᶠ[𝓝 p.1] (time ∘ (extChartAt BKI4 y.1).symm) := by
      filter_upwards [Metric.ball_mem_nhds p.1 b.rIn_pos] with z hz
      exact sublevelPullbackCutoff_eqOn BKI4 time y.1 b (by simpa [hp1] using hz)
    rw [hev.fderiv_eq]
    have hsymm : HasMFDerivAt (𝓘(ℝ, BKModel4)) BKI4 (extChartAt BKI4 y.1).symm p.1
        (ContinuousLinearMap.id ℝ _) := by
      have hmd : MDifferentiableWithinAt (𝓘(ℝ, BKModel4)) BKI4
          (extChartAt BKI4 y.1).symm (Set.range BKI4) p.1 :=
        mdifferentiableWithinAt_extChartAt_symm (hp1 ▸ mem_extChartAt_target (I := BKI4) y.1)
      rw [ModelWithCorners.range_eq_univ] at hmd
      have hm := (hmd.mdifferentiableAt Filter.univ_mem).hasMFDerivAt
      have hmf : mfderiv (𝓘(ℝ, BKModel4)) BKI4 (extChartAt BKI4 y.1).symm p.1 =
          ContinuousLinearMap.id ℝ _ := by
        rw [hp1]
        simpa using mfderivWithin_range_extChartAt_symm (I := BKI4) (x := y.1)
      rwa [hmf] at hm
    have hpy : (extChartAt BKI4 y.1).symm p.1 = y.1 := by
      rw [hp1]
      exact (extChartAt BKI4 y.1).left_inv (mem_extChartAt_source (I := BKI4) y.1)
    have htime : HasMFDerivAt BKI4 𝓘(ℝ, ℝ) time ((extChartAt BKI4 y.1).symm p.1) L₀ := by
      have hm := (time_contMDiff.mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt (x := (extChartAt BKI4 y.1).symm p.1)
      have hmf : mfderiv BKI4 𝓘(ℝ, ℝ) time ((extChartAt BKI4 y.1).symm p.1) = L₀ := by
        ext q
        exact time_mfderiv_eq _ q
      rwa [hmf] at hm
    have hcomp : HasFDerivAt (time ∘ (extChartAt BKI4 y.1).symm) L₀ p.1 :=
      ((htime.comp p.1 hsymm).congr_mfderiv (by ext v; rfl)).hasFDerivAt
    exact hcomp.fderiv
  have hdi : L₀ (eVec d.i) ≠ 0 := by
    rw [← hg_deriv]
    exact d.hi
  let w' := levelSetReindex d.e (w : MorseModel 4)
  let c : ℝ := w' (Fin.last 3)
  have hw'_eq : w' = levelSetSplit 3 (u, 0) + c • levelSetLastBasis := by
    ext j
    by_cases hj : j = Fin.last 3
    · subst hj
      simp [levelSetSplit, levelSetLastBasis, c]
    · have hk : j = Fin.castSucc (Fin.castPred j hj) := (Fin.castSucc_castPred j hj).symm
      rw [hk]
      have hc0 : (Fin.castSucc (Fin.castPred j hj)) ≠ Fin.last 3 := Fin.castSucc_ne_last _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, levelSetLastBasis, hc0,
        ↓reduceIte, mul_zero, add_zero]
      have hsp : levelSetSplit 3 (u, 0) (Fin.castSucc (Fin.castPred j hj)) =
          u (Fin.castPred j hj) := by
        change (if h : Fin.castSucc (Fin.castPred j hj) = Fin.last 3 then (0 : ℝ) else
          u (Fin.castPred (Fin.castSucc (Fin.castPred j hj)) h)) = u (Fin.castPred j hj)
        rw [dite_eq_right hc0]
        rfl
      rw [hsp, hu_eq]
      rfl
  have hw_eq : (w : MorseModel 4) =
      levelSetReindex d.e (levelSetSplit 3 (u, 0)) + c • eVec d.i := by
    have h1 := congrArg (levelSetReindex d.e) hw'_eq
    have hre : levelSetReindex d.e w' = (w : MorseModel 4) := by
      dsimp only [w']
      rw [d.he]
      exact levelSetReindex_swap_swap d.i w
    unfold levelSetLastBasis at h1
    rw [hre, map_add, map_smul, d.he, levelSetReindex_lastBasis] at h1
    exact h1
  have hc_eq : c = - L₀ (levelSetReindex d.e (levelSetSplit 3 (u, 0))) / L₀ (eVec d.i) := by
    have h0 := congrArg L₀ hw_eq
    rw [hL₀w, map_add, map_smul, smul_eq_mul] at h0
    field_simp [hdi]
    linarith
  have hc_bound : |c| ≤ (‖L₀‖ / |L₀ (eVec d.i)|) * ‖u‖ := by
    rw [hc_eq, abs_div, abs_neg]
    calc |L₀ (levelSetReindex d.e (levelSetSplit 3 (u, 0)))| / |L₀ (eVec d.i)|
        ≤ (‖L₀‖ * ‖levelSetReindex d.e (levelSetSplit 3 (u, 0))‖) / |L₀ (eVec d.i)| := by
          gcongr
          exact L₀.le_opNorm _
      _ = (‖L₀‖ / |L₀ (eVec d.i)|) * ‖levelSetSplit 3 (u, 0)‖ := by
          rw [norm_levelSetReindex]
          ring
      _ ≤ (‖L₀‖ / |L₀ (eVec d.i)|) * ‖u‖ := by
          gcongr
          exact norm_levelSetSplit_zero u
  have heVec_norm : ‖eVec d.i‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases hj : j = d.i <;> simp [eVec, hj]
  have hw_norm : ‖w‖ ≤ cMax * ‖u‖ := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        (0 : ℝ) ≤ if L₀ (eVec i) = 0 then 0 else ‖L₀‖ / |L₀ (eVec i)| := fun i _ => by
      split_ifs <;> positivity
    have hterm : (if L₀ (eVec d.i) = 0 then (0 : ℝ) else ‖L₀‖ / |L₀ (eVec d.i)|) ≤
        ∑ i : Fin 4, if L₀ (eVec i) = 0 then 0 else ‖L₀‖ / |L₀ (eVec i)| :=
      Finset.single_le_sum hnonneg (Finset.mem_univ d.i)
    have hc_le_sum : ‖L₀‖ / |L₀ (eVec d.i)| ≤
        ∑ i : Fin 4, if L₀ (eVec i) = 0 then 0 else ‖L₀‖ / |L₀ (eVec i)| := by
      rwa [ite_eq_right hdi] at hterm
    have hwn : ‖w‖ = ‖levelSetReindex d.e (levelSetSplit 3 (u, 0)) + c • eVec d.i‖ :=
      congrArg norm hw_eq
    calc ‖w‖ =
          ‖levelSetReindex d.e (levelSetSplit 3 (u, 0)) + c • eVec d.i‖ := hwn
      _ ≤ ‖levelSetReindex d.e (levelSetSplit 3 (u, 0))‖ + ‖c • eVec d.i‖ := norm_add_le _ _
      _ ≤ ‖levelSetSplit 3 (u, 0)‖ + |c| * ‖eVec d.i‖ := by
          rw [norm_levelSetReindex, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖u‖ + ((‖L₀‖ / |L₀ (eVec d.i)|) * ‖u‖) * 1 := by
          gcongr
          exact norm_levelSetSplit_zero u
      _ ≤ (1 + ∑ i : Fin 4, if L₀ (eVec i) = 0 then 0 else ‖L₀‖ / |L₀ (eVec i)|) * ‖u‖ := by
          nlinarith [norm_nonneg u]
  rw [mfderiv_sliceProj_eq t ht y u]
  calc ‖(productToBK4.symm w).1‖ ≤ ‖productToBK4.symm w‖ := norm_fst_le _
    _ ≤ ‖productToBK4.symm.toContinuousLinearMap‖ * ‖w‖ :=
        productToBK4.symm.toContinuousLinearMap.le_opNorm w
    _ ≤ ‖productToBK4.symm.toContinuousLinearMap‖ * (cMax * ‖u‖) := by gcongr
    _ ≤ max 1 (‖productToBK4.symm.toContinuousLinearMap‖ * cMax) * ‖u‖ := by
        nlinarith [le_max_right (1 : ℝ) (‖productToBK4.symm.toContinuousLinearMap‖ * cMax),
          norm_nonneg u]

section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem tendsto_of_lintegral_intrinsic_torus {s0 : ℝ} (hs0 : 0 < s0)
    (η : ℝ → FTorus3)
    (hη_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ η (Set.Ico 0 s0))
    (hfin : ∫⁻ s in Set.Ioo 0 s0, ENNReal.ofReal (Real.sqrt
      (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner (η s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1))) < ⊤) :
    ∃ p : FTorus3, Tendsto η (𝓝[<] s0) (𝓝 p) := by
  let Λ := GenericTypeI.BamLongFlatTorus.periods
  let _ : MetricSpace FTorus3 := DifferentialGeometry.FlatTorus.torusMetricSpace Λ
  let _ : RiemannianBundle (fun x : FTorus3 =>
      TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) :=
    ⟨GenericTypeI.BamLongFlatTorus.flatTorusMetric.toRiemannianMetric⟩
  have hnorm_eq : ∀ s : ℝ,
      ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1‖ₑ =
        ENNReal.ofReal (Real.sqrt
          (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner (η s)
            (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1))) := fun s => by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  let μ : MeasureTheory.Measure ℝ :=
    (MeasureTheory.volume.restrict (Set.Ioo 0 s0)).withDensity
      (fun s => ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1‖ₑ)
  have hfin_int : ∫⁻ s in Set.Ioo 0 s0,
      ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1‖ₑ < ⊤ := by
    simp_rw [hnorm_eq]
    exact hfin
  have : MeasureTheory.IsFiniteMeasure μ := by
    constructor
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
    exact hfin_int
  let a : ℕ → ℝ := fun n => s0 - 1 / ((n : ℝ) + 1)
  have ha_anti : Antitone (fun n => Set.Ico (a n) s0) := by
    intro m n hmn
    apply Set.Ico_subset_Ico_left
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      gcongr
    linarith
  have ha_inter : (⋂ n : ℕ, Set.Ico (a n) s0) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : x < s0
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨n, ?_⟩
      intro h
      have h1 : a n ≤ x := h.1
      dsimp [a] at h1
      linarith
    · exact ⟨0, fun h => hx h.2⟩
  have hμ_tendsto : Tendsto (fun n => μ (Set.Ico (a n) s0)) atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n => (measurableSet_Ico : MeasurableSet (Set.Ico (a n) s0)).nullMeasurableSet)
      ha_anti ⟨0, MeasureTheory.measure_ne_top μ _⟩
    rwa [ha_inter, MeasureTheory.measure_empty] at ht
  have hcauchy : Cauchy (Filter.map η (𝓝[<] s0)) := by
    rw [EMetric.cauchy_iff]
    refine ⟨Filter.NeBot.ne Filter.map_neBot, fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := (hμ_tendsto.eventually (gt_mem_nhds hε)).exists
    let b : ℝ := max 0 (a n)
    have hb_lt : b < s0 := by
      refine max_lt hs0 ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [a]
      linarith
    refine ⟨η '' Set.Ico b s0, Filter.image_mem_map (Ico_mem_nhdsLT hb_lt), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have huv_le : ∀ {p q : ℝ}, p ∈ Set.Ico b s0 → q ∈ Set.Ico b s0 → p ≤ q →
        edist (η p) (η q) < ε := by
      intro p q hp hq hpq
      have hIcc : Set.Icc p q ⊆ Set.Ico 0 s0 := by
        intro z hz
        exact ⟨le_trans (le_trans (le_max_left 0 (a n)) hp.1) hz.1, lt_of_le_of_lt hz.2 hq.2⟩
      have hed := Manifold.riemannianEDist_le_pathELength
        ((hη_smooth.mono hIcc).of_le (by simp)) rfl rfl hpq
      have hpath : Manifold.pathELength (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η p q ≤
          μ (Set.Ico (a n) s0) := by
        rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
          MeasureTheory.withDensity_apply _ measurableSet_Ico,
          MeasureTheory.Measure.restrict_restrict measurableSet_Ico]
        apply MeasureTheory.lintegral_mono_set
        intro z hz
        exact ⟨⟨le_trans (le_trans (le_max_right 0 (a n)) hp.1) hz.1.le,
          lt_trans hz.2 hq.2⟩,
          ⟨lt_of_le_of_lt (le_trans (le_max_left 0 (a n)) hp.1) hz.1,
          lt_trans hz.2 hq.2⟩⟩
      have hed_eq : edist (η p) (η q) =
          Manifold.riemannianEDist (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (η p) (η q) := by
        rw [inducedMetricSpace_edist]
        rfl
      exact (hed_eq ▸ hed.trans hpath).trans_lt hn
    rcases le_total u v with huv | hvu
    · exact huv_le hu hv huv
    · rw [edist_comm]
      exact huv_le hv hu hvu
  obtain ⟨p, hp⟩ := isCompact_univ.exists_clusterPt (f := Filter.map η (𝓝[<] s0))
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  exact ⟨p, le_nhds_of_cauchy_adhp hcauchy (by simpa using hp)⟩
end

private theorem flatTorusSpacetime_complete_slice {s0 t : ℝ} (hs0 : 0 < s0)
    (ht : 0 ≤ t) (γ : ℝ → {x : FTorusX // -time x ≤ 0})
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) BKI4 ∞ (fun s : ℝ => (γ s).1) (Set.Ico 0 s0))
    (hγ0 : time (γ 0).1 = t)
    (hγt : ∀ s ∈ Set.Ico 0 s0, time (γ s).1 = t)
    (hLen :
      let _ := sliceCharted t ht
      let _ := sliceManifold t ht
      let _ : RiemannianBundle
          (fun x : DifferentialGeometry.Topology.Morse.LevelSetSpace time t =>
            TangentSpace BKI3 x) :=
        ⟨(@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _ ftorusChart
          BKI4 inferInstance ftorusSmooth metric time t time_contMDiff
          (time_regular_on_slice t ht)).toRiemannianMetric⟩
      Manifold.pathELength BKI3
        (fun s => if hs : s ∈ Set.Ico 0 s0 then
            (⟨(γ s).1, hγt s hs⟩ : DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
          else ⟨(γ 0).1, hγ0⟩)
        0 s0 < ⊤) :
    ∃ y : {x : FTorusX // -time x ≤ 0}, Tendsto γ (𝓝[<] s0) (𝓝 y) := by
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  let Φ := sliceToTorus t ht
  let γs : ℝ → DifferentialGeometry.Topology.Morse.LevelSetSpace time t := fun s =>
    if hs : s ∈ Set.Ico 0 s0 then ⟨(γ s).1, hγt s hs⟩ else ⟨(γ 0).1, hγ0⟩
  have hγs_eq : Set.EqOn γs (fun s => Φ.symm (γ s).1.1) (Set.Ico 0 s0) := by
    intro s hs
    simp only [γs, hs, ↓reduceDIte]
    apply Φ.injective
    change Φ ⟨(γ s).1, hγt s hs⟩ = Φ (Φ.symm (γ s).1.1)
    rw [sliceToTorus_apply, Φ.apply_symm_apply]
  have hγs_smooth : ContMDiffOn 𝓘(ℝ, ℝ) BKI3 ∞ γs (Set.Ico 0 s0) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun s => (γ s).1.1) (Set.Ico 0 s0) :=
      contMDiff_fst.comp_contMDiffOn (toProd.contMDiff.comp_contMDiffOn hγ)
    exact (Φ.symm.contMDiff.comp_contMDiffOn h1).congr hγs_eq
  let η : ℝ → FTorus3 := fun s => sliceProj t (γs s)
  have hη_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ η (Set.Ico 0 s0) :=
    (sliceProj_contMDiff t ht).comp_contMDiffOn hγs_smooth
  obtain ⟨C, hCpos, hC⟩ := norm_mfderiv_sliceProj_le t ht
  have hfin_γs : ∫⁻ s in Set.Ioo 0 s0, ‖mfderiv 𝓘(ℝ, ℝ) BKI3 γs s 1‖ₑ < ⊤ := by
    rw [← Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    exact hLen
  have hbound : ∀ s ∈ Set.Ioo 0 s0,
      ENNReal.ofReal (Real.sqrt
        (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner (η s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1))) ≤
        ENNReal.ofReal C * ‖mfderiv 𝓘(ℝ, ℝ) BKI3 γs s 1‖ₑ := by
    intro s hs
    have hinner := torMetric_inner_self_eq_norm_sq (η s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)
    rw [hinner, Real.sqrt_sq (norm_nonneg _)]
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s =
        (mfderiv BKI3 (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (sliceProj t) (γs s)).comp
          (mfderiv 𝓘(ℝ, ℝ) BKI3 γs s) := by
      have h1 : MDifferentiableAt BKI3 (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (sliceProj t) (γs s) :=
        (sliceProj_contMDiff t ht).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) BKI3 γs s :=
        (hγs_smooth s (Set.Ioo_subset_Ico_self hs)).mdifferentiableWithinAt
          (by decide : (∞ : WithTop ℕ∞) ≠ 0) |>.mdifferentiableAt
          (Ico_mem_nhds hs.1 hs.2)
      exact mfderiv_comp s h1 h2
    rw [hcomp, ContinuousLinearMap.comp_apply]
    calc ENNReal.ofReal ‖mfderiv BKI3 (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (sliceProj t) (γs s)
          (mfderiv 𝓘(ℝ, ℝ) BKI3 γs s 1)‖
        ≤ ENNReal.ofReal (C * ‖mfderiv 𝓘(ℝ, ℝ) BKI3 γs s 1‖) :=
          ENNReal.ofReal_le_ofReal (hC (γs s) _)
      _ = ENNReal.ofReal C * ‖mfderiv 𝓘(ℝ, ℝ) BKI3 γs s 1‖ₑ := by
          rw [ENNReal.ofReal_mul hCpos.le, ofReal_norm]
  have hfin_η : ∫⁻ s in Set.Ioo 0 s0, ENNReal.ofReal (Real.sqrt
      (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner (η s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1))) < ⊤ := by
    calc ∫⁻ s in Set.Ioo 0 s0, ENNReal.ofReal (Real.sqrt
          (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner (η s)
            (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)))
        ≤ ∫⁻ s in Set.Ioo 0 s0, ENNReal.ofReal C * ‖mfderiv 𝓘(ℝ, ℝ) BKI3 γs s 1‖ₑ :=
          MeasureTheory.lintegral_mono_ae
            (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo hbound)
      _ = ENNReal.ofReal C * ∫⁻ s in Set.Ioo 0 s0, ‖mfderiv 𝓘(ℝ, ℝ) BKI3 γs s 1‖ₑ :=
          MeasureTheory.lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_γs
  obtain ⟨p, hp⟩ := tendsto_of_lintegral_intrinsic_torus hs0 η hη_smooth hfin_η
  let z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t := Φ.symm p
  have hγs_lim : Tendsto γs (𝓝[<] s0) (𝓝 z) := by
    have heq : (fun s => Φ.symm (η s)) = γs := by
      funext s
      apply Φ.injective
      change Φ (Φ.symm (η s)) = Φ (γs s)
      rw [Φ.apply_symm_apply, sliceToTorus_apply]
      rfl
    rw [← heq]
    exact Φ.symm.continuous.continuousAt.tendsto.comp hp
  refine ⟨⟨z.1, by rw [z.2]; linarith⟩, ?_⟩
  rw [tendsto_subtype_rng]
  have hev : (fun s => (γ s).1) =ᶠ[𝓝[<] s0] (fun s => (γs s).1) := by
    filter_upwards [Ico_mem_nhdsLT hs0] with s hs
    simp only [γs, hs, ↓reduceDIte]
  exact (continuous_subtype_val.continuousAt.tendsto.comp hγs_lim).congr' hev.symm

private theorem flatTorusSpacetime_complete_traj {s0 t0 : ℝ} (hs0 : 0 < s0)
    (γ : ℝ → {x : FTorusX // -time x ≤ 0}) (σ : ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) BKI4 ∞ (fun s : ℝ => (γ s).1) (Set.Ico 0 s0))
    (hTime : ∀ s ∈ Set.Ico 0 s0, time (γ s).1 ∈ Set.Icc 0 t0)
    (hTraj : ∀ s ∈ Set.Ico 0 s0,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) BKI4 (fun u : ℝ => (γ u).1) (Set.Ico 0 s0) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (σ • timeVec (γ s).1))) :
    ∃ y : {x : FTorusX // -time x ≤ 0}, Tendsto γ (𝓝[<] s0) (𝓝 y) := by
  let η : ℝ → FTorus3 := fun s => (γ s).1.1
  have hη_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ η (Set.Ico 0 s0) :=
    contMDiff_fst.comp_contMDiffOn (toProd.contMDiff.comp_contMDiffOn hγ)
  have hη_deriv : ∀ s ∈ Set.Ico 0 s0,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η (Set.Ico 0 s0) s 0 := by
    intro s hs
    have hprod := (toProd.contMDiff.mdifferentiableAt (x := (γ s).1) (by simp)).hasMFDerivAt
    have h1 := hprod.comp_hasMFDerivWithinAt s (hTraj s hs)
    have hfst := (mdifferentiableAt_fst (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (I' := 𝓘(ℝ, ℝ)) (x := toProd (γ s).1)).hasMFDerivAt
    have h2 := hfst.comp_hasMFDerivWithinAt s h1
    have h2' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η (Set.Ico 0 s0) s
        ((mfderiv IProd (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) Prod.fst (toProd (γ s).1)).comp
          ((mfderiv BKI4 IProd toProd (γ s).1).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (σ • timeVec (γ s).1)))) := h2
    rw [mfderiv_toProd, mfderiv_fst, timeVec_eq] at h2'
    refine h2'.congr_mfderiv ?_
    ext
    change (productToBK4.symm
      (((1 : ℝ →L[ℝ] ℝ) 1) • (σ • productToBK4 (0, 1)))).1 = 0
    rw [map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    simp only [Prod.smul_fst, smul_zero]
  have hfin_η : ∫⁻ s in Set.Ioo 0 s0, ENNReal.ofReal (Real.sqrt
      (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner (η s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1))) < ⊤ := by
    have hzero : ∀ s ∈ Set.Ioo 0 s0, ENNReal.ofReal (Real.sqrt
        (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner (η s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1))) ≤ 0 := by
      intro s hs
      have hd := (hη_deriv s (Set.Ioo_subset_Ico_self hs)).hasMFDerivAt
        (Ico_mem_nhds hs.1 hs.2)
      have h0 : (0 : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ]
          TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (η s)) 1 = 0 := rfl
      rw [hd.mfderiv, h0, torMetric_inner_self_eq_norm_sq, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_zero,
        ENNReal.ofReal_zero, le_refl]
    calc ∫⁻ s in Set.Ioo 0 s0, ENNReal.ofReal (Real.sqrt
          (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner (η s)
            (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) η s 1)))
        ≤ ∫⁻ _ in Set.Ioo 0 s0, (0 : ℝ≥0∞) :=
          MeasureTheory.lintegral_mono_ae
            (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo hzero)
      _ < ⊤ := by simp
  obtain ⟨p, hη_tendsto⟩ := tendsto_of_lintegral_intrinsic_torus hs0 η hη_smooth hfin_η
  let τ : ℝ → ℝ := fun s => (γ s).1.2
  have hτ_deriv : ∀ s ∈ Set.Ico 0 s0,
      HasFDerivWithinAt (fun u => τ u - σ * u) (0 : ℝ →L[ℝ] ℝ) (Set.Ico 0 s0) s := by
    intro s hs
    have htime := (time_contMDiff.mdifferentiableAt (x := (γ s).1) (by simp)).hasMFDerivAt
    have hcomp := htime.comp_hasMFDerivWithinAt s (hTraj s hs)
    have hval : ((mfderiv BKI4 𝓘(ℝ, ℝ) time (γ s).1).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (σ • timeVec (γ s).1))) =
        σ • ContinuousLinearMap.id ℝ ℝ := by
      ext
      change mfderiv BKI4 𝓘(ℝ, ℝ) time (γ s).1
        (((1 : ℝ →L[ℝ] ℝ) 1) • (σ • timeVec (γ s).1)) = σ • (1 : ℝ)
      have h1 : (1 : ℝ →L[ℝ] ℝ) 1 = 1 := rfl
      rw [h1, one_smul, map_smul, timeVec_time]
      simp only [smul_eq_mul]
      exact smul_eq_mul σ 1
    have hcomp' : HasFDerivWithinAt τ (σ • ContinuousLinearMap.id ℝ ℝ) (Set.Ico 0 s0) s := by
      have hc := hcomp.congr_mfderiv hval
      convert hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hc
      rfl
    have hlin : HasFDerivWithinAt (fun u => σ * u) (σ • ContinuousLinearMap.id ℝ ℝ)
        (Set.Ico 0 s0) s :=
      ((hasFDerivAt_id s).const_mul σ).hasFDerivWithinAt
    have hsub := hcomp'.sub hlin
    rw [sub_self] at hsub
    exact hsub
  have hIco_ud : UniqueDiffOn ℝ (Set.Ico 0 s0) := uniqueDiffOn_Ico 0 s0
  have hτ_eq : ∀ s ∈ Set.Ico 0 s0, τ s = τ 0 + σ * s := by
    intro s hs
    have hsub := Convex.is_const_of_fderivWithin_eq_zero (convex_Ico 0 s0)
      (fun v hv => (hτ_deriv v hv).differentiableWithinAt)
      (fun v hv => (hτ_deriv v hv).fderivWithin (hIco_ud v hv))
      hs ⟨le_rfl, hs0⟩
    simp only [mul_zero, sub_zero] at hsub
    linarith
  have hτ_tendsto : Tendsto τ (𝓝[<] s0) (𝓝 (τ 0 + σ * s0)) := by
    have hlim : Tendsto (fun s => τ 0 + σ * s) (𝓝[<] s0) (𝓝 (τ 0 + σ * s0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hs0] with s hs
    exact (hτ_eq s hs).symm
  have hmem_Icc : τ 0 + σ * s0 ∈ Set.Icc 0 t0 := by
    refine isClosed_Icc.mem_of_tendsto hτ_tendsto ?_
    filter_upwards [Ico_mem_nhdsLT hs0] with s hs
    exact hTime s hs
  refine ⟨⟨(p, τ 0 + σ * s0), by change -(τ 0 + σ * s0) ≤ 0; linarith [hmem_Icc.1]⟩, ?_⟩
  rw [tendsto_subtype_rng]
  exact hη_tendsto.prodMk_nhds hτ_tendsto

/-- `flatTorusSpacetime` is `(r0, t0)`-complete for all `r0 > 0` and `t0 > 0`. -/
theorem flatTorusSpacetime_complete (r0 t0 : ℝ) (hr0 : 0 < r0) (ht0 : 0 < t0) :
    IsComplete flatTorusSpacetime r0 t0 := by
  refine ⟨hr0.le, ht0.le, ?_⟩
  intro s0 hs0 γ hγ hTime _ hKind
  let γX : ℝ → {x : FTorusX // -time x ≤ 0} := γ
  rcases hKind with ⟨t, ht, hγ0, hγt, hLen⟩ | hPos | hNeg
  · exact flatTorusSpacetime_complete_slice hs0 ht γX hγ hγ0 hγt hLen
  · refine flatTorusSpacetime_complete_traj hs0 γX 1 hγ hTime ?_
    intro s hs
    have hp := hPos s hs
    have heq : (1 : ℝ) • timeVec (γX s).1 = flatTorusSpacetime.timeVec (γ s).1 :=
      one_smul ℝ _
    rw [heq]
    exact hp
  · refine flatTorusSpacetime_complete_traj hs0 γX (-1) hγ hTime ?_
    intro s hs
    have hn := hNeg s hs
    have heq : (-1 : ℝ) • timeVec (γX s).1 = -flatTorusSpacetime.timeVec (γ s).1 :=
      neg_one_smul ℝ _
    rw [heq]
    exact hn

/-- The identity partial diffeomorphism on a spacetime, with source and target
`Set.univ`.  It is the comparison map for the closed-slab witness: its source
contains the entire closed slab `S.Slab T`, including the terminal slice
`timeOn = T`. -/
def phiHatId (S : RicciFlowSpacetime) :
    PartialDiffeomorph (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4) S.Space S.Space ∞ :=
  DifferentialGeometry.PartialDiffeomorph.refl
    (I := modelWithCornersEuclideanHalfSpace 4) S.Space

@[simp] theorem phiHatId_apply (S : RicciFlowSpacetime) (x : S.Space) :
    phiHatId S x = x := rfl

@[simp] theorem phiHatId_symm_apply (S : RicciFlowSpacetime) (x : S.Space) :
    (phiHatId S).symm x = x := rfl

@[simp] theorem phiHatId_source (S : RicciFlowSpacetime) :
    (phiHatId S).source = Set.univ := rfl

@[simp] theorem phiHatId_target (S : RicciFlowSpacetime) :
    (phiHatId S).target = Set.univ := rfl

@[simp] theorem phiHatId_image (S : RicciFlowSpacetime) (U : Set S.Space) :
    phiHatId S '' U = U := by
  change (id : S.Space → S.Space) '' U = U
  rw [Set.image_id]

@[simp] theorem phiHatId_symm_image (S : RicciFlowSpacetime) (U : Set S.Space) :
    (phiHatId S).symm '' U = U := by
  change (id : S.Space → S.Space) '' U = U
  rw [Set.image_id]

/-- The source of `phiHatId` contains every point of every closed slab. -/
theorem slab_subset_phiHatId_source (S : RicciFlowSpacetime) (T : ℝ) :
    S.Slab T ⊆ (phiHatId S).source := by
  intro x _
  rw [phiHatId_source]
  exact Set.mem_univ x

/-- The target of `phiHatId` contains every point of every closed slab. -/
theorem slab_subset_phiHatId_target (S : RicciFlowSpacetime) (T : ℝ) :
    S.Slab T ⊆ (phiHatId S).target := by
  intro x _
  rw [phiHatId_target]
  exact Set.mem_univ x

private theorem ckNormAt_eq_zero_of_eq
    {M : Type} [TopologicalSpace M] [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M]
    [T2Space M] (k : ℕ) (g₁ g₂ : SmoothRiemannianMetric BKI3 M)
    (h : g₁ = g₂) (y : M) :
    ckNormAt g₁ g₂ k y = 0 := by
  unfold ckNormAt
  simp_rw [metricDerivNorm_eq_zero_of_eq _ g₁ g₂ g₂ h y]
  rw [Finset.sum_const_zero]

/-- `MetricCloseOnCE` holds for `(S, S)`, the closed slab `S.Slab T`, and the
identity partial diffeomorphism `phiHatId S`, for every `δ > 0`, `r > 0`, `E ≥ 0`.
The predicate quantifies over every `t ≥ 0`, so it includes the terminal time
`t = T`; this is where the closed-slab domain, rather than `{timeOn < T}`, is used. -/
theorem metricCloseOnCE_phiHatId (S : RicciFlowSpacetime) (T δ r E : ℝ)
    (hδ : 0 < δ) (hr : 0 < r) :
    MetricCloseOnCE S S (S.Slab T) (phiHatId S) δ r E := by
  refine ⟨slab_subset_phiHatId_source S T, ?_⟩
  intro t ht _ _
  let _ := S.sliceChartedSpace t ht
  let _ := S.sliceIsManifold t ht
  refine ⟨DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3) (S.Slice t), ?_, ?_⟩
  · intro x _
    rfl
  · intro x _
    refine ⟨Set.mem_univ x, ?_⟩
    dsimp only
    let Uop : TopologicalSpace.Opens (S.Slice t) :=
      ⟨(DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3) (S.Slice t)).source,
        (DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3) (S.Slice t)).open_source⟩
    have hscaled := pullbackMetricOn_refl_eq_restrictOpen (S.sliceMetric t ht) Uop Set.Subset.rfl
    rw [metricDerivNorm_eq_zero_of_eq 0 _ _ _ hscaled ⟨x, Set.mem_univ x⟩]
    have hrm : 0 ≤ rmNorm (S.sliceMetric t ht) x := Real.sqrt_nonneg _
    positivity

/-- At the terminal time `T`, the identity comparison satisfies the exact
pointwise order-zero tensor-norm estimate of `MetricCloseOnCE` on the terminal
slice: `metricDerivNorm 0` of the pullback metric difference is at most
`δ r^{2E} (|Rm| + 1)^E` (BK Theorem 1.5, published p. 13; arXiv v2 line 587).
This is the `t = T` instance of `metricCloseOnCE_phiHatId`, made explicit so
that coverage of the terminal slice is not merely vacuous. -/
theorem flatTorusSpacetime_terminal_slice_metricClose
    (T δ r E : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ) (hr : 0 < r) :
    letI := flatTorusSpacetime.sliceChartedSpace T hT
    letI := flatTorusSpacetime.sliceIsManifold T hT
    ∃ ΦT : PartialDiffeomorph BKI3 BKI3
        (flatTorusSpacetime.Slice T) (flatTorusSpacetime.Slice T) ∞,
      (∀ x : flatTorusSpacetime.Slice T,
        sliceToSpace flatTorusSpacetime T hT x ∈ flatTorusSpacetime.Slab T →
          sliceToSpace flatTorusSpacetime T hT (ΦT x) =
            phiHatId flatTorusSpacetime
              (sliceToSpace flatTorusSpacetime T hT x)) ∧
      (∀ (x : flatTorusSpacetime.Slice T)
          (_hx : sliceToSpace flatTorusSpacetime T hT x ∈ flatTorusSpacetime.Slab T),
        ∃ hx : x ∈ ΦT.source,
          let Uop : TopologicalSpace.Opens (flatTorusSpacetime.Slice T) :=
            ⟨ΦT.source, ΦT.open_source⟩
          let scaled := DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn ΦT Uop
            (fun _ hx => hx) (flatTorusSpacetime.sliceMetric T hT)
          let src := (flatTorusSpacetime.sliceMetric T hT).restrictOpen Uop
          DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 scaled src src
              ⟨x, hx⟩
            ≤ δ * r ^ (2 * E) *
              (rmNorm (flatTorusSpacetime.sliceMetric T hT) x + 1) ^ E) :=
  (metricCloseOnCE_phiHatId flatTorusSpacetime T δ r E hδ hr).2 T hT

/-- The inverse of `phiHatId S` (which is `id`) evolves by the harmonic map heat
flow on the closed slab `S.Slab T`.  The heat-flow equation is tested on
`interior (S.Slab T) = {x | S.timeOn x < T}`, matching BK Definition 6.19, and
the closed slab is exactly the right domain for the slice-tension test: every
slice point at the time of an interior point still lies in the closed slab. -/
theorem evolvesByHarmonicMapHeatFlow_phiHatId (S : RicciFlowSpacetime) (T : ℝ) :
    EvolvesByHarmonicMapHeatFlow S S
      (fun y => (phiHatId S).symm y) (S.Slab T) := by
  classical
  have hfun : (fun y => (phiHatId S).symm y) = fun x : S.Space => x := rfl
  rw [hfun]
  refine ⟨⟨0, fun y _ => by simp⟩, contMDiff_id.contMDiffOn, ?_⟩
  intro y hy
  have hyT : S.timeOn y ≤ T := by
    have h : y ∈ S.Slab T := interior_subset hy
    simpa [RicciFlowSpacetime.Slab] using h
  dsimp only
  have hz_mem : ∀ z : S.Slice (S.timeOn y),
      (⟨z.1, by change -S.time z.1 ≤ 0; rw [z.2]; linarith [S.timeOn_nonneg y]⟩ : S.Space) ∈
        S.Slab T := fun z => by
    change S.time z.1 ≤ T
    rw [z.2]
    exact hyT
  simp only [hz_mem, dite_eq_left, chartTension_subtype_id_apply]
  have hself : mfderiv (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4) (fun x : S.Space => x) y =
      ContinuousLinearMap.id ℝ (TangentSpace (modelWithCornersEuclideanHalfSpace 4) y) := by
    rw [show (fun x : S.Space => x) = id from rfl]
    exact mfderiv_id
  rw [hself, ContinuousLinearMap.id_apply, spaceToAmbient_ambientToSpace]
  simp only [zero_smul, map_zero, Finset.sum_const_zero, add_zero]

/-- The closed-slab comparison domain `Uhat` for the flat-torus witness:
`Uhat = {x | timeOn x <= T}`, including the terminal slice `timeOn = T`. -/
def flatTorusUhat (T : ℝ) : Set flatTorusSpacetime.Space :=
  flatTorusSpacetime.Slab T

/-- The closed-slab comparison domain `Uhat'` for the flat-torus witness:
`Uhat' = {y | timeOn y <= T}`, including the terminal slice `timeOn = T`. -/
def flatTorusUhat' (T : ℝ) : Set flatTorusSpacetime.Space :=
  flatTorusSpacetime.Slab T

@[simp] theorem flatTorusUhat_eq (T : ℝ) :
    flatTorusUhat T =
      {x : flatTorusSpacetime.Space | flatTorusSpacetime.timeOn x ≤ T} := rfl

@[simp] theorem flatTorusUhat'_eq (T : ℝ) :
    flatTorusUhat' T =
      {y : flatTorusSpacetime.Space | flatTorusSpacetime.timeOn y ≤ T} := rfl

/-- The flat-torus witness covers its terminal slice `timeOn = T`: every
terminal-slice point belongs to both closed-slab comparison domains `Uhat` and
`Uhat'`, and `MetricCloseOnCE` holds on `Uhat` (a predicate quantified over all
`t >= 0`, in particular over `t = T`). -/
theorem flatTorusSpacetime_terminal_slice_witness
    (T δ r E : ℝ) (hδ : 0 < δ) (hr : 0 < r) :
    (∀ x : flatTorusSpacetime.Space, flatTorusSpacetime.timeOn x = T →
      x ∈ flatTorusUhat T ∧ x ∈ flatTorusUhat' T) ∧
    MetricCloseOnCE flatTorusSpacetime flatTorusSpacetime
      (flatTorusUhat T) (phiHatId flatTorusSpacetime) δ r E := by
  refine ⟨?_, ?_⟩
  · intro x hx
    constructor <;>
      simp [flatTorusUhat, flatTorusUhat', RicciFlowSpacetime.Slab, hx]
  · simpa [flatTorusUhat] using
      metricCloseOnCE_phiHatId flatTorusSpacetime T δ r E hδ hr

/-- Corrected non-vacuity witness for `BKStrongStabilityFullStatement`: for every
`E ≥ 0`, `εcan > 0`, `δ > 0`, `T > 0`, `ε > 0`, `0 < r ≤ 1` with `ε * r < 1`,
`(flatTorusSpacetime, flatTorusSpacetime)` with `U0 = U0' = Set.univ` and
`phi0 = PartialDiffeomorph.refl` satisfies EVERY hypothesis of
`BKStrongStabilityFullStatement`, and `Uhat = Uhat' = {x | timeOn x <= T}` with
`phiHat = phiHatId flatTorusSpacetime` satisfies EVERY conclusion, including
coverage of the terminal slice `timeOn = T`.

Note on `hεr : ε * r < 1`: this is the corrected version of the packet's impossible
universal `∀ ε > 0, ∀ 0 < r ≤ 1, ...`, which cannot hold when `ε * r ≥ 1` because
`SatisfiesCanonicalNeighborhood` (`Spacetime.lean:629-631`) enforces `r1 < r2`
(`satisfiesCanonicalNeighborhood_scale_lt`) and `BKStrongStabilityFullStatement`
instantiates it with `r1 = ε * r` and `r2 = 1`. -/
theorem bkStrongStability_nonvacuity_flatTorus
    (E : ℝ) (_hE : 0 ≤ E) (εcan : ℝ) (hεcan : 0 < εcan)
    (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (hT : 0 < T)
    (ε : ℝ) (hε : 0 < ε) (r : ℝ) (hr : 0 < r) (_hr1 : r ≤ 1) (hεr : ε * r < 1) :
    let S := flatTorusSpacetime
    let U0 : Set (S.Slice 0) := Set.univ
    let U0' : Set (S.Slice 0) := Set.univ
    let phi0 : PartialDiffeomorph BKI3 BKI3 (S.Slice 0) (S.Slice 0) ∞ :=
      DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3) (S.Slice 0)
    (RicciFlowSpacetime.IsOrientableSpacetime S ∧
      RicciFlowSpacetime.IsOrientableSpacetime S ∧
      IsComplete S (ε * r) T ∧
      IsComplete S (ε * r) T ∧
      SatisfiesCanonicalNeighborhood S εcan hεcan (ε * r) 1 Set.univ ∧
      SatisfiesCanonicalNeighborhood S εcan hεcan (ε * r) 1 Set.univ ∧
      IsOpen U0 ∧
      IsOpen U0' ∧
      U0 = phi0.source ∧
      U0' = phi0.target ∧
      phi0 '' U0 = U0' ∧
      (∀ x : S.Slice 0, x ∉ U0 → ((ε * r) ^ 2)⁻¹ ≤ rmNorm (S.sliceMetric 0 le_rfl) x) ∧
      InitialMetricClose S S U0 phi0 ε r E ∧
      (∀ y : S.Slice 0, y ∈ U0' →
        0 < curvatureScaleAt (N := S.Slice 0) (S.sliceMetric 0 le_rfl) y →
        curvatureScaleAt (N := S.Slice 0) (S.sliceMetric 0 le_rfl) y < 1 →
        SatisfiesCanonicalNeighborhoodAt εcan hεcan (S.sliceMetric 0 le_rfl) y)) ∧
    (let Uhat : Set S.Space := S.Slab T
     let Uhat' : Set S.Space := S.Slab T
     let phiHat := phiHatId S
     Uhat ⊆ S.Slab T ∧
     (∃ W : Set S.Space, IsOpen W ∧ Uhat = W ∩ S.Slab T) ∧
     Uhat' ⊆ S.Slab T ∧
     (∃ W' : Set S.Space, IsOpen W' ∧ Uhat' = W' ∩ S.Slab T) ∧
     Uhat ⊆ phiHat.source ∧
     Uhat' ⊆ phiHat.target ∧
     phiHat '' Uhat = Uhat' ∧
     phiHat.symm '' Uhat' = Uhat ∧
     (∀ x ∈ Uhat, S.timeOn (phiHat x) = S.timeOn x) ∧
     (∀ x : S.Slice 0, x ∈ U0 → ∀ hx : 0 ≤ S.time x.1,
       (⟨x.1, by change -S.time x.1 ≤ 0; linarith⟩ : S.Space) ∈ Uhat →
         (phiHat ⟨x.1, by change -S.time x.1 ≤ 0; linarith⟩).1 = (phi0 x).1) ∧
     MetricCloseOnCE S S Uhat phiHat δ r E ∧
     EvolvesByHarmonicMapHeatFlow S S (fun y => phiHat.symm y) Uhat' ∧
     (∀ x : S.Space, S.timeOn x ≤ T → x ∉ Uhat → (r ^ 2)⁻¹ ≤ S.sliceRmNormAt x) ∧
     ((∀ y : S.Space, S.timeOn y = 0 → y ∉ sliceSetToSpace S 0 U0' →
         ((ε * r) ^ 2)⁻¹ ≤ S.sliceRmNormAt y) →
       ∀ y : S.Space, S.timeOn y ≤ T → y ∉ Uhat' →
         (r ^ 2)⁻¹ ≤ S.sliceRmNormAt y)) := by
  dsimp only
  have hρ0 : ∀ y : flatTorusSpacetime.Slice 0,
      curvatureScaleAt (N := flatTorusSpacetime.Slice 0)
        (flatTorusSpacetime.sliceMetric 0 le_rfl) y = ⊤ := fun y => by
    let _ := flatTorusSpacetime.sliceChartedSpace 0 le_rfl
    let _ := flatTorusSpacetime.sliceIsManifold 0 le_rfl
    have hscalar : scalarPlus (flatTorusSpacetime.sliceMetric 0 le_rfl) y = 0 := by
      rw [scalarPlus, flatTorusSpacetime_slice_scalar_zero 0 le_rfl y, max_self]
    exact curvatureScaleAt_eq_top_of_flat
      (flatTorusSpacetime.sliceMetric 0 le_rfl) y hscalar
      (flatTorusSpacetime_slice_rmNorm_zero 0 le_rfl y)
  have hcomp := flatTorusSpacetime_complete (ε * r) T (mul_pos hε hr) hT
  have hcan := flatTorusSpacetime_canonicalNeighborhood εcan hεcan (r1 := ε * r) (r2 := 1)
    (mul_pos hε hr).le hεr
  refine ⟨?_, ?_⟩
  · refine ⟨flatTorusSpacetime_orientable, flatTorusSpacetime_orientable, hcomp, hcomp,
      hcan, hcan, isOpen_univ, isOpen_univ, rfl, rfl, ?_, ?_,
      flatTorusSpacetime_initialClose ε r E hε hr, ?_⟩
    · ext x
      simp [DifferentialGeometry.PartialDiffeomorph.refl]
    · intro x hx
      exact (hx (Set.mem_univ x)).elim
    · intro y _ _ hlt
      rw [hρ0 y] at hlt
      exact (not_top_lt hlt).elim
  · refine ⟨Set.Subset.rfl, ⟨Set.univ, isOpen_univ, ?_⟩, Set.Subset.rfl,
      ⟨Set.univ, isOpen_univ, ?_⟩,
      slab_subset_phiHatId_source flatTorusSpacetime T,
      slab_subset_phiHatId_target flatTorusSpacetime T, ?_, ?_, ?_, ?_,
      metricCloseOnCE_phiHatId flatTorusSpacetime T δ r E hδ hr,
      evolvesByHarmonicMapHeatFlow_phiHatId flatTorusSpacetime T, ?_, ?_⟩
    · ext x
      simp
    · ext x
      simp
    · simpa [phiHatId] using
        phiHatId_image flatTorusSpacetime (flatTorusSpacetime.Slab T)
    · simpa [phiHatId] using
        phiHatId_symm_image flatTorusSpacetime (flatTorusSpacetime.Slab T)
    · intro x _
      rfl
    · intro _ _ _ _
      rfl
    · intro x hx hnot
      exact (hnot hx).elim
    · intro _ y hy hnot
      exact (hnot hy).elim

/-- The existential instantiation of `BKStrongStabilityFullStatement` restricted to
`(flatTorusSpacetime, flatTorusSpacetime)` (choosing `E_min = 0`, `εcan = 1`, `ε = 1 / 2`). -/
theorem bkStrongStability_flatTorus_instantiation :
    ∃ E_min : ℝ, 0 ≤ E_min ∧
    ∀ (E : ℝ), E_min ≤ E →
    ∃ εcan : ℝ, ∃ hεcan : 0 < εcan,
    (∀ (δ : ℝ), 0 < δ → ∀ (T : ℝ), 0 < T →
      ∃ ε : ℝ, ∃ _hε : 0 < ε,
      ∀ (r : ℝ), 0 < r → r ≤ 1 →
      let S := flatTorusSpacetime
      RicciFlowSpacetime.IsOrientableSpacetime S ∧
      IsComplete S (ε * r) T ∧
      SatisfiesCanonicalNeighborhood S εcan hεcan (ε * r) 1 Set.univ ∧
      ∃ (U0 : Set (S.Slice 0)) (U0' : Set (S.Slice 0))
        (phi0 : PartialDiffeomorph BKI3 BKI3 (S.Slice 0) (S.Slice 0) ∞),
        IsOpen U0 ∧ IsOpen U0' ∧ U0 = phi0.source ∧ U0' = phi0.target ∧ phi0 '' U0 = U0' ∧
        (∀ x : S.Slice 0, x ∉ U0 → ((ε * r) ^ 2)⁻¹ ≤ rmNorm (S.sliceMetric 0 le_rfl) x) ∧
        InitialMetricClose S S U0 phi0 ε r E ∧
        (∀ y : S.Slice 0, y ∈ U0' →
          0 < curvatureScaleAt (N := S.Slice 0) (S.sliceMetric 0 le_rfl) y →
          curvatureScaleAt (N := S.Slice 0) (S.sliceMetric 0 le_rfl) y < 1 →
          SatisfiesCanonicalNeighborhoodAt εcan hεcan (S.sliceMetric 0 le_rfl) y) ∧
        ∃ (Uhat : Set S.Space) (Uhat' : Set S.Space)
          (phiHat : PartialDiffeomorph (modelWithCornersEuclideanHalfSpace 4)
            (modelWithCornersEuclideanHalfSpace 4) S.Space S.Space ∞),
          Uhat ⊆ S.Slab T ∧
          (∃ W : Set S.Space, IsOpen W ∧ Uhat = W ∩ S.Slab T) ∧
          Uhat' ⊆ S.Slab T ∧
          (∃ W' : Set S.Space, IsOpen W' ∧ Uhat' = W' ∩ S.Slab T) ∧
          Uhat ⊆ phiHat.source ∧
          Uhat' ⊆ phiHat.target ∧
          phiHat '' Uhat = Uhat' ∧
          phiHat.symm '' Uhat' = Uhat ∧
          (∀ x ∈ Uhat, S.timeOn (phiHat x) = S.timeOn x) ∧
          (∀ x : S.Slice 0, x ∈ U0 → ∀ hx : 0 ≤ S.time x.1,
            (⟨x.1, by change -S.time x.1 ≤ 0; linarith⟩ : S.Space) ∈ Uhat →
              (phiHat ⟨x.1, by change -S.time x.1 ≤ 0; linarith⟩).1 =
                (phi0 x).1) ∧
          MetricCloseOnCE S S Uhat phiHat δ r E ∧
          EvolvesByHarmonicMapHeatFlow S S (fun y => phiHat.symm y) Uhat' ∧
          (∀ x : S.Space, S.timeOn x ≤ T → x ∉ Uhat →
            (r ^ 2)⁻¹ ≤ S.sliceRmNormAt x) ∧
          ((∀ y : S.Space, S.timeOn y = 0 → y ∉ sliceSetToSpace S 0 U0' →
              ((ε * r) ^ 2)⁻¹ ≤ S.sliceRmNormAt y) →
            ∀ y : S.Space, S.timeOn y ≤ T → y ∉ Uhat' →
              (r ^ 2)⁻¹ ≤ S.sliceRmNormAt y)) := by
  refine ⟨0, le_rfl, fun E hE => ⟨1, one_pos, fun δ hδ T hT => ⟨1 / 2, by norm_num, ?_⟩⟩⟩
  intro r hr hr1
  have h := bkStrongStability_nonvacuity_flatTorus E hE 1 one_pos δ hδ T hT (1 / 2)
    (by norm_num) r hr hr1 (by linarith)
  rcases h with ⟨⟨ho, _, hc, _, hcan, _, hU0, hU0', hs0, ht0, himg, hOut, hInit, hCan0⟩,
    hconc⟩
  exact ⟨ho, hc, hcan, Set.univ, Set.univ,
    DifferentialGeometry.PartialDiffeomorph.refl (I := BKI3) (flatTorusSpacetime.Slice 0),
    hU0, hU0', hs0, ht0, himg, hOut, hInit, hCan0,
    flatTorusSpacetime.Slab T, flatTorusSpacetime.Slab T,
    phiHatId flatTorusSpacetime, hconc⟩

/-! ### A spatially rescaled flat-torus spacetime

The following gives a second spacetime on the same carrier: the stationary flat
torus whose *spatial* metric is a constant rescaling `c • g_{T^3}`, the time
direction staying unit.  Its slices are the same manifolds as those of
`flatTorusSpacetime`, but their metrics differ by the constant factor `c`, so
the identity comparison has order-zero error `|c - 1| * sqrt 3` (computed by
`metricDerivNorm_scaleMetric_self`).  Since the spatial metric is flat and
static, the Ricci flow equation holds (both sides vanish), and
`ricciTensor_scaleMetric` shows the Ricci tensor is unchanged by the rescaling.
-/

/-- The spatially rescaled product metric `c * g_{T^3} + dt^2`. -/
def prodMetricScale (c : ℝ) (hc : 0 < c) : SmoothRiemannianMetric IProd FTorusX :=
  (DifferentialGeometry.scaleMetric c hc
    GenericTypeI.BamLongFlatTorus.flatTorusMetric).prod
      (DifferentialGeometry.euclideanMetric (E := ℝ))

/-- Pointwise product-metric formula for `c * g_{T^3} + dt^2`. -/
theorem prodMetricScale_inner_apply (c : ℝ) (hc : 0 < c) (x : FTorusX) (v w : ProdModel) :
    (prodMetricScale c hc).inner x ((tangentSpaceCastModel IProd x).symm v)
        ((tangentSpaceCastModel IProd x).symm w) =
      c * GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1 v.1 w.1 + v.2 * w.2 := by
  rw [prodMetricScale, SmoothRiemannianMetric.prod_inner]
  have hsp :
      ((DifferentialGeometry.scaleMetric c hc
          GenericTypeI.BamLongFlatTorus.flatTorusMetric).inner x.1)
          ((tangentSpaceCastModel IProd x).symm v).1
          ((tangentSpaceCastModel IProd x).symm w).1
        = c * ((GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1) v.1) w.1 :=
    DifferentialGeometry.scaleMetric_inner c hc _ _ _ _
  rw [hsp]
  have hE : ((DifferentialGeometry.euclideanMetric (E := ℝ)).inner x.2)
      ((tangentSpaceCastModel IProd x).symm v).2
      ((tangentSpaceCastModel IProd x).symm w).2 = v.2 * w.2 := by
    rw [tangentSpaceCastModel_prod_snd x v, tangentSpaceCastModel_prod_snd x w]
    rw [euclideanMetric_real_inner x.2 (show TangentSpace (𝓘(ℝ, ℝ)) x.2 from v.2)
      (show TangentSpace (𝓘(ℝ, ℝ)) x.2 from w.2)]
    rfl
  rw [hE]

/-- The spatially rescaled flat metric on `FTorusX` in the `BKModel4` chart. -/
def metricScale (c : ℝ) (hc : 0 < c) : SmoothRiemannianMetric BKI4 FTorusX :=
  Diffeomorph.pullbackMetricCross (prodMetricScale c hc) toProd

/-- Pointwise formula for the transported spatially rescaled metric. -/
theorem metricScale_inner (c : ℝ) (hc : 0 < c) (x : FTorusX) (v w : TangentSpace BKI4 x) :
    (metricScale c hc).inner x v w =
      (prodMetricScale c hc).inner x (productToBK4.symm v) (productToBK4.symm w) := by
  rw [metricScale, Diffeomorph.pullbackMetricCross_inner, mfderiv_toProd]
  rfl

/-- The time vector field of the spatially rescaled metric. -/
def timeVecScale (c : ℝ) (hc : 0 < c) (x : FTorusX) : TangentSpace BKI4 x :=
  Geometry.Operator.gradFun (metricScale c hc) time x

theorem timeVecScale_contMDiff (c : ℝ) (hc : 0 < c) :
    ContMDiff BKI4 BKI4.tangent ∞
      (fun x => (⟨x, timeVecScale c hc x⟩ : TangentBundle BKI4 FTorusX)) :=
  Geometry.Operator.gradFun_contMDiff_total (metricScale c hc) time_contMDiff

/-- The gradient of `time` for the spatially rescaled metric is `productToBK4 (0, 1)`. -/
theorem timeVecScale_eq (c : ℝ) (hc : 0 < c) (x : FTorusX) :
    timeVecScale c hc x = (productToBK4 (0, 1) : TangentSpace BKI4 x) := by
  let w0 : TangentSpace BKI4 x := productToBK4 (0, 1)
  refine (Geometry.Connection.gradFun_unique (metricScale c hc) time (x := x) (w := w0) ?_).symm
  intro v
  rw [metricScale_inner]
  change (prodMetricScale c hc).inner x ((tangentSpaceCastModel IProd x).symm (0, 1))
      ((tangentSpaceCastModel IProd x).symm (productToBK4.symm v)) = _
  rw [prodMetricScale_inner_apply, time_mfderiv_eq]
  change c * ((GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1)
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1))
      ((productToBK4.symm v).1) + 1 * (productToBK4.symm v).2 = _
  have hz : (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1)
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1)
      ((productToBK4.symm v).1) = 0 := by
    rw [map_zero]
    rfl
  rw [hz]
  ring

theorem timeVecScale_eq_timeVec (c : ℝ) (hc : 0 < c) (x : FTorusX) :
    timeVecScale c hc x = timeVec x := by
  rw [timeVecScale_eq c hc x, ← timeVec_eq x]

theorem timeVecScale_time (c : ℝ) (hc : 0 < c) (x : FTorusX) :
    mfderiv BKI4 𝓘(ℝ, ℝ) time x (timeVecScale c hc x) = 1 := by
  rw [timeVecScale_eq_timeVec c hc x]
  exact timeVec_time x

/-- `timeVecScale` is orthogonal to the kernel of `d(time)`. -/
theorem metricScale_spatial (c : ℝ) (hc : 0 < c) (x : FTorusX) (v : TangentSpace BKI4 x)
    (hv : mfderiv BKI4 𝓘(ℝ, ℝ) time x v = 0) :
    (metricScale c hc).inner x (timeVecScale c hc x) v = 0 := by
  rw [time_mfderiv_eq] at hv
  let w0 : TangentSpace BKI4 x := productToBK4 (0, 1)
  have hw : timeVecScale c hc x = w0 := timeVecScale_eq c hc x
  rw [hw, metricScale_inner]
  change (prodMetricScale c hc).inner x ((tangentSpaceCastModel IProd x).symm (0, 1))
      ((tangentSpaceCastModel IProd x).symm (productToBK4.symm v)) = _
  rw [prodMetricScale_inner_apply]
  change c * ((GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1)
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1))
      ((productToBK4.symm v).1) + 1 * (productToBK4.symm v).2 = _
  have hz : (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1)
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1)
      ((productToBK4.symm v).1) = 0 := by
    rw [map_zero]
    rfl
  rw [hz, hv]
  change c * (0 : ℝ) + (1 : ℝ) * 0 = 0
  norm_num

/-- `timeVecScale` has unit length for the spatially rescaled metric. -/
theorem metricScale_unit (c : ℝ) (hc : 0 < c) (x : FTorusX) :
    (metricScale c hc).inner x (timeVecScale c hc x) (timeVecScale c hc x) = 1 := by
  let w0 : TangentSpace BKI4 x := productToBK4 (0, 1)
  have hw : timeVecScale c hc x = w0 := timeVecScale_eq c hc x
  rw [hw, metricScale_inner]
  change (prodMetricScale c hc).inner x ((tangentSpaceCastModel IProd x).symm (0, 1))
      ((tangentSpaceCastModel IProd x).symm (0, 1)) = _
  rw [prodMetricScale_inner_apply]
  change c * ((GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x.1)
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1))
      (0 : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x.1) + 1 * 1 = 1
  simp

/-- The Hessian of `time` with respect to the spatially rescaled stationary
product metric vanishes. -/
theorem hessFun_time_eq_zero_scale (c : ℝ) (hc : 0 < c) (x : FTorusX)
    (v w : TangentSpace BKI4 x) :
    Geometry.Operator.hessFun (metricScale c hc) time x v w = 0 := by
  have : IProd.Boundaryless := iself_eq_iprod ▸ inferInstance
  let timeProd : C^∞⟮IProd, FTorusX; ℝ⟯ := ⟨time, time_contMDiff_iprod⟩
  have hpull := Geometry.Operator.hessFun_pullbackCross (prodMetricScale c hc) toProd
    timeProd x v w
  rw [← metricScale] at hpull
  change Geometry.Operator.hessFun (metricScale c hc) time x v w =
    Geometry.Operator.hessFun (prodMetricScale c hc) timeProd (toProd x)
      (mfderiv BKI4 IProd toProd x v) (mfderiv BKI4 IProd toProd x w) at hpull
  rw [hpull]
  let f0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), FTorus3; ℝ⟯ :=
    ⟨fun _ => (0 : ℝ), contMDiff_const⟩
  let k0 : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
  have hprod := Geometry.Operator.hessFun_prod
    (DifferentialGeometry.scaleMetric c hc
      GenericTypeI.BamLongFlatTorus.flatTorusMetric)
    (DifferentialGeometry.euclideanMetric (E := ℝ)) f0 k0
    (toProd x) (mfderiv BKI4 IProd toProd x v) (mfderiv BKI4 IProd toProd x w)
  have hfun : (fun q : FTorusX => f0 q.1 + k0 q.2) = (timeProd : FTorusX → ℝ) := by
    funext q
    simp [f0, k0, timeProd, time]
  rw [hfun] at hprod
  change Geometry.Operator.hessFun
      ((DifferentialGeometry.scaleMetric c hc
        GenericTypeI.BamLongFlatTorus.flatTorusMetric).prod
        (DifferentialGeometry.euclideanMetric (E := ℝ)))
      timeProd (toProd x) (mfderiv BKI4 IProd toProd x v)
      (mfderiv BKI4 IProd toProd x w) = 0
  rw [hprod]
  have hf0 : Geometry.Operator.hessFun
      (DifferentialGeometry.scaleMetric c hc
        GenericTypeI.BamLongFlatTorus.flatTorusMetric) f0 (toProd x).1 = 0 := by
    have hsm := congrFun (Geometry.Operator.hessFun_smul
      (DifferentialGeometry.scaleMetric c hc
        GenericTypeI.BamLongFlatTorus.flatTorusMetric) (0 : ℝ)
      (fun _ : FTorus3 => (1 : ℝ))) (toProd x).1
    have hfun0 : (0 : ℝ) • (fun _ : FTorus3 => (1 : ℝ)) = (f0 : FTorus3 → ℝ) := by
      funext q
      simp [f0]
    rw [hfun0, zero_smul] at hsm
    exact hsm
  have hk0 : Geometry.Operator.hessFun (DifferentialGeometry.euclideanMetric (E := ℝ))
      k0 (toProd x).2 = 0 := hessFun_id_real (toProd x).2
  rw [hf0, hk0]
  change (0 : ℝ) + 0 = 0
  exact add_zero 0

/-- The ambient Lie derivative of the spatially rescaled stationary product
metric along its time vector field vanishes. -/
theorem ambientLieDeriv_timeVecScale_eq_zero (c : ℝ) (hc : 0 < c) (x : FTorusX)
    (v w : TangentSpace BKI4 x) :
    ambientLieDeriv (metricScale c hc) (timeVecScale c hc) x v w = 0 := by
  let timeMap : C^∞⟮BKI4, FTorusX; ℝ⟯ := ⟨time, time_contMDiff⟩
  change ambientLieDeriv (metricScale c hc)
    (fun y => Geometry.Operator.gradFun (metricScale c hc) timeMap y) x v w = 0
  refine (ambientLieDeriv_gradFun_eq_two_hessFun (metricScale c hc) timeMap x v w).trans ?_
  change 2 * Geometry.Operator.hessFun (metricScale c hc) time x v w = 0
  rw [hessFun_time_eq_zero_scale, mul_zero]

/-- The induced metric on the time-`t` slice of the spatially rescaled metric is
the pullback of the rescaled flat torus metric. -/
theorem sliceMetricScale_eq_pullback (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    letI := sliceManifold t ht
    (@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _ ftorusChart BKI4
      inferInstance ftorusSmooth (metricScale c hc) time t time_contMDiff
      (time_regular_on_slice t ht)) =
    Diffeomorph.pullbackMetricCross
      (DifferentialGeometry.scaleMetric c hc
        GenericTypeI.BamLongFlatTorus.flatTorusMetric) (sliceToTorus t ht) := by
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  apply SmoothRiemannianMetric.ext_inner
  intro y u w
  rw [DifferentialGeometry.Topology.Morse.levelSetMetric_inner,
    Diffeomorph.pullbackMetricCross_inner, metricScale_inner]
  change (prodMetricScale c hc).inner y.1
      ((tangentSpaceCastModel IProd y.1).symm
        (productToBK4.symm (mfderiv BKI3 BKI4 (fun z => z.1) y u)))
      ((tangentSpaceCastModel IProd y.1).symm
        (productToBK4.symm (mfderiv BKI3 BKI4 (fun z => z.1) y w))) = _
  rw [prodMetricScale_inner_apply]
  have hto : (sliceToTorus t ht :
      DifferentialGeometry.Topology.Morse.LevelSetSpace time t → FTorus3) = sliceProj t :=
    funext (sliceToTorus_apply t ht)
  rw [hto, mfderiv_sliceProj_eq t ht y u, mfderiv_sliceProj_eq t ht y w,
    mfderiv_sliceProj_time_zero t ht y u, mfderiv_sliceProj_time_zero t ht y w]
  simp only [sliceProj]
  rw [mul_zero, add_zero]
  exact (DifferentialGeometry.scaleMetric_inner c hc
    GenericTypeI.BamLongFlatTorus.flatTorusMetric y.1.1 _ _).symm

/-- The Ricci flow equation holds on every time slice of the spatially rescaled
spacetime (both sides vanish: the metric is static and flat). -/
theorem ricci_flow_scale (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    letI := @DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace 3 BKModel4 _
      FTorusX _ ftorusChart BKI4 inferInstance ftorusSmooth time t time_contMDiff
      (fun x hx => time_regular x (by rw [hx]; exact ht))
    letI := @DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold 3 BKModel4 _
      FTorusX _ ftorusChart BKI4 inferInstance ftorusSmooth time t time_contMDiff
      (fun x hx => time_regular x (by rw [hx]; exact ht))
    ∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
      (u w : TangentSpace BKI3 y),
      ambientLieDeriv (metricScale c hc) (timeVecScale c hc) y.1
        (mfderiv BKI3 BKI4
          (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) y u)
        (mfderiv BKI3 BKI4
          (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) y w)
      = -2 * ricciTensor (I := BKI3)
          (M := DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
          (@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _ ftorusChart
            BKI4 inferInstance ftorusSmooth (metricScale c hc) time t time_contMDiff
            (fun x hx => time_regular x (by rw [hx]; exact ht))) y u w := by
  intro y u w
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  rw [ambientLieDeriv_timeVecScale_eq_zero]
  change (0 : ℝ) = -2 * ricciTensor (I := BKI3)
    (M := DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
    (@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _ ftorusChart BKI4
      inferInstance ftorusSmooth (metricScale c hc) time t time_contMDiff
      (time_regular_on_slice t ht)) y u w
  rw [sliceMetricScale_eq_pullback c hc t ht,
    Geometry.Curvature.ricciTensor_pullbackCross,
    Geometry.Curvature.ricciTensor_scaleMetric c hc,
    GenericTypeI.BamLongFlatTorus.flatTorus_ricci_zero, mul_zero]

/-- The stationary flat-torus Ricci flow spacetime whose *spatial* metric is
rescaled by `c > 0` (BK Definition 5.1, arXiv v2 lines 1026--1044). -/
def scaledFlatTorusSpacetime (c : ℝ) (hc : 0 < c) : RicciFlowSpacetime where
  X := FTorusX
  time := time
  time_contMDiff := time_contMDiff
  time_regular := time_regular
  timeVec := timeVecScale c hc
  timeVec_contMDiff := timeVecScale_contMDiff c hc
  timeVec_time := timeVecScale_time c hc
  metric := metricScale c hc
  metric_spatial := metricScale_spatial c hc
  metric_unit := metricScale_unit c hc
  ricci_flow := ricci_flow_scale c hc

@[simp] theorem scaledFlatTorusSpacetime_time (c : ℝ) (hc : 0 < c) :
    (scaledFlatTorusSpacetime c hc).time = time := rfl

@[simp] theorem scaledFlatTorusSpacetime_metric (c : ℝ) (hc : 0 < c) :
    (scaledFlatTorusSpacetime c hc).metric = metricScale c hc := rfl

/-- On every slice, the metric induced by the spatially rescaled ambient metric
is the constant rescaling by `c` of the metric induced by the flat torus
metric. -/
theorem levelSetMetric_metricScale_eq (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    letI := sliceCharted t ht
    letI := sliceManifold t ht
    (@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _ ftorusChart BKI4
      inferInstance ftorusSmooth (metricScale c hc) time t time_contMDiff
      (time_regular_on_slice t ht)) =
    DifferentialGeometry.scaleMetric c hc
      (@DifferentialGeometry.Topology.Morse.levelSetMetric 3 BKModel4 _ FTorusX _ ftorusChart
        BKI4 inferInstance ftorusSmooth metric time t time_contMDiff
        (time_regular_on_slice t ht)) := by
  let _ := sliceCharted t ht
  let _ := sliceManifold t ht
  have h1 := sliceMetricScale_eq_pullback c hc t ht
  have h2 := sliceMetric_eq_pullback t ht
  rw [h1, h2]
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  simp only [Diffeomorph.pullbackMetricCross_inner, DifferentialGeometry.scaleMetric_inner]


end FlatTorusWitness

end DifferentialGeometry.RicciFlow.Stability
