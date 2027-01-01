/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.SourceTangentSmooth
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalParamGlobal
import DifferentialGeometry.Geometry.Collapse.LocalExport.CircleChart
import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalPacketsOn
import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExtConsumersBSTD2
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorOrientation
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.StandingSequence
import DifferentialGeometry.Geometry.Fibration.RiemannianDerivativeTools
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.DensityComparison
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspAngleDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import DifferentialGeometry.Topology.Manifold.ContMDiff.DomainOpenSubtype
import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.LPA02SequenceBinding
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.PersistGeom_S50
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.RouteWLateSequenceC11R

/-! # The lengths of complete circle fibers near a regular point of a late cut piece -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Collapse
namespace RicciFlowStacksProject

/-- The first volume ratios are strictly positive and sub-Euclidean,
and the tolerance for a two-dimensional splitting is small and positive. -/
def RegularCircleThresholds (β : ℕ → ℝ) (w w' : ℝ) : Prop :=
  0 < w' ∧ w' < w ∧ w < euclideanThreeUnitBallVolume ∧ 0 < β 2 ∧ β 2 < 1/100

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold MeasureTheory Matrix
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Matrix Manifold ContDiff ENNReal Topology

namespace RicciFlowStacksProject
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private local instance : MeasurableSpace E₃ := borel E₃
private local instance : BorelSpace E₃ := ⟨rfl⟩

-- The entries 0 and 1 are horizontal, and entry 2 is tangent to the circle.
def horizontalGram (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![a,a,0]

/-- If the metric controls the two horizontal coordinates with factor a,
its volume density is at least a times the vertical length density.
Mixed horizontal-vertical terms are allowed. -/
theorem circle_density_lower_bound (G : Matrix (Fin 3) (Fin 3) ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : (G - horizontalGram a).PosSemidef) :
    a * Real.sqrt (G 2 2) ≤ Real.sqrt G.det := by
  let B := G - horizontalGram a
  have hdet := h.det_nonneg
  have h02 := (h.submatrix (![0,2] : Fin 2 → Fin 3)).det_nonneg
  have h12 := (h.submatrix (![1,2] : Fin 2 → Fin 3)).det_nonneg
  change 0 ≤ B.det at hdet
  change 0 ≤ (B.submatrix _ _).det at h02 h12
  have minor (i : Fin 3) :
      (B.submatrix (![i,2] : Fin 2 → Fin 3) ![i,2]).det = B i i*B 2 2 - B i 2*B 2 i := by
    rw [Matrix.det_fin_two]
    rfl
  have hG : G = B + horizontalGram a := by simp [B]
  have expand : G.det = B.det + a*(B.submatrix (![0,2] : Fin 2 → Fin 3) ![0,2]).det +
       a*(B.submatrix (![1,2] : Fin 2 → Fin 3) ![1,2]).det + a^2*B 2 2 := by
    conv_lhs => rw [hG]
    rw [minor,minor]
    simp [Matrix.det_fin_three,horizontalGram]
    ring
  have h22 : B 2 2 = G 2 2 := by simp [B,horizontalGram]
  rw [h22] at expand
  have lower : a^2 * G 2 2 ≤ G.det := by linarith [mul_nonneg ha h02,mul_nonneg ha h12]
  have := Real.sqrt_le_sqrt lower
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha] at this

/-- Three real coordinates are chosen to identify the project's parametric
Haar measure with ordinary area on the base times the angle measure. -/
def circleSourceBasis : Module.Basis (Fin 3) ℝ E₃ :=
  (chartModelBasis E₃).reindex (finCongr (by simp))

def circleProductBasis : Module.Basis (Fin 3) ℝ (E₂ × ℝ) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

def circleCoordinates : E₃ ≃L[ℝ] E₂ × ℝ :=
  (circleSourceBasis.equiv circleProductBasis (Equiv.refl _)).toContinuousLinearEquiv

theorem circleCoordinates_basis (i : Fin 3) :
    circleCoordinates (circleSourceBasis i) = circleProductBasis i := by
  simp [circleCoordinates]

theorem circleProductBasis_zero : circleProductBasis 0 = ((EuclideanSpace.basisFun (Fin 2) ℝ) 0,0) := by
  rw [circleProductBasis,Module.Basis.reindex_apply]
  have hi : (@finSumFinEquiv 2 1).symm 0 = Sum.inl 0 := by decide
  rw [hi]
  exact Prod.ext (by simp) (by simp)

theorem circleProductBasis_one : circleProductBasis 1 = ((EuclideanSpace.basisFun (Fin 2) ℝ) 1,0) := by
  rw [circleProductBasis,Module.Basis.reindex_apply]
  have hi : (@finSumFinEquiv 2 1).symm 1 = Sum.inl 1 := by decide
  rw [hi]
  exact Prod.ext (by simp) (by simp)

theorem circleProductBasis_two : circleProductBasis 2 = (0,1) := by
  rw [circleProductBasis,Module.Basis.reindex_apply]
  have hi : (@finSumFinEquiv 2 1).symm 2 = Sum.inr 0 := by decide
  rw [hi]
  exact Prod.ext (by simp) (by simp)

theorem map_circleCoordinates_volume :
    Measure.map circleCoordinates (modelHaar (E:=E₃)) =
      (volume : Measure E₂).prod (volume : Measure ℝ) := by
  have h := Module.Basis.map_addHaar circleSourceBasis circleCoordinates
  have hb : circleSourceBasis.map circleCoordinates.toLinearEquiv = circleProductBasis := by
    exact DFunLike.ext _ _ circleCoordinates_basis
  rw [hb, circleProductBasis,Module.Basis.addHaar_reindex,Module.Basis.prod_addHaar,
    OrthonormalBasis.addHaar_eq_volume,addHaar_basis_singleton_real] at h
  simpa only [circleSourceBasis, Module.Basis.addHaar_reindex,modelHaar] using h

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix
namespace RicciFlowStacksProject

/-- For ¼(dx²+dy²) + b²(dθ+A dx+B dy)² the density inequality is sharp
for every twist A,B. The full circuit length is 2πb when θ has period 2π. -/
theorem twisted_product_density (b A B : ℝ) (hb : 0≤b) :
    let G : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1/4+b^2*A^2,b^2*A*B,b^2*A; b^2*A*B,1/4+b^2*B^2,b^2*B; b^2*A,b^2*B,b^2]
    Real.sqrt (G 2 2) = b ∧ 4*Real.sqrt G.det = b := by
  dsimp
  constructor
  · exact Real.sqrt_sq hb
  · have det : (!![1/4+b^2*A^2,b^2*A*B,b^2*A; b^2*A*B,1/4+b^2*B^2,b^2*B; b^2*A,b^2*B,b^2] :
        Matrix (Fin 3) (Fin 3) ℝ).det = (b/4)^2 := by
      simp [Matrix.det_fin_three];ring
    rw [det,Real.sqrt_sq (by positivity)]
    ring

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlowStacksProject
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
variable {X : Type u} [MetricSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]

/-- A single smooth family parameterizes the complete circle levels
over the base disk. Injectivity is joint in the angle and the base. -/
theorem circle_bundle_on_disk (c : CircleChart (𝓡 3) X) :
    ∃ H : Circle × planeBallOpens 8 → X,
      ContMDiff ((𝓡 1).prod 𝓘(ℝ,E₂)) (𝓡 3) ∞ H ∧ Injective H ∧
      ∀ z : planeBallOpens 8,
        (∀ u : Circle, H (u,z) ∈ ball c.center 102 ∧ c.coord (H (u,z)) = z.val) ∧
        range (fun u : Circle => H (u,z)) = {y | y ∈ ball c.center 200 ∧ c.coord y = z.val} := by
  let V := diskPreimageOpens (ball c.center 200) isOpen_ball c.coord c.contMDiffOn_coord.continuousOn 100
  let f : V → planeBallOpens 100 := diskPreimageMap (ball c.center 200) isOpen_ball c.coord c.contMDiffOn_coord.continuousOn 100
  let a : planeBallOpens 100 := ⟨0,zero_mem_planeBallOpens (by norm_num)⟩
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ,E₂) ∞ f := c.contMDiff_restrict
  have reg : ∀ y, f y = a → Surjective (mfderiv (𝓡 3) 𝓘(ℝ,E₂) f y) := fun y _ => c.surjective_mfderiv_restrict y
  let _ := regularFiberChartedSpace f a hf reg
  let D := planeBallInner 100 8
  let U : TopologicalSpace.Opens V := ⟨f ⁻¹' D, D.isOpen.preimage hf.continuous⟩
  obtain ⟨_,Θ,proj,_⟩ := c.trivial 8 (by norm_num) (by norm_num)
  obtain ⟨e⟩ := c.nonempty_circle_diffeomorph (by simp) a
  let base (z : planeBallOpens 8) : D := ⟨⟨z.val,mem_planeBallOpens_iff.mpr
    ((mem_planeBallOpens_iff.mp z.property).trans (by norm_num))⟩,mem_planeBallInner_iff.mpr
      (mem_planeBallOpens_iff.mp z.property)⟩
  have baseSm : ContMDiff 𝓘(ℝ,E₂) 𝓘(ℝ,E₂) ∞ base :=
    fun z => (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
      ((ContMDiffAt.subtypeVal_comp_iff _ _ _).mp (contMDiff_subtype_val (I:=𝓘(ℝ,E₂)) z))
  let pair (q : Circle × planeBallOpens 8) : {y : V // f y=a} × D := (e q.1,base q.2)
  let H (q : Circle × planeBallOpens 8) : X := (Θ (pair q)).val.val
  have feq (u : Circle) (z : planeBallOpens 8) : c.coord (H (u,z)) = z.val :=
    congrArg Subtype.val (proj (pair (u,z)))
  refine ⟨H,contMDiff_subtype_val.comp (contMDiff_subtype_val.comp (Θ.contMDiff.comp
    ((e.contMDiff.comp contMDiff_fst).prodMk (baseSm.comp contMDiff_snd)))),?_,?_⟩
  · intro q q' h
    have hh : pair q = pair q' := Θ.injective (Subtype.ext (Subtype.ext h))
    exact Prod.ext (e.injective (congrArg Prod.fst hh))
      (Subtype.ext (congrArg (fun k : {y : V // f y=a} × D => k.2.val.val) hh))
  · intro z
    have h102 : ‖z.val‖ < 100 := (mem_planeBallOpens_iff.mp z.property).trans (by norm_num)
    refine ⟨fun u => ⟨c.enclosure _ (Θ (pair (u,z))).val.property.1 ((feq u z) ▸ h102),feq u z⟩,?_⟩
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨(Θ (pair (u,z))).val.property.1,feq u z⟩
    · rintro ⟨hx,he⟩
      have hv : x ∈ V := ⟨hx,by change dist (c.coord x) 0 < 100; rw [he,dist_zero_right];exact h102⟩
      let v : V := ⟨x,hv⟩
      have fv : f v = (base z).val := Subtype.ext he
      let w : U := ⟨v,show f v ∈ D from fv ▸ (base z).property⟩
      let b := Θ.symm w
      obtain ⟨u,hu⟩ := e.surjective b.1
      have hb : b.2 = base z := by
        apply Subtype.ext
        have h := proj b
        rw [show Θ b = w from Θ.apply_symm_apply _] at h
        exact h.symm.trans fv
      refine ⟨u,?_⟩
      change (Θ (pair (u,z))).val.val = x
      rw [show pair (u,z)=b from Prod.ext hu hb.symm,show Θ b=w from Θ.apply_symm_apply _]

/-- An angular parametrization on the disk of radius eight, totalized
outside its domain. The half-open angle range traverses each fiber once. -/
def circleAngleDomain : TopologicalSpace.Opens E₃ :=
  ⟨(fun v : E₃ => (circleCoordinates v).1) ⁻¹' ball 0 8,
    isOpen_ball.preimage (continuous_fst.comp circleCoordinates.continuous)⟩

def circleAngleMap (H : Circle × planeBallOpens 8 → X) (x₀ : X) (v : E₃) : X := by
  classical
  exact if h : v ∈ circleAngleDomain then H (Circle.exp (circleCoordinates v).2,⟨(circleCoordinates v).1,h⟩) else x₀

omit [IsManifold (𝓡 3) ∞ X] in
theorem circleAngleMap_smooth {H : Circle × planeBallOpens 8 → X}
    (hH : ContMDiff ((𝓡 1).prod 𝓘(ℝ,E₂)) (𝓡 3) ∞ H) (x₀ : X) :
    ContMDiffOn 𝓘(ℝ,E₃) (𝓡 3) ∞ (circleAngleMap H x₀) circleAngleDomain := by
  apply DifferentialGeometry.Manifold.contMDiffOn_of_contMDiff_open_restrict
  let q : circleAngleDomain → E₂ × ℝ := fun v => circleCoordinates v.val
  have hq : ContMDiff 𝓘(ℝ,E₃) 𝓘(ℝ,E₂ × ℝ) ∞ q :=
    circleCoordinates.contDiff.contMDiff.comp contMDiff_subtype_val
  have hz : ContMDiff 𝓘(ℝ,E₃) 𝓘(ℝ,E₂) ∞ (fun v : circleAngleDomain =>
      (⟨(q v).1,v.property⟩ : planeBallOpens 8)) :=
    fun v => (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp ((contDiff_fst.contMDiff.comp hq) v)
  have hθ : ContMDiff 𝓘(ℝ,E₃) (𝓡 1) ∞ (fun v : circleAngleDomain => Circle.exp (q v).2) :=
    contMDiff_circleExp.comp (contDiff_snd.contMDiff.comp hq)
  apply (hH.comp (hθ.prodMk hz)).congr
  intro v
  simp [circleAngleMap,v.property,q]

omit [MetricSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X] in
theorem circleAngleMap_injOn {H : Circle × planeBallOpens 8 → X} (inj : Injective H) (x₀ : X)
    {D : Set E₂} (sub : D ⊆ ball 0 8) :
    InjOn (circleAngleMap H x₀) (circleCoordinates ⁻¹' (D ×ˢ Ico 0 (2*Real.pi))) := by
  intro x hx y hy h
  have hdx : x ∈ circleAngleDomain := sub hx.1
  have hdy : y ∈ circleAngleDomain := sub hy.1
  rw [circleAngleMap,dite_eq_left hdx,circleAngleMap,dite_eq_left hdy] at h
  have hpair := inj h
  apply circleCoordinates.injective
  exact Prod.ext (congrArg (fun q : Circle × planeBallOpens 8 => q.2.val) hpair)
    (Circle.exp_injOn_Ico (by simp) hx.2 hy.2 (congrArg Prod.fst hpair))

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold MeasureTheory Matrix Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Topology.Ehresmann
open scoped Manifold Topology ContDiff ENNReal Matrix
namespace RicciFlowStacksProject
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
variable {X : Type u} [MetricSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

def circleProjection : E₃ →L[ℝ] E₂ :=
  (ContinuousLinearMap.fst ℝ E₂ ℝ).comp circleCoordinates.toContinuousLinearMap

private def horizontalForm : LinearMap.BilinForm ℝ E₃ :=
  (innerSL ℝ (E:=E₂)).toLinearMap₁₂.compl₁₂ circleProjection.toLinearMap circleProjection.toLinearMap

private theorem matrix_horizontalForm :
    LinearMap.BilinForm.toMatrix circleSourceBasis horizontalForm = horizontalGram 1 := by
  have F (i j : Fin 3) : LinearMap.BilinForm.toMatrix circleSourceBasis horizontalForm i j =
    inner ℝ ((circleProductBasis i).1) ((circleProductBasis j).1) := by
    rw [LinearMap.BilinForm.toMatrix_apply]
    change inner ℝ ((circleCoordinates (circleSourceBasis i)).1) ((circleCoordinates (circleSourceBasis j)).1) = _
    rw [circleCoordinates_basis,circleCoordinates_basis]
  ext i j
  rw [F]
  fin_cases i <;> fin_cases j <;>
    simp [circleProductBasis_zero,circleProductBasis_one,circleProductBasis_two,horizontalGram,
      EuclideanSpace.inner_single_left]

private theorem reindex_paramGram (g : SmoothRiemannianMetric (𝓡 3) X) (f : E₃ → X)
    (x : E₃) (Q : LinearMap.BilinForm ℝ E₃)
    (hQ : ∀ v w : E₃, Q v w = g.inner (f x) (mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x v) (mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x w)) :
    (LinearMap.BilinForm.toMatrix circleSourceBasis Q).det = (paramGramMatrix g f x).det := by
  let e : Fin (Module.finrank ℝ E₃) ≃ Fin 3 := finCongr (by simp)
  have he : LinearMap.BilinForm.toMatrix circleSourceBasis Q =
      Matrix.reindex e e (paramGramMatrix g f x) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,hQ]
    simp only [circleSourceBasis,Module.Basis.reindex_apply]
    exact (paramGramMatrix_apply g f x (e.symm i) (e.symm j)).symm
  rw [he,Matrix.det_reindex_self]

/-- At a point in a genuine submersion chart, the intrinsic speed of the
angular curve is bounded by four times the volume density. The proof
uses only the upper Lipschitz bound two for the base coordinates. -/
theorem vertical_speed_le_chart_density [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric (𝓡 3) X)
    (metric : ∀ x y : X, riemannianEDistOf g x y = ENNReal.ofReal (dist x y))
    (c : CircleChart (𝓡 3) X) (f : E₃ → X) {x : E₃}
    (hx : f x ∈ ball c.center 200) (hf : MDifferentiableAt 𝓘(ℝ,E₃) (𝓡 3) f x)
    (proj : c.coord ∘ f =ᶠ[𝓝 x] circleProjection) :
    Real.sqrt (g.inner (f x) (mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x (circleSourceBasis 2))
      (mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x (circleSourceBasis 2))) ≤ 4 * paramDensity g f x := by
  let d := mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x
  let Q : LinearMap.BilinForm ℝ E₃ := (g.inner (f x)).toLinearMap₁₂.compl₁₂ d.toLinearMap d.toLinearMap
  have q (v w : E₃) : Q v w = g.inner (f x) (d v) (d w) := rfl
  have hf₂ := (c.contMDiffOn_coord.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd (v : E₃) : mvfderiv (𝓡 3) c.coord (f x) (d v) = circleProjection v := by
    rw [mvfderiv_apply_LC]
    change (mfderiv (𝓡 3) 𝓘(ℝ,E₂) c.coord (f x)).comp d v = _
    rw [← mfderiv_comp x hf₂ hf,proj.mfderiv_eq,mfderiv_eq_fderiv,circleProjection.fderiv]
    rfl
  have hdist := fun v => norm_mvfderiv_le_of_lipschitzOn_riem g metric isOpen_ball hx hf₂
    (by norm_num : (0:ℝ)≤2) (by
      intro y hy z hz
      simpa only [dist_eq_norm,NNReal.coe_ofNat] using c.lipschitz.dist_le_mul y hy z hz) (d v)
  let a : ℝ := 1/4
  have residual := LinearMap.BilinForm.posSemidef_toMatrix circleSourceBasis (Q - a • horizontalForm)
    (fun v w => by
      change g.inner _ (d v) (d w) - a * inner ℝ (circleProjection v) (circleProjection w) = _
      rw [g.symm (f x) (d v) (d w),real_inner_comm]
      rfl)
    (fun v => by
      change 0 ≤ g.inner (f x) (d v) (d v) - a * inner ℝ (circleProjection v) (circleProjection v)
      have h := hdist v
      rw [hd] at h
      have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : 0≤(2:ℝ)) (Real.sqrt_nonneg _))).mpr h
      rw [mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g _ _)] at h2
      rw [real_inner_self_eq_norm_sq]
      dsimp [a]; linarith)
  have ha : (a • horizontalGram 1) = horizontalGram a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [horizontalGram]
  have matrix_sub :
      LinearMap.BilinForm.toMatrix circleSourceBasis (Q - a • horizontalForm) =
        LinearMap.BilinForm.toMatrix circleSourceBasis Q -
          a • LinearMap.BilinForm.toMatrix circleSourceBasis horizontalForm := by
    ext i j
    rfl
  rw [matrix_sub, matrix_horizontalForm, ha] at residual
  have bound := circle_density_lower_bound _ (by norm_num [a]) residual
  rw [reindex_paramGram g f x Q q, LinearMap.BilinForm.toMatrix_apply,q] at bound
  change _ ≤ 4 * Real.sqrt (paramGramMatrix g f x).det
  dsimp only [a] at bound
  linarith

/-- A vertical straight line in the parameter space has precisely the
third coordinate basis vector as velocity. -/
theorem circle_vertical_derivative (z : E₂) (t : ℝ) :
    HasDerivAt (fun s : ℝ => circleCoordinates.symm (z,s)) (circleSourceBasis 2) t := by
  have h := circleCoordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
  have hv : circleCoordinates.symm (0,1) = circleSourceBasis 2 := by
    apply circleCoordinates.injective
    rw [circleCoordinates.apply_symm_apply,circleCoordinates_basis,circleProductBasis_two]
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, hv, id_eq] using h

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology.Ehresmann
open scoped Manifold Topology ContDiff ENNReal
namespace RicciFlowStacksProject
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
variable {X : Type u} [MetricSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]
private local instance : MeasurableSpace E₃ := borel E₃
private local instance : BorelSpace E₃ := ⟨rfl⟩
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Length of a single circuit of the level over the base coordinate z. -/
def circleCircuitLength (g : SmoothRiemannianMetric (𝓡 3) X)
    (H : Circle × planeBallOpens 8 → X) (x₀ : X) (z : E₂) : ℝ≥0∞ :=
  riemannianCurveELength g (circleAngleMap H x₀ ∘ fun s : ℝ => circleCoordinates.symm (z,s))
    0 (2*Real.pi)

/-- The integral of the actual fiber circumferences over any measurable set
of base values is at most four times the volume of the saturated portion of the chart. -/
theorem circle_circumference_over_levels [CompleteSpace X] [SigmaCompactSpace X]
    (g : SmoothRiemannianMetric (𝓡 3) X)
    (metric : ∀ x y : X, riemannianEDistOf g x y = ENNReal.ofReal (dist x y))
    (c : CircleChart (𝓡 3) X) {H : Circle × planeBallOpens 8 → X}
    (sm : ContMDiff ((𝓡 1).prod 𝓘(ℝ,E₂)) (𝓡 3) ∞ H) (inj : Injective H)
    (chart : ∀ (z : planeBallOpens 8) (u : Circle),
       H (u,z) ∈ ball c.center 102 ∧ c.coord (H (u,z)) = z.val)
    {D : Set E₂} (meas : MeasurableSet D) (sub : D ⊆ ball 0 8) :
    ∫⁻ z in D, circleCircuitLength g H c.center z ≤ 4 * riemannianVolumeMeasure (𝓡 3) X g {y | y ∈ ball c.center 200 ∧ c.coord y ∈ D} := by
  let f := circleAngleMap H c.center
  let Z := D ×ˢ Ico 0 (2*Real.pi)
  let J (w : E₂ × ℝ) := ENNReal.ofReal (paramDensity g f (circleCoordinates.symm w))
  have smooth := circleAngleMap_smooth sm c.center
  have c1 : ContMDiffOn 𝓘(ℝ,E₃) (𝓡 3) 1 f circleAngleDomain := smooth.of_le (by simp)
  have inChart {x : E₃} (hx : x ∈ circleAngleDomain) :
      f x ∈ ball c.center 102 ∧ c.coord (f x) = (circleCoordinates x).1 := by
    change circleAngleMap H c.center x ∈ _ ∧ c.coord (circleAngleMap H c.center x) = _
    rw [circleAngleMap,dite_eq_left hx]
    exact chart _ _
  have lower (z : E₂) (hz : z ∈ D) (t : ℝ) :
      ENNReal.ofReal (riemannianCurveSpeed g (f ∘ fun s : ℝ => circleCoordinates.symm (z,s)) t)
        ≤ 4 * J (z,t) := by
    let x := circleCoordinates.symm (z,t)
    have hx : x ∈ circleAngleDomain := by
      change (circleCoordinates (circleCoordinates.symm (z,t))).1 ∈ ball 0 8
      simpa only [circleCoordinates.apply_symm_apply] using sub hz
    have hf := (smooth.contMDiffAt (circleAngleDomain.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have proj : c.coord ∘ f =ᶠ[𝓝 x] circleProjection := by
      filter_upwards [circleAngleDomain.isOpen.mem_nhds hx] with v hv
      exact (inChart hv).2
    have h := vertical_speed_le_chart_density g metric c f
      ((ball_subset_ball (by norm_num : (102:ℝ)≤200)) (inChart hx).1) hf proj
    have cv := congrArg (fun v : E₃ => Real.sqrt (g.inner (f x)
      (mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x v) (mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x v)))
      (circle_vertical_derivative z t).deriv
    have speed := (riemannianCurveSpeed_comp g hf (circle_vertical_derivative z t).differentiableAt).trans cv
    rw [speed]
    simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4), ENNReal.ofReal_ofNat, J,x] using
      ENNReal.ofReal_le_ofReal h
  have innerBound (z : E₂) (hz : z∈D) : circleCircuitLength g H c.center z ≤
      4 * ∫⁻ t in Ico 0 (2*Real.pi), J (z,t) := by
    rw [circleCircuitLength,riemannianCurveELength,← Measure.restrict_congr_set Ico_ae_eq_Icc,
      ← lintegral_const_mul' 4 _ (by norm_num)]
    exact lintegral_mono (lower z hz)
  have Zm : MeasurableSet Z := meas.prod measurableSet_Ico
  have into {w : E₂×ℝ} (hw : w∈Z) : circleCoordinates.symm w ∈ circleAngleDomain := by
    change (circleCoordinates (circleCoordinates.symm w)).1 ∈ ball 0 8
    simpa only [circleCoordinates.apply_symm_apply] using sub hw.1
  have Jmeas : AEMeasurable J (((volume : Measure E₂).prod volume).restrict Z) :=
    (((continuousOn_paramDensity g circleAngleDomain.isOpen c1).comp
      circleCoordinates.symm.continuous.continuousOn (fun _ hw => into hw)).aemeasurable Zm).ennreal_ofReal
  have mem {x : E₃} (hx : x∈circleCoordinates ⁻¹' Z) : x ∈ circleAngleDomain := sub hx.1
  have area := riemannianVolumeMeasure_image_eq g circleAngleDomain.isOpen
    (Zm.preimage circleCoordinates.continuous.measurable) (fun _ hx => mem hx) c1
    (circleAngleMap_injOn inj c.center sub)
  have mp : MeasurePreserving circleCoordinates (modelHaar (E:=E₃))
      ((volume : Measure E₂).prod volume) := ⟨circleCoordinates.continuous.measurable,map_circleCoordinates_volume⟩
  have changeVariables := mp.setLIntegral_comp_preimage_emb
    circleCoordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding J Z
  have ballBound : riemannianVolumeMeasure (𝓡 3) X g (f '' (circleCoordinates ⁻¹' Z))
      ≤ riemannianVolumeMeasure (𝓡 3) X g {y | y ∈ ball c.center 200 ∧ c.coord y ∈ D} := by
    apply measure_mono
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨radius,base⟩ := inChart (mem hx)
    exact ⟨(ball_subset_ball (by norm_num : (102:ℝ)≤200)) radius,base ▸ hx.1⟩
  calc
    _ ≤ ∫⁻ z in D, 4 * ∫⁻ t in Ico 0 (2*Real.pi), J (z,t) :=
      lintegral_mono_ae ((ae_restrict_iff' meas).mpr (ae_of_all _ innerBound))
    _ = 4 * (∫⁻ w in Z, J w ∂(volume : Measure E₂).prod volume) := by
      rw [lintegral_const_mul' 4 _ (by norm_num), setLIntegral_prod J Jmeas]
    _ = 4 * riemannianVolumeMeasure (𝓡 3) X g (f '' (circleCoordinates ⁻¹' Z)) := by
      rw [←changeVariables,area]
      simp only [J,circleCoordinates.symm_apply_apply]
    _ ≤ _ := by gcongr

/-- The integral of the actual fiber circumferences over any measurable set
of base values is at most four times the volume of the surrounding chart ball. -/
theorem circle_circumference_integral [CompleteSpace X] [SigmaCompactSpace X]
    (g : SmoothRiemannianMetric (𝓡 3) X)
    (metric : ∀ x y : X, riemannianEDistOf g x y = ENNReal.ofReal (dist x y))
    (c : CircleChart (𝓡 3) X) {H : Circle × planeBallOpens 8 → X}
    (sm : ContMDiff ((𝓡 1).prod 𝓘(ℝ,E₂)) (𝓡 3) ∞ H) (inj : Injective H)
    (chart : ∀ (z : planeBallOpens 8) (u : Circle),
       H (u,z) ∈ ball c.center 102 ∧ c.coord (H (u,z)) = z.val)
    {D : Set E₂} (meas : MeasurableSet D) (sub : D ⊆ ball 0 8) :
    ∫⁻ z in D, circleCircuitLength g H c.center z ≤ 4 * ballVolume g c.center 102 := by
  apply (circle_circumference_over_levels g metric c sm inj chart meas sub).trans
  gcongr
  apply measure_mono
  rintro y ⟨hy,hD⟩
  have hy' := c.enclosure _ hy (by
    have := sub hD
    rw [mem_ball,dist_zero_right] at this
    linarith)
  change riemannianEDistOf g c.center y < ENNReal.ofReal 102
  rw [metric]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr ((dist_comm c.center y).trans_lt hy')

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Topology.Ehresmann
open scoped Manifold Topology ContDiff ENNReal
namespace RicciFlowStacksProject
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Circumference in the specified physical metric. Values off the coordinate
disk are extended by zero for integration. -/
def fullFiberLength {X : Type u} [TopologicalSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]
    (g : SmoothRiemannianMetric (𝓡 3) X) (H : Circle × planeBallOpens 8 → X) (z : E₂) : ℝ≥0∞ := by
  classical
  exact if h : z ∈ ball 0 8 then riemannianCurveELength g (fun t => H (Circle.exp t,⟨z,h⟩)) 0 (2*Real.pi) else 0

def chartModelVolume : ℝ≥0∞ := ENNReal.ofReal (modelVolume (-((102:ℝ)^2)⁻¹) 3 102)

section Metric
variable {X : Type u} [m : MetricSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]

theorem fullFiberLength_eq_circuit (g : SmoothRiemannianMetric (𝓡 3) X)
    (H : Circle × planeBallOpens 8 → X) (x₀ : X) {z : E₂} (hz : z ∈ ball 0 8) :
    fullFiberLength g H z = circleCircuitLength g H x₀ z := by
  rw [fullFiberLength,dite_eq_left hz,circleCircuitLength]
  congr 1
  funext t
  have hm : circleCoordinates.symm (z,t) ∈ circleAngleDomain := by
    change (circleCoordinates (circleCoordinates.symm (z,t))).1 ∈ ball 0 8
    simpa only [circleCoordinates.apply_symm_apply] using hz
  simp [Function.comp_apply,circleAngleMap,hm]

omit [MetricSpace X] in
theorem circuit_length_comparison {X : Type u} [TopologicalSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]
    (g h : SmoothRiemannianMetric (𝓡 3) X) {r : ℝ} (hr : 0 < r)
    (comp : ∀ (x : X) (v : TangentSpace (𝓡 3) x), g.inner x v v ≤ r^2*h.inner x v v)
    (H : Circle × planeBallOpens 8 → X) (z : E₂) :
    fullFiberLength g H z ≤ ENNReal.ofReal r * fullFiberLength h H z := by
  classical
  by_cases hz : z ∈ ball 0 8
  · rw [fullFiberLength,fullFiberLength,dite_eq_left hz,dite_eq_left hz,riemannianCurveELength,
      riemannianCurveELength,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro t
    let γ (a : ℝ) := H (Circle.exp a,⟨z,hz⟩)
    change ENNReal.ofReal (riemannianCurveSpeed g γ t) ≤ ENNReal.ofReal r * ENNReal.ofReal (riemannianCurveSpeed h γ t)
    rw [← ENNReal.ofReal_mul hr.le]
    apply ENNReal.ofReal_le_ofReal
    have cmp := Real.sqrt_le_sqrt (comp (γ t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) γ t 1))
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le] at cmp
    exact cmp
  · simp [fullFiberLength,hz]

/-- A lower curvature bound on the actual chart and a one-sided comparison of
physical lengths suffice. Both inputs are furnished by the native late cut pieces. -/
theorem regular_chart_circumferences [CompleteSpace X] [SigmaCompactSpace X] [ConnectedSpace X]
    (g h : SmoothRiemannianMetric (𝓡 3) X) {r : ℝ} (hr : 0 < r)
    (metric : ∀ x y : X, riemannianEDistOf h x y = ENNReal.ofReal (dist x y))
    (c : CircleChart (𝓡 3) X)
    (curv : ∀ q ∈ riemannianBallOf h c.center 102, SectionalBoundedBelowAt h q (-((102:ℝ)^2)⁻¹))
    (comp : ∀ (x : X) (v : TangentSpace (𝓡 3) x), g.inner x v v ≤ r^2*h.inner x v v) :
    ∃ H : Circle × planeBallOpens 8 → X,
      ContMDiff ((𝓡 1).prod 𝓘(ℝ,E₂)) (𝓡 3) ∞ H ∧ Injective H ∧
      (∀ z : planeBallOpens 8,
        (∀ u : Circle, H (u,z) ∈ ball c.center 102 ∧ c.coord (H (u,z)) = z.val) ∧
        range (fun u : Circle => H (u,z)) = {y | y ∈ ball c.center 200 ∧ c.coord y = z.val}) ∧
      ∀ D : Set E₂, MeasurableSet D → D ⊆ ball 0 8 →
        ∫⁻ z in D, fullFiberLength g H z ≤ ENNReal.ofReal r * (4 * chartModelVolume) := by
  obtain ⟨H,sm,inj,levels⟩ := circle_bundle_on_disk c
  refine ⟨H,sm,inj,levels,?_⟩
  intro D meas sub
  have coarea := circle_circumference_integral h metric c sm inj (fun z => (levels z).1) meas sub
  have volumeBound := ballVolume_le_modelVolume_of_sectional_three h
    ((riemannianMetricComplete_iff_completeSpace metric).mpr inferInstance) (by simp) c.center
    (κ:=((102:ℝ)^2)⁻¹) (by norm_num) (by norm_num : (0:ℝ)<102) curv
  calc
    _ ≤ ∫⁻ z in D, ENNReal.ofReal r * circleCircuitLength h H c.center z := by
      apply lintegral_mono_ae ((ae_restrict_iff' meas).mpr (ae_of_all _ _))
      intro z hz
      rw [← fullFiberLength_eq_circuit h H c.center (sub hz)]
      exact circuit_length_comparison g h hr comp H z
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal r * (4 * chartModelVolume) := by
      gcongr
      exact coarea.trans (by gcongr; exact volumeBound)

end Metric

/-- Every measurable set of levels whose circuits have length at least a
prescribed threshold is small in area. No regularity of the threshold set
is needed for the nearby-circle consequence. -/
theorem long_levels_area {L : E₂ → ℝ≥0∞} {D : Set E₂} {a B : ℝ≥0∞}
    (meas : MeasurableSet D) (bound : ∫⁻ z in D, L z ≤ B) (long : ∀ z∈D, a ≤ L z) :
    a * volume D ≤ B := by
  calc
    _ = ∫⁻ _ in D, a := by simp
    _ ≤ ∫⁻ z in D, L z := lintegral_mono_ae ((ae_restrict_iff' meas).mpr (ae_of_all _ long))
    _ ≤ B := bound

/-- A nearby complete circuit is short as soon as budget < threshold times
the area of the unit coordinate disk around the marked base value. -/
theorem nearby_short_fiber {L : E₂ → ℝ≥0∞} {z₀ : E₂} {a B : ℝ≥0∞}
    (bound : ∫⁻ z in ball z₀ 1, L z ≤ B) (room : B < a * ENNReal.ofReal Real.pi) :
    ∃ z ∈ ball z₀ 1, L z < a := by
  by_contra! fail
  exact (not_lt_of_ge (by simpa using long_levels_area measurableSet_ball bound fail)) room

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison DifferentialGeometry.Topology.Ehresmann
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlowStacksProject
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- A single family contains all levels over an open disk about the marked
base point. Distance and circumference use the physical interior metric. -/
def LocalFiberLengths {X : Type u} [TopologicalSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]
    (g : SmoothRiemannianMetric (𝓡 3) X) (p : X) (s : ℝ) : Prop :=
  ∃ (U : Set X) (η : X → E₂) (H : Circle × planeBallOpens 8 → X),
    IsOpen U ∧ p ∈ U ∧ ‖η p‖ < 4 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ,E₂) ∞ η U ∧
    (∀ x ∈ U, Surjective (mfderiv (𝓡 3) 𝓘(ℝ,E₂) η x)) ∧
    ContMDiff ((𝓡 1).prod 𝓘(ℝ,E₂)) (𝓡 3) ∞ H ∧ Injective H ∧
    (∀ z : planeBallOpens 8, range (fun u : Circle => H (u,z)) = {y | y∈U ∧ η y=z.val}) ∧
    (∀ (z : planeBallOpens 8) (u : Circle),
      riemannianEDistOf g p (H (u,z)) < ENNReal.ofReal (208*s)) ∧
    ∀ D : Set E₂, MeasurableSet D → D ⊆ ball 0 8 →
      ∫⁻ z in D, fullFiberLength g H z ≤ ENNReal.ofReal s * (8*chartModelVolume)

/-- Read the coarea estimate in the physical metric, allowing the complete
auxiliary metric used in constructing the chart to dominate the physical one. -/
theorem physical_circle_family {X : Type u} [m : MetricSpace X] [ChartedSpace E₃ X]
    [IsManifold (𝓡 3) ∞ X] [cmp : CompleteSpace X] [SigmaCompactSpace X] [ConnectedSpace X]
    (g G : SmoothRiemannianMetric (𝓡 3) X)
    (metric : ∀ x y : X, riemannianEDistOf G x y = ENNReal.ofReal (dist x y))
    (dom : ∀ (x : X) (v : TangentSpace (𝓡 3) x), g.inner x v v ≤ G.inner x v v)
    (p j : X) {r s : ℝ} (hr : 0<r) (hrs : r ≤ 2*s) (hp : dist p j < 2*r)
    (c : letI := m.rescale r⁻¹ (inv_pos.mpr hr); CircleChart (𝓡 3) X)
    (hc : letI := m.rescale r⁻¹ (inv_pos.mpr hr); c.center=j)
    (sec : ∀ y ∈ ball j (102*r), SectionalBoundedBelowAt G y (-((102*r)^2)⁻¹)) :
    LocalFiberLengths g p s := by
  let mR := m.rescale r⁻¹ (inv_pos.mpr hr)
  let h := normalizedCenterMetric G r hr
  have hmetric := riemannianEDistOf_normalizedCenterMetric (m:=m) G metric hr
  have hcmp : @CompleteSpace X mR.toUniformSpace := (m.rescale_completeSpace_iff _ (inv_pos.mpr hr)).mpr cmp
  have hsec (y : X) (hy : y ∈ riemannianBallOf h c.center 102) :
      SectionalBoundedBelowAt h y (-((102:ℝ)^2)⁻¹) := by
    rw [normalizedCenterMetric_ball,hc] at hy
    change riemannianEDistOf G j y < ENNReal.ofReal (102*r) at hy
    rw [metric] at hy
    have hdist := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (@dist_nonneg X m.toPseudoMetricSpace j y)).mp hy
    have hcur := sec y (by
      change @dist X m.toDist y j < 102*r
      rw [@dist_comm X m.toPseudoMetricSpace y j];exact hdist)
    apply (sectionalBoundedBelowAt_scaleMetric_iff _).mpr
    convert hcur using 1
    rw [mul_pow,mul_inv]
    ring
  have hdom (x : X) (v : TangentSpace (𝓡 3) x) : g.inner x v v ≤ r^2 * h.inner x v v := by
    dsimp only [h,normalizedCenterMetric]
    rw [scaleMetric_inner,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'),one_mul]
    exact dom x v
  obtain ⟨H,sm,inj,levels,budget⟩ := @regular_chart_circumferences X mR _ _ hcmp _ _ g h r hr hmetric c hsec hdom
  have near : @dist X mR.toDist p c.center < 2 := by
    rw [hc,MetricSpace.rescale_dist,inv_mul_eq_div,div_lt_iff₀ hr]
    exact hp
  have nh : @dist X mR.toDist p c.center < 200 := near.trans (by norm_num)
  have cn : c.center ∈ @Metric.ball X mR.toPseudoMetricSpace c.center 200 := @mem_ball_self X mR.toPseudoMetricSpace _ _ (by norm_num)
  have coordp := c.lipschitz.dist_le_mul p nh c.center cn
  rw [c.coord_center,dist_zero_right] at coordp
  refine ⟨_,c.coord,H,@isOpen_ball _ mR.toPseudoMetricSpace _ _,nh,?_,c.contMDiffOn_coord,
    c.rank,sm,inj,fun z => (levels z).2,?_,?_⟩
  · norm_num at coordp
    linarith
  · intro z u
    let y := H (u,z)
    have dx := @dist_triangle_right X mR.toPseudoMetricSpace p y c.center
    have dy := ((levels z).1 u).1
    change @dist X mR.toDist y c.center < 102 at dy
    have bound : @dist X mR.toDist p y < 104 := by linarith
    have transfer := GC.LongTime.Ch12.riemannianEDistOf_le_of_inner_le_S50 h g (sq_pos_of_pos hr) hdom p y
    rw [Real.sqrt_sq hr.le,hmetric,← ENNReal.ofReal_mul hr.le] at transfer
    apply transfer.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hr.le (@dist_nonneg X mR.toPseudoMetricSpace _ _))).mpr
    linarith [mul_lt_mul_of_pos_left bound hr]
  · intro D meas sub
    refine (budget D meas sub).trans ?_
    calc
      ENNReal.ofReal r * (4 * chartModelVolume) ≤ ENNReal.ofReal (2*s) * (4 * chartModelVolume) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat];ring

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Filter Metric Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse GC.MetricGeometry GC.Endpoint
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlowStacksProject
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  interiorChartedT_BDRY1 interiorManifoldT_BDRY1 BoundaryStandingSequence_BSTD1.conn

/-- Full-circuit estimates in the unchanged interior metric, with the ratio
of the local scale to the original cut piece's curvature radius explicit. -/
def RegularCircuitEstimate (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (β : ℕ → ℝ)
    (w w' : ℝ) (n : ℕ) : Prop :=
  ∃ ρ : W.Carrier → ℝ, ∃ hρ : ∀ x, 0 < ρ x,
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ ∧
    (∀ x, firstVolumeScale g x w / 2 < ρ x ∧ ρ x < 2 * firstVolumeScale g x w') ∧
    ∀ p : W.pieceInterior ⊤, ENNReal.ofReal 10 < distanceToBoundary W g p →
      @scaledSplittingRank.{0,0} W.Carrier (inducedMetricSpace g) ρ hρ β p.val = 2 →
      LocalFiberLengths (pieceInteriorMetric W g ⊤) p (ρ p) ∧
      ENNReal.ofReal ((n:ℝ)*ρ p) < curvatureRadius g p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- A common choice of thresholds gives nearby circles with small mean circumference around
every eligible two-stratum point, on every sufficiently late member of
every sequence satisfying relative volume collapse with derivative control. -/
theorem regular_circuits_from_relative_collapse (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δ₀ > 0, ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧
      ∀ S : BoundaryStandingSequence_BSTD1 K A δ₀, ∀ᶠ n : ℕ in atTop,
        RegularCircuitEstimate (S.W n) (S.g n) β w w' (n+1) := by
  obtain ⟨_, _, _, _, _, χ, _, _⟩ := exists_chainThresholds_chainE_BSTD2 K (show 0 < (1:ℝ) by norm_num)
  obtain ⟨Ex⟩ := nonempty_boundaryEarlyChoicesX_BSTD2 K hK A hA χ
  let E := Ex.toBoundaryEarlyOver_BSTD1
  let w' := E.w / (2 * (1 + 2 * E.Λ⁻¹)^3)
  have hΛ := E.Λ_pos
  have hw := E.w_pos
  have hw' : 0 < w' := by dsimp [w']; positivity
  have hw'w : w' < E.w := by
    apply div_lt_self hw
    have h : 1 ≤ (1+2*E.Λ⁻¹)^3 := one_le_pow₀ (by have := inv_pos.mpr hΛ; linarith)
    linarith
  refine ⟨_,(bdryThresholds_BSTD1 K hK A hA).δStar_pos,E.β,E.w,w',⟨hw',hw'w,E.w_lt_pi,E.β_two ▸ E.β₂_pos,E.β_two ▸ E.β₂_lt⟩,?_⟩
  intro S
  obtain ⟨V,hV,δ,_,_,htail⟩ := bdry_early_continuation_BSTD1 E S
  obtain ⟨N, hN⟩ := exists_nat_gt w'⁻¹
  filter_upwards [htail 102 (by norm_num) 1 1 one_pos one_pos,eventually_ge_atTop N] with n hn hNn
  let m : ℝ := ((n+1:ℕ):ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.le_add_left 1 n
  have hm : 0 < m := zero_lt_one.trans_le hm1
  have hnm : m⁻¹ ≤ w' := by
    rw [inv_le_comm₀ hm hw']
    exact (le_of_lt hN).trans (by dsimp [m];exact_mod_cast Nat.le_trans hNn (Nat.le_succ n))
  obtain ⟨P,_,_,ρ,hρ,smooth,lip,window,_,_,_,_,_,_,_,hconn,ĝ,O,_,_,_,dom,hcomplete,families⟩ := hn
  let _ := inducedMetricSpace ĝ
  obtain ⟨o⟩ := nonempty_interiorOrientation_BDRY5 (S.W n)
  obtain ⟨F,ranks,domains,_⟩ := families o
  refine ⟨ρ,hρ,smooth,window,?_⟩
  intro p pdist prank
  have rank' := (ranks p ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (10:ℝ))).mpr (by norm_num : (5:ℝ)<10) |>.trans pdist)).trans prank
  obtain ⟨j,hj,covered⟩ := F.circle.covers p ⟨pdist,rank'⟩
  have close : dist p j < 2 * ρ j := covered (mem_ball_self (hρ p))
  have jdist := (F.circle.centres_subset hj).1
  have same := (domains j jdist).2
  let L := 2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹
  have large : 2 ≤ L := by
    dsimp [L]
    have := E.Δ_pos; have := E.T_pos
    linarith [inv_pos.mpr E.β₁_pos,inv_pos.mpr E.b_pos]
  have near := same p (close.trans_le (mul_le_mul_of_nonneg_right large (hρ j).le)) j
    (mem_ball_self (mul_pos ((by norm_num : (0:ℝ)<2).trans_le large) (hρ j)))
  have l := lip p.val j.val
  rw [near,edist_dist,← ENNReal.ofReal_mul hΛ.le] at l
  have lp := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛ.le dist_nonneg)).mp l
  have lj : ρ j ≤ 2 * ρ p := by
    have hΔ1 : 1 < E.Δ := lt_trans (by rw [lt_div_iff₀ E.β₂_pos]; linarith [E.β₂_lt] : 1 < 100 / E.β₂) E.Δ_gt
    have small : E.Λ ≤ (1:ℝ)/4 := by
      have := E.Λ_c1
      nlinarith [mul_nonneg (sub_nonneg.mpr hΔ1.le) hΛ.le]
    have d := mul_le_mul_of_nonneg_left close.le hΛ.le
    have d' := mul_le_mul_of_nonneg_right small (show 0 ≤ 2 * ρ j from mul_nonneg (by norm_num) (hρ j).le)
    linarith [neg_abs_le (ρ p.val - ρ j.val)]
  constructor
  · exact physical_circle_family (pieceInteriorMetric (S.W n) (S.g n) ⊤) ĝ
      (inducedMetricSpace_hmetric ĝ) dom p j (hρ j) lj close
      (F.circle.chart j hj) (F.circle.chart_center j hj)
      (F.sectional_buffer 102 (by norm_num) le_rfl j jdist)
  · have hl := ofReal_two_mul_firstVolumeScale_lt_of_collapsed (S.g n) p.val hm1
        (boundaryCounterexampleRatio_mul_le S.δ₀ (Nat.le_add_left 1 n)) (S.coll n p pdist)
    have hanti := firstVolumeScale_anti_of_le (S.g n) p.val (inv_pos.mpr hm) hnm
    refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hl
    have h := (window p.val).2
    change m * ρ p.val ≤ 2*m*firstVolumeScale (S.g n) p.val m⁻¹
    nlinarith [mul_le_mul_of_nonneg_left (h.le.trans (mul_le_mul_of_nonneg_left hanti (by norm_num : 0 ≤ (2:ℝ)))) hm.le]

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Filter Metric Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology DifferentialGeometry.Topology
open GC.Endpoint GC.LongTime GC.MetricGeometry GC.Topology GC.GraphManifold
open scoped Manifold Topology ContDiff ENNReal

namespace RicciFlowStacksProject
attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  interiorChartedT_BDRY1 interiorManifoldT_BDRY1

/-- A larger gap between the local scale and the curvature radius includes
every smaller request, with precisely the same scale function and circles. -/
theorem RegularCircuitEstimate.mono {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {β : ℕ → ℝ} {w w' : ℝ} {k n : ℕ}
    (h : RegularCircuitEstimate W g β w w' n) (hkn : k ≤ n) :
    RegularCircuitEstimate W g β w w' k := by
  obtain ⟨ρ,hρ,hs,hw,h⟩ := h
  refine ⟨ρ,hρ,hs,hw,?_⟩
  intro p hp hr
  obtain ⟨family,radius⟩ := h p hp hr
  exact ⟨family,(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hkn) (hρ p).le)).trans_lt radius⟩

/-- For any desired scale separation, sufficiently collapsed genuine
Riemannian pieces with cusp boundary have the regular circle conclusion. -/
theorem relative_threshold_for_regular_circuits (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧ ∀ k : ℕ,
      ∃ δ > 0, δ < euclideanThreeUnitBallVolume ∧
        ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier), boundaryCollapseHypotheses W g K A δ →
            RegularCircuitEstimate W g β w w' k := by
  classical
  obtain ⟨δ₀,hδ₀,β,w,w',th,tail⟩ := regular_circuits_from_relative_collapse K hK A hA
  refine ⟨β,w,w',th,?_⟩
  intro k
  by_contra! fail
  let δ (n : ℕ) := boundaryCounterexampleRatio δ₀ (n+1)
  have wrong (n : ℕ) := fail (δ n) (boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n))
    (boundaryCounterexampleRatio_lt_volume _ _)
  choose W conn g tests no using wrong
  let S : BoundaryStandingSequence_BSTD1 K A δ₀ :=
    ⟨δ₀,hδ₀,le_rfl,W,conn,g,fun n => (tests n).1.some,fun n => (tests n).2.1,fun n => (tests n).2.2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tail S)
  let n := max N k
  exact no n ((hN n (le_max_left _ _)).mono ((le_max_right _ _).trans (Nat.le_succ _)))

/-- On an observed cut, retain the geometric origin of the metric on the
boundary piece. Other possibilities on this cut are a hyperbolic interior,
or a component with empty boundary. -/
def HasRegularCircuitCuts {P : OrientedThreeStage.{0}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} (s : RegularSlice F.observation)
    (β : ℕ → ℝ) (w w' : ℝ) (k : ℕ) : Prop :=
  ∀ C : ConnectedComponents s.stage.Carrier,
    ∃ D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C),
      D.reconstructionAtlas.Incompressible D.reconstruction ∧
      ∀ i : Fin D.components.count,
        (∃ geometry : D.carrier.InteriorGeometry (D.components.piece i),
          isHyperbolicInteriorGeometry geometry) ∨
        (D.component i).model.boundary (D.component i).Carrier = ∅ ∨
        (let _ : ConnectedSpace (D.component i).Carrier := D.components.connected i
         ∃ h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier,
           isInducedCutMetric (s.componentMetric C) D i h ∧
           RegularCircuitEstimate (D.component i) h β w w' k)

/-- For every late nonempty observation sequence in the same native flow
and every requested separation, the actual incompressible cuts can be made
so that all their collapsed boundary pieces have the mean circumference bound. -/
theorem observed_regular_circuit_cuts {P : OrientedThreeStage.{0}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : 10 ≤ K) (tests : hasLateSequenceTests F K)
    (slices : ℕ → RegularSlice F.observation) (late : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (nonempty : ∀ j, Nonempty (slices j).stage.Carrier) :
    ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧ ∀ k : ℕ,
      ∀ᶠ n : ℕ in atTop, HasRegularCircuitCuts (F:=F) (slices n) β w w' k := by
  obtain ⟨A,hA,tail⟩ := tests slices late nonempty
  obtain ⟨β,w,w',th,threshold⟩ := relative_threshold_for_regular_circuits K hK A hA
  refine ⟨β,w,w',th,?_⟩
  intro k
  obtain ⟨δ,hδ,hδ',apply⟩ := threshold k
  obtain ⟨N,hN⟩ := tail δ hδ hδ'
  filter_upwards [eventually_ge_atTop N] with n hn
  intro C
  obtain ⟨D,⟨pieces⟩,inc⟩ := hN n hn C
  refine ⟨D,hasExteriorAreaObstructionAfter_iff.mp inc.toObstruction,?_⟩
  intro i
  let _ : ConnectedSpace (D.component i).Carrier := D.components.connected i
  cases pieces i with
  | hyperbolic h h' => exact Or.inl ⟨h,h'⟩
  | nonnegative _ _ closed _ => exact Or.inr (Or.inl closed)
  | collapsed h induced collapse =>
    obtain closed | relative := collapse
    · exact Or.inr (Or.inl closed.1)
    · exact Or.inr (Or.inr ⟨h,induced,apply _ h relative⟩)

/-- A flow with surgery starting from the prescribed initial metric has
the nearby short-circuit conclusion. The theorem ranges over its
genuinely late nonempty observations. -/
theorem exists_surgery_with_regular_circuit_cuts (P : OrientedThreeStage.{0}) (g : P.Metric)
    (K : ℕ) (hK : 20 ≤ K) :
    ∃ F : GC.Interface.RawSurgery P g,
      ∀ slices : ℕ → RegularSlice F.observation, (∀ n : ℕ, (n : ℝ) < (slices n).time) →
      (∀ n, Nonempty (slices n).stage.Carrier) →
      ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧ ∀ k : ℕ,
        ∀ᶠ n : ℕ in atTop, HasRegularCircuitCuts (F:=F) (slices n) β w w' k := by
  obtain ⟨_,F,_,_,_,_,tests⟩ := Ch11.exists_surgery_with_late_sequence_tests_C11R
    exists_surgery_with_decaying_accuracy_enhanced P g K hK
  exact ⟨F,observed_regular_circuit_cuts F K (by omega) tests⟩

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.Ehresmann
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlowStacksProject
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- A universal bound suffices; the chart buffers were chosen for existence. -/
def circleLengthFactor : ℝ := 8*chartModelVolume.toReal + 1

theorem circleLengthFactor_pos : 0 < circleLengthFactor := by
  unfold circleLengthFactor
  linarith [ENNReal.toReal_nonneg (a:=chartModelVolume)]

/-- There is a whole regular level near each marked point with an intrinsically
short full circuit. Its base coordinate is within one unit of the marked value. -/
theorem LocalFiberLengths.short_circuit {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X] {g : SmoothRiemannianMetric (𝓡 3) X}
    {p : X} {s : ℝ} (chart : LocalFiberLengths g p s) (hs : 0<s) :
    ∃ (U : Set X) (η : X → E₂) (γ : Circle → X), IsOpen U ∧ p ∈ U ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ,E₂) ∞ η U ∧ (∀ x ∈ U, Surjective (mfderiv (𝓡 3) 𝓘(ℝ,E₂) η x)) ∧
      ContMDiff (𝓡 1) (𝓡 3) ∞ γ ∧ _root_.Topology.IsEmbedding γ ∧
      dist (η (γ 1)) (η p) < 1 ∧ range γ = {x | x ∈ U ∧ η x=η (γ 1)} ∧
      (∀ u : Circle, riemannianEDistOf g p (γ u) < ENNReal.ofReal (208*s)) ∧
      riemannianCurveELength g (fun t => γ (Circle.exp t)) 0 (2*Real.pi) <
        ENNReal.ofReal (circleLengthFactor*s) := by
  obtain ⟨U,η,H,op,up,mark,ηsm,rank,Hsm,inj,levels,near,budget⟩ := chart
  have sub : ball (η p) 1 ⊆ ball (0:E₂) 8 := by
    intro x hx
    change dist x 0 < 8
    change dist x (η p) < 1 at hx
    linarith [dist_triangle x (η p) 0, dist_zero_right (η p)]
  have room : ENNReal.ofReal s * (8*chartModelVolume) <
      ENNReal.ofReal (circleLengthFactor*s) * ENNReal.ofReal Real.pi := by
    have vfin : chartModelVolume ≠ ⊤ := ENNReal.ofReal_ne_top
    have hv := ENNReal.toReal_nonneg (a:=chartModelVolume)
    have hc := circleLengthFactor_pos
    calc
      _ = ENNReal.ofReal (s * (8*chartModelVolume.toReal)) := by
        rw [ENNReal.ofReal_mul hs.le,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),
          ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal vfin]
      _ < ENNReal.ofReal ((circleLengthFactor*s)*Real.pi) := by
        apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hs.le (mul_nonneg (by norm_num) hv))).mpr
        have hpos := mul_pos (mul_pos hc hs) (sub_pos.mpr (by linarith [Real.pi_gt_three] : 1<Real.pi))
        dsimp [circleLengthFactor] at hpos ⊢
        nlinarith
      _ = _ := ENNReal.ofReal_mul (mul_pos hc hs).le
  obtain ⟨z,hz,short⟩ := nearby_short_fiber (budget _ measurableSet_ball sub) room
  let zb : planeBallOpens 8 := ⟨z,sub hz⟩
  let γ (u : Circle) := H (u,zb)
  have eq := levels zb
  have mem : γ 1 ∈ range γ := ⟨1,rfl⟩
  have val : η (γ 1) = z := ((eq ▸ mem) : γ 1 ∈ {x | x ∈ U ∧ η x=zb.val}).2
  have γsm : ContMDiff (𝓡 1) (𝓡 3) ∞ γ := Hsm.comp (contMDiff_id.prodMk contMDiff_const)
  have γinj : Injective γ := fun _ _ he => congrArg Prod.fst (inj he)
  refine ⟨U,η,γ,op,up,ηsm,rank,γsm,(γsm.continuous.isClosedEmbedding γinj).isEmbedding,
    val ▸ hz,?_,near zb,?_⟩
  · simpa only [val] using eq
  · simpa only [fullFiberLength,dite_eq_left (sub hz)] using short

/-- If the scale gap was requested with k ≥ q C, a short nearby circuit
has length less than one q-th of the original lower curvature radius.
The extended-radius formulation includes infinite curvature radius. -/
theorem shorter_than_curvature_scale {s : ℝ} (hs : 0<s) {R L : ℝ≥0∞} (q k : ℕ)
    (request : (q:ℝ)*circleLengthFactor ≤ (k:ℝ))
    (lengthBound : L < ENNReal.ofReal (circleLengthFactor*s))
    (scaleGap : ENNReal.ofReal ((k:ℝ)*s) < R) :
    (q:ℝ≥0∞)*L < R := by
  apply lt_of_le_of_lt _ scaleGap
  calc
    _ ≤ (q:ℝ≥0∞) * ENNReal.ofReal (circleLengthFactor*s) := by gcongr
    _ = ENNReal.ofReal (((q:ℝ)*circleLengthFactor)*s) := by
      rw [mul_assoc,ENNReal.ofReal_mul (Nat.cast_nonneg q),ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right request hs.le)

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology DifferentialGeometry.Topology
open GC.Endpoint GC.LongTime GC.MetricGeometry GC.Topology GC.GraphManifold
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlowStacksProject
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  interiorChartedT_BDRY1 interiorManifoldT_BDRY1

/-- A complete nearby regular level, with the actual circumference and
the distance of every one of its points bounded on the curvature scale R. -/
def NearbyRegularCircuit {X : Type*} [TopologicalSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]
    (g : SmoothRiemannianMetric (𝓡 3) X) (p : X) (q : ℕ) (R : ℝ≥0∞) : Prop :=
  ∃ (U : Set X) (η : X → E₂) (γ : _root_.Circle → X), IsOpen U ∧ p ∈ U ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ,E₂) ∞ η U ∧ (∀ x ∈ U, Surjective (mfderiv (𝓡 3) 𝓘(ℝ,E₂) η x)) ∧
    ContMDiff (𝓡 1) (𝓡 3) ∞ γ ∧ _root_.Topology.IsEmbedding γ ∧
    dist (η (γ 1)) (η p) < 1 ∧ range γ = {x | x ∈ U ∧ η x=η (γ 1)} ∧
    (∀ u : _root_.Circle, (q:ℝ≥0∞)*riemannianEDistOf g p (γ u) < R) ∧
    (q:ℝ≥0∞)*riemannianCurveELength g (fun t => γ (Circle.exp t)) 0 (2*Real.pi) < R

/-- The existence statement retains the marked point, the rank test on the
original cut piece, the original curvature radius and the physical metric. -/
def ShortCircuitsInPiece (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (β : ℕ → ℝ) (w w' : ℝ) (q : ℕ) : Prop :=
  ∃ ρ : W.Carrier → ℝ, ∃ hρ : ∀ x, 0<ρ x, ContMDiff W.model 𝓘(ℝ,ℝ) ∞ ρ ∧
   (∀ x, firstVolumeScale g x w / 2 < ρ x ∧ ρ x < 2*firstVolumeScale g x w') ∧
    ∀ p : W.pieceInterior ⊤, ENNReal.ofReal 10 < distanceToBoundary W g p →
      @scaledSplittingRank.{0,0} W.Carrier (inducedMetricSpace g) ρ hρ β p.val = 2 →
      NearbyRegularCircuit (pieceInteriorMetric W g ⊤) p q (curvatureRadius g p)

theorem RegularCircuitEstimate.short_circuits {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {β : ℕ → ℝ} {w w' : ℝ} {q k : ℕ}
    (h : RegularCircuitEstimate W g β w w' k)
    (request : (q:ℝ)*max circleLengthFactor 208 ≤ (k:ℝ)) : ShortCircuitsInPiece W g β w w' q := by
  obtain ⟨ρ,hρ,sm,window,regular⟩ := h
  refine ⟨ρ,hρ,sm,window,?_⟩
  intro p pdist rankp
  obtain ⟨chart,gap⟩ := regular p pdist rankp
  obtain ⟨U,η,γ,op,member,smooth,rank,γsm,emb,base,level,near,short⟩ := chart.short_circuit (hρ p)
  refine ⟨U,η,γ,op,member,smooth,rank,γsm,emb,base,level,?_,?_⟩
  · intro u
    apply lt_of_le_of_lt _ gap
    calc
      _ ≤ (q:ℝ≥0∞)*ENNReal.ofReal (208*ρ p) := by gcongr; exact (near u).le
      _ = ENNReal.ofReal (((q:ℝ)*208)*ρ p) := by
        rw [mul_assoc,ENNReal.ofReal_mul (Nat.cast_nonneg q),ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_max_right circleLengthFactor 208) (Nat.cast_nonneg q)).trans request)
        (hρ p).le)
  · exact shorter_than_curvature_scale (hρ p) q k
      ((mul_le_mul_of_nonneg_left (le_max_left circleLengthFactor 208) (Nat.cast_nonneg q)).trans request)
      short gap

/-- Genuine incompressible cuts in the late slices of one flow starting
from the input metric. The cuts and chosen level may depend on q. -/
theorem exists_surgery_with_nearby_short_circuits (P : OrientedThreeStage.{0}) (g : P.Metric)
    (K : ℕ) (hK : 20 ≤ K) :
    ∃ F : GC.Interface.RawSurgery P g,
      ∀ slices : ℕ → RegularSlice F.observation, (∀ n : ℕ, (n : ℝ)<(slices n).time) →
      (∀ n, Nonempty (slices n).stage.Carrier) →
      ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧ ∀ q : ℕ,
        ∀ᶠ n : ℕ in atTop, ∀ C : ConnectedComponents (slices n).stage.Carrier,
          ∃ D : TorusDecomposition ((slices n).stage.toClosedOrientedManifold.component C),
            D.reconstructionAtlas.Incompressible D.reconstruction ∧ ∀ i : Fin D.components.count,
              (∃ geometry : D.carrier.InteriorGeometry (D.components.piece i), isHyperbolicInteriorGeometry geometry) ∨
              (D.component i).model.boundary (D.component i).Carrier = ∅ ∨
              (let _ : ConnectedSpace (D.component i).Carrier := D.components.connected i
               ∃ h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier,
                 isInducedCutMetric ((slices n).componentMetric C) D i h ∧ ShortCircuitsInPiece (D.component i) h β w w' q) := by
  obtain ⟨F,works⟩ := exists_surgery_with_regular_circuit_cuts P g K hK
  refine ⟨F,?_⟩
  intro slices late nonempty
  obtain ⟨β,w,w',th,each⟩ := works slices late nonempty
  refine ⟨β,w,w',th,?_⟩
  intro q
  let k := ⌈(q:ℝ)*max circleLengthFactor 208⌉₊
  filter_upwards [each k] with n hn
  intro C
  obtain ⟨D,inc,pieces⟩ := hn C
  refine ⟨D,inc,?_⟩
  intro i
  let _ : ConnectedSpace (D.component i).Carrier := D.components.connected i
  obtain geom | closed | ⟨h,induced,estimate⟩ := pieces i
  · exact Or.inl geom
  · exact Or.inr (Or.inl closed)
  · exact Or.inr (Or.inr ⟨h,induced,estimate.short_circuits (Nat.le_ceil _)⟩)

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold MeasureTheory Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.Ehresmann
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlowStacksProject
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual once-around circumference is Borel measurable in the two
base coordinates. It is extended by zero away from the coordinate disk. -/
theorem measurable_fullFiberLength {X : Type u} [MetricSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]
    (g : SmoothRiemannianMetric (𝓡 3) X) {H : Circle × planeBallOpens 8 → X}
    (sm : ContMDiff ((𝓡 1).prod 𝓘(ℝ,E₂)) (𝓡 3) ∞ H) (x₀ : X) : Measurable (fullFiberLength g H) := by
  classical
  let f := circleAngleMap H x₀
  let V (x : E₃) := mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x (circleSourceBasis 2)
  let J (x : E₃) := ENNReal.ofReal (Real.sqrt (g.inner (f x) (V x) (V x)))
  have smooth := circleAngleMap_smooth sm x₀
  have hV := contMDiffOn_source_partial circleAngleDomain.isOpen smooth (m:=∞) (by simp) (circleSourceBasis 2)
  have Jcont : ContinuousOn J circleAngleDomain := by
    intro x hx
    have hv := hV.contMDiffAt (circleAngleDomain.isOpen.mem_nhds hx)
    have inn := FiniteSoul.contMDiffAt_inner_along g (le_refl (∞:ℕ∞ω)) hv hv
    exact (ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp inn.continuousAt)).continuousWithinAt
  let F : E₂ × ℝ → ℝ≥0∞ := circleAngleDomain.carrier.indicator J ∘ circleCoordinates.symm
  have jm : Measurable (circleAngleDomain.carrier.indicator J) :=
    Jcont.measurable_piecewise continuous_zero.continuousOn circleAngleDomain.isOpen.measurableSet
  have fm : Measurable F := jm.comp circleCoordinates.symm.continuous.measurable
  have eint := fm.lintegral_prod_right' (ν:=volume.restrict (Icc (0:ℝ) (2*Real.pi)))
  convert eint using 1
  funext z
  by_cases hz : z∈ball (0:E₂) 8
  · rw [fullFiberLength_eq_circuit g H x₀ hz,circleCircuitLength,riemannianCurveELength]
    apply lintegral_congr
    intro t
    let x := circleCoordinates.symm (z,t)
    have hx : x ∈ circleAngleDomain := by
      change (circleCoordinates (circleCoordinates.symm (z,t))).1 ∈ ball 0 8
      simpa using hz
    have hf := (smooth.contMDiffAt (circleAngleDomain.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have cv := congrArg (fun v : E₃ => Real.sqrt (g.inner (f x)
      (mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x v) (mfderiv 𝓘(ℝ,E₃) (𝓡 3) f x v))) (circle_vertical_derivative z t).deriv
    change ENNReal.ofReal (riemannianCurveSpeed g (f ∘ fun s : ℝ => circleCoordinates.symm (z,s)) t) =
      circleAngleDomain.carrier.indicator J x
    rw [Set.indicator_of_mem (show x∈circleAngleDomain.carrier from hx),(riemannianCurveSpeed_comp g hf (circle_vertical_derivative z t).differentiableAt).trans cv]
  · rw [fullFiberLength,dite_eq_right hz]
    have zero (t : ℝ) : F (z,t) = 0 := by
      apply Set.indicator_of_notMem
      change (circleCoordinates (circleCoordinates.symm (z,t))).1 ∉ ball (0:E₂) 8
      simpa using hz
    simp only [zero,lintegral_zero]

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology DifferentialGeometry.Topology
open GC.Endpoint GC.LongTime GC.MetricGeometry GC.Topology GC.GraphManifold
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlowStacksProject
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  interiorChartedT_BDRY1 interiorManifoldT_BDRY1

/-- The exceptional set is measured in the base plane. The same smooth
trivialization supplies the length at every base value in the disk. -/
def FiberProportion {X : Type u} [TopologicalSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]
    (g : SmoothRiemannianMetric (𝓡 3) X) (p : X) (R : ℝ≥0∞) (q m : ℕ) (a : ℝ) : Prop :=
  ∃ (U : Set X) (η : X → E₂) (H : _root_.Circle × planeBallOpens 8 → X),
    IsOpen U ∧ p∈U ∧ ‖η p‖<4 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ,E₂) ∞ η U ∧
    (∀ x∈U, Surjective (mfderiv (𝓡 3) 𝓘(ℝ,E₂) η x)) ∧
    ContMDiff ((𝓡 1).prod 𝓘(ℝ,E₂)) (𝓡 3) ∞ H ∧ Injective H ∧
    (∀ z : planeBallOpens 8, range (fun u : _root_.Circle => H (u,z)) = {x | x∈U ∧ η x=z.val}) ∧
    let D := ball (η p) a
    let E := {z ∈ D | R ≤ (q:ℝ≥0∞)*fullFiberLength g H z}
    MeasurableSet E ∧ (m:ℝ≥0∞) * volume E ≤ volume D

private theorem disk_area_request (q m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ k : ℕ, 0 < k ∧ ∀ z : E₂,
      (m:ℝ≥0∞) * ((q:ℝ≥0∞) * (8*chartModelVolume)) ≤ (k:ℝ≥0∞) * volume (ball z a) := by
  have area : 0 < a^2*Real.pi := mul_pos (sq_pos_of_pos ha) Real.pi_pos
  obtain ⟨k,gt⟩ := exists_nat_gt ((m:ℝ)*((q:ℝ)*(8*chartModelVolume.toReal))/(a^2*Real.pi))
  have kn : 0 < k := by
    have h0 : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) gt
    exact_mod_cast h0
  refine ⟨k,kn,?_⟩
  intro z
  have cmp := ENNReal.ofReal_le_ofReal ((div_lt_iff₀ area).mp gt).le
  have vfin : chartModelVolume ≠ ⊤ := ENNReal.ofReal_ne_top
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal vfin,
    ENNReal.ofReal_mul (sq_nonneg a), ENNReal.ofReal_pow ha.le,EuclideanSpace.volume_ball_fin_two] using cmp

/-- Markov's estimate compares the actual long-fiber set with the entire
coordinate disk. The curvature radius is allowed to be infinite. -/
theorem LocalFiberLengths.proportion {X : Type u} [MetricSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]
    {g : SmoothRiemannianMetric (𝓡 3) X} {p : X} {s a : ℝ} (chart : LocalFiberLengths g p s)
    (hs : 0<s) (ha : a≤4) {R : ℝ≥0∞} (q m k : ℕ) (hk : 0<k)
    (gap : ENNReal.ofReal ((k:ℝ)*s) < R)
    (request : ∀ z : E₂, (m:ℝ≥0∞)*((q:ℝ≥0∞)*(8*chartModelVolume))
      ≤ (k:ℝ≥0∞)*volume (ball z a)) : FiberProportion g p R q m a := by
  obtain ⟨U,η,H,op,hp,mark,smooth,rank,sm,inj,levels,_,budget⟩ := chart
  refine ⟨U,η,H,op,hp,mark,smooth,rank,sm,inj,levels,?_⟩
  let D := ball (η p) a
  let E := {z ∈ D | R ≤ (q:ℝ≥0∞)*fullFiberLength g H z}
  have sub : D ⊆ ball 0 8 := by
    intro z hz
    change dist z (η p) < a at hz
    change dist z 0 < 8
    linarith [dist_triangle z (η p) 0,dist_zero_right (η p)]
  have hm : MeasurableSet E := measurableSet_ball.inter
    (measurableSet_le measurable_const (measurable_const.mul (measurable_fullFiberLength g sm p)))
  refine ⟨hm,?_⟩
  have e : E ⊆ ball 0 8 := fun _ hz => sub hz.1
  have markov := @long_levels_area (fun z => (q:ℝ≥0∞)*fullFiberLength g H z) E R
    ((q:ℝ≥0∞)*(ENNReal.ofReal s*(8*chartModelVolume))) hm (by
      rw [lintegral_const_mul' _ _ (by finiteness)]
      gcongr; exact budget E hm e) (fun _ hz => hz.2)
  have hbase : (k:ℝ≥0∞)*volume E ≤ (q:ℝ≥0∞)*(8*chartModelVolume) := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).mp
    calc
      _ = ENNReal.ofReal ((k:ℝ)*s) * volume E := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast];ring
      _ ≤ R * volume E := by gcongr
      _ ≤ _ := by simpa only [mul_left_comm,mul_assoc,mul_comm] using markov
  apply (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hk.ne') (by finiteness : (k:ℝ≥0∞)≠⊤)).mp
  calc
    _ = (m:ℝ≥0∞)*((k:ℝ≥0∞)*volume E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ _ := request (η p)

/-- The relative exceptional-area conclusion on an actual cut piece. -/
def ProportionInPiece (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (β : ℕ → ℝ) (w w' : ℝ) (q m : ℕ) (a : ℝ) : Prop :=
  ∃ ρ : W.Carrier → ℝ, ∃ hρ : ∀ x, 0<ρ x, ContMDiff W.model 𝓘(ℝ,ℝ) ∞ ρ ∧
    (∀ x, firstVolumeScale g x w / 2 < ρ x ∧ ρ x < 2*firstVolumeScale g x w') ∧
    ∀ p : W.pieceInterior ⊤, ENNReal.ofReal 10 < distanceToBoundary W g p →
      @scaledSplittingRank.{0,0} W.Carrier (inducedMetricSpace g) ρ hρ β p.val = 2 →
      FiberProportion (pieceInteriorMetric W g ⊤) p (curvatureRadius g p) q m a

/-- For every fixed base-disk radius and fraction 1/m, sufficiently late
cuts have at most that area fraction of fibers with circumference ≥ Rₚ/q. -/
theorem exists_surgery_with_short_fiber_proportions (P : OrientedThreeStage.{0}) (g : P.Metric)
    (K : ℕ) (hK : 20≤K) :
    ∃ F : GC.Interface.RawSurgery P g,
      ∀ slices : ℕ → RegularSlice F.observation, (∀ n : ℕ, (n:ℝ)<(slices n).time) →
      (∀ n, Nonempty (slices n).stage.Carrier) →
      ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧ ∀ (q m : ℕ) (a : ℝ), 0<a → a≤4 →
        ∀ᶠ n : ℕ in atTop, ∀ C : ConnectedComponents (slices n).stage.Carrier,
          ∃ D : TorusDecomposition ((slices n).stage.toClosedOrientedManifold.component C),
            D.reconstructionAtlas.Incompressible D.reconstruction ∧ ∀ i : Fin D.components.count,
              (∃ geometry : D.carrier.InteriorGeometry (D.components.piece i), isHyperbolicInteriorGeometry geometry) ∨
              (D.component i).model.boundary (D.component i).Carrier = ∅ ∨
              (let _ : ConnectedSpace (D.component i).Carrier := D.components.connected i
               ∃ h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier,
                 isInducedCutMetric ((slices n).componentMetric C) D i h ∧ ProportionInPiece (D.component i) h β w w' q m a) := by
  obtain ⟨F,works⟩ := exists_surgery_with_regular_circuit_cuts P g K hK
  refine ⟨F,?_⟩
  intro slices late nonempty
  obtain ⟨β,w,w',th,each⟩ := works slices late nonempty
  refine ⟨β,w,w',th,?_⟩
  intro q m a ha ha'
  obtain ⟨k,hk,request⟩ := disk_area_request q m ha
  filter_upwards [each k] with n hn
  intro C
  obtain ⟨D,inc,pieces⟩ := hn C
  refine ⟨D,inc,?_⟩
  intro i
  let _ : ConnectedSpace (D.component i).Carrier := D.components.connected i
  obtain geom | closed | ⟨h,induced,ρ,hρ,smooth,window,reg⟩ := pieces i
  · exact Or.inl geom
  · exact Or.inr (Or.inl closed)
  · refine Or.inr (Or.inr ⟨h,induced,ρ,hρ,smooth,window,?_⟩)
    intro p pd rank
    obtain ⟨chart,gap⟩ := reg p pd rank
    let _ := inducedMetricSpace h
    exact chart.proportion (hρ p) ha' q m k hk gap request

end RicciFlowStacksProject
end

#print axioms RicciFlowStacksProject.measurable_fullFiberLength
#print axioms RicciFlowStacksProject.FiberProportion
#print axioms RicciFlowStacksProject.LocalFiberLengths.proportion
#print axioms RicciFlowStacksProject.ProportionInPiece
#print axioms RicciFlowStacksProject.exists_surgery_with_short_fiber_proportions
