import IndexTheory.SpinCIndex.Applications.DeterminantAngularCurvature4
import SpinCIndex.evidence.ProSuppliedConnectionConsumer
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! The exact global identity d Psi_A = pi^* c_A on the original punctured determinant bundle. The same supplied connection, actual intrinsic curvature, existing first Chern form and actual projection derivative are preserved. No orientation, fundamental class or index premise is used. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantAngularFirstChern4
open IndexTheory.Index IndexTheory.Index.Spin4
open DeterminantGlobalAngular4 DeterminantAngularSmooth4 DeterminantAngularCurvature4
open CotangentExterior DeterminantCurvatureVariation4 ProSuppliedConnectionConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "J" => I.prod 𝓘(ℝ, ℂ)
local notation "P" => puncturedTotalSpace C

omit [SigmaCompactSpace M] in
/-- The curvature of the constructed angular form is the original supplied
connection's intrinsic curvature pulled back by the literal bundle projection. -/
theorem angularForm_exterior (p : P) (X Y : TangentSpace J p) :
    DifferentialForm.exteriorDerivative (angularForm A g q RA) p ![X,Y] =
      (-1 / (2 * Real.pi)) *
        (suppliedCurvatureValue g q A RA p.val.proj
          (mfderiv J I (fun r : P => r.val.proj) p X)
          (mfderiv J I (fun r : P => r.val.proj) p Y)).im := by
  let : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
    determinantCovariantDerivative_contMDiff A g q RA
  let inc : P → C.determinantCore.TotalSpace := Subtype.val
  let inv : E4 × ℂ → P := (extChartAt J p).symm
  let f : E4 × ℂ → C.determinantCore.TotalSpace := inc ∘ inv
  let x : E4 × ℂ := extChartAt J p p
  let α := fun r : P => (angularCovector A r.val).comp (mfderiv J J inc r)
  have hi : ContMDiff J J ∞ inc := contMDiff_subtype_val
  have hinv : ContMDiffOn 𝓘(ℝ, E4 × ℂ) J ∞ inv (extChartAt J p).target :=
    contMDiffOn_extChartAt_symm p
  have hx : x ∈ (extChartAt J p).target := mem_extChartAt_target p
  have hback : inv x = p := (extChartAt J p).left_inv (mem_extChartAt_source p)
  have hf : ContMDiffOn 𝓘(ℝ, E4 × ℂ) J ∞ f (extChartAt J p).target :=
    hi.comp_contMDiffOn hinv
  have heq : chartCovector α p =ᶠ[𝓝 x] pulledAngular A f := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with z hz
    have hd := mfderiv_comp z ((hi (inv z)).mdifferentiableAt (by simp))
      ((hinv.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)).mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, E4 × ℂ) J f z = _ at hd
    apply ContinuousLinearMap.ext
    intro v
    change angularCovector A (f z)
      (mfderiv J J inc (inv z) (mfderiv 𝓘(ℝ, E4 × ℂ) J inv z v)) =
      angularCovector A (f z) (mfderiv 𝓘(ℝ, E4 × ℂ) J f z v)
    rw [hd]
    rfl
  have hform := exteriorDerivative_ofCotangent_center α
    (fun r => CotangentPullback.contMDiffAt_cotangent_pullback (hi r)
      (angularCovector_contMDiffAt A g q RA r.val r.property)) p X Y
  change DifferentialForm.exteriorDerivative (angularForm A g q RA) p ![X,Y] = _ at hform
  rw [hform, heq.fderiv_eq]
  have hzero : (f x).snd ≠ 0 := by
    change (inv x).val.snd ≠ 0
    exact (inv x).property
  rw [pulledAngular_exterior A (isOpen_extChartAt_target p) hf hx hzero]
  let b : P → M := fun r => r.val.proj
  have hb : ContMDiff J I ∞ b :=
    (DeterminantTotalSpaceGeometry4.projection_contMDiff C).comp hi
  have hdb := mfderiv_comp x ((hb (inv x)).mdifferentiableAt (by simp))
    ((hinv.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hx)).mdifferentiableAt (by simp))
  have hdir (Z : TangentSpace J p) :
      mfderiv 𝓘(ℝ, E4 × ℂ) I (fun y => (f y).proj) x
        (tangentSpaceModelContinuousLinearEquiv (I := J) p Z) = mfderiv J I b p Z := by
    have h := congrArg (fun L => L (tangentSpaceModelContinuousLinearEquiv (I := J) p Z)) hdb
    change mfderiv 𝓘(ℝ, E4 × ℂ) I (fun y => (f y).proj) x _ = _ at h
    rw [h]
    have hdInv : mfderiv 𝓘(ℝ, E4 × ℂ) J inv x
        (tangentSpaceModelContinuousLinearEquiv (I := J) p Z) = Z := by
      have ht := TangentBundle.symmL_trivializationAt (I := J) (mem_chart_source (ModelProd H ℂ) p)
      rw [(I.prod 𝓘(ℝ, ℂ)).range_eq_univ, mfderivWithin_univ] at ht
      rw [← ht]
      rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source (ModelProd H ℂ) p)]
      exact (tangentBundleCore J P).coordChange_self (achart (ModelProd H ℂ) p) p
        (mem_chart_source (ModelProd H ℂ) p) Z
    change mfderiv J I b (inv x)
      (mfderiv 𝓘(ℝ, E4 × ℂ) J inv x (tangentSpaceModelContinuousLinearEquiv (I := J) p Z)) = _
    rw [hdInv, hback]
  rw [hdir X, hdir Y]
  have hcurv := congrArg (fun r : P => (show ℂ from
    riemannOp A.determinantCovariantDerivative r.val.proj
      (show TangentSpace I r.val.proj from mfderiv J I b p X)
      (show TangentSpace I r.val.proj from mfderiv J I b p Y)
      (show C.determinantCore.Fiber r.val.proj from (1 : ℂ)))) hback
  exact congrArg (fun z : ℂ => (-1 / (2 * Real.pi)) * z.im) hcurv

/-- Exact global form identity for the SAME supplied determinant connection. -/
theorem angularForm_exterior_eq_pullback
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i)) :
    DifferentialForm.exteriorDerivative (angularForm A g q RA) =
      DifferentialForm.pullback (fun r : P => r.val.proj)
        ((DeterminantTotalSpaceGeometry4.projection_contMDiff C).comp contMDiff_subtype_val)
        (suppliedFirstChernForm g q hm hq A RA) := by
  ext p v
  change DifferentialForm.exteriorDerivative (angularForm A g q RA) p v =
    suppliedFirstChernForm g q hm hq A RA p.val.proj
      (fun j => mfderiv J I (fun r : P => r.val.proj) p (v j))
  rw [suppliedFirstChernForm_apply]
  have hv : v = ![v 0, v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv, angularForm_exterior A g q RA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_div]

end IndexTheory.SpinCIndex.DeterminantAngularFirstChern4
