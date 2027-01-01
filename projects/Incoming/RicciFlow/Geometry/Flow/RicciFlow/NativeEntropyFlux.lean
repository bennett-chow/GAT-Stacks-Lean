/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyBisection

/-! # The full real entropy tensor and its divergence flux -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

/-- At v = q log ρ this tensor is minus q times the conjugate soliton
defect. At a trial it gives the actual forward entropy cost. -/
def nativeEntropyForm (g : Met) (v : Sc) (q : ℝ) : BilinearField (E := E) (M := M) :=
  fun x => hessFun g v x - q • ricciBilinear g x + (1 / 2 : ℝ) • (metricFlatMap g x).toLinearMap

/-- Full real contraction for two independent smooth functions. -/
def nativeEntropyFluxContract (g : Met) : Prop :=
  ∀ (v : Sc) (q : ℝ),
    let B := nativeEntropyForm g v q
    tensorSq g B = nativeEntropyCost g v q ∧
    (∀ x Y Z, B x Y Z = B x Z Y) ∧
    (∃ A : Tensor0SField (I := II) (M := M) (n := ∞) 2, ∀ x Y Z, A x ![Y, Z] = B x Y Z) ∧
    ∀ w : Sc, ∃ V : Vec, (∀ x, V x = raised g B x (gradFun g w x)) ∧
      ∀ x, divergenceG g V x = tensorDiv g B x (gradFun g w x) +
        tensorPair g B (hessFun g w) x

open private frame_orthonormal ortho_repr divergence_eq_sum nablaBilinear_eval_sections from
  RicciFlow.Geometry.Operator.KahlerDirichletHessian
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance : IsManifold II 1 M := IsManifold.of_le (n := ∞) (by decide)
local notation "Bil" => BilinearField (E := E) (M := M)
local notation "Two" => Tensor0SField (I := II) (M := M) (n := ∞) 2

omit [SigmaCompactSpace M] in
private lemma form_symmetric (g : Met) (v : Sc) (q : ℝ) (x : M) (Y Z : TangentSpace II x) :
    nativeEntropyForm g v q x Y Z = nativeEntropyForm g v q x Z Y := by
  simp only [nativeEntropyForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hessFun_symm_of_boundaryless g v.contMDiff x Y Z]
  have hr : ricciBilinear g x Y Z = ricciBilinear g x Z Y := ricciTensor_symm g x Y Z
  have hm : (metricFlatMap g x).toLinearMap Y Z = (metricFlatMap g x).toLinearMap Z Y :=
    g.symm x Y Z
  rw [hr, hm]

omit [SigmaCompactSpace M] in
private lemma form_section (g : Met) (v : Sc) (q : ℝ) :
    ∃ A : Two, ∀ x Y Z, A x ![Y, Z] = nativeEntropyForm g v q x Y Z := by
  let H : Two := hessianSec (metricCov g) (metricCov_smooth g) v v.contMDiff
  let R : Two := metricRicci g
  let G : Two := metricTensorField g
  refine ⟨H - q • R + (1 / 2 : ℝ) • G, ?_⟩
  intro x Y Z
  have hv : ![Y, Z] = vec2 (I := II) Y Z := by ext i; fin_cases i <;> rfl
  have hH : H x ![Y, Z] = hessFun g v x Y Z := by
    rw [hv]
    exact hessianSec_metricCov_eq_hessFun g v.contMDiff x Y Z
  have hR : R x ![Y, Z] = ricciBilinear g x Y Z := by
    rw [hv, show R x = metricRicciAt g x from metricRicci_apply g x,
      metricRicciAt_apply_eq_ricciTensor]
    rfl
  have hG : G x ![Y, Z] = (metricFlatMap g x).toLinearMap Y Z :=
    metricTensorField_apply g x ![Y, Z]
  change H x ![Y, Z] - q * R x ![Y, Z] + (1 / 2 : ℝ) * G x ![Y, Z] = _
  rw [hH, hR, hG]
  rfl

omit [SigmaCompactSpace M] in
private lemma raised_form_smooth (g : Met) (v : Sc) (q : ℝ) (U : Vec) :
    ContMDiff II (𝓘(ℝ, E).prod II) ∞
      (T% fun x => raised g (nativeEntropyForm g v q) x (U x)) := by
  have hH := covApply_contMDiff (LeviCivita g) U.contMDiff (gradG g v).contMDiff
  have hR := (ricciSharp_contMDiff g).clm_bundle_apply U.contMDiff
  have h := (hH.sub_section ((contMDiff_const (c := q)).smul_section hR)).add_section
    ((contMDiff_const (c := (1 / 2 : ℝ))).smul_section U.contMDiff)
  convert h using 1
  funext x
  congr 1
  change raised g (nativeEntropyForm g v q) x (U x) =
    LeviCivita g (gradG g v) x (U x) - q • ricciSharp g x (U x) + (1 / 2 : ℝ) • U x
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro Z
  rw [inner_raised]
  simp only [nativeEntropyForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    inner_ricciSharp, hessFun_eq_cov_grad g v.contMDiff]
  rfl

omit [SigmaCompactSpace M] in
private lemma cov_raised_form (g : Met) (v : Sc) (q : ℝ) (U : Vec)
    (x : M) (X Z : TangentSpace II x) :
    let B := nativeEntropyForm g v q
    g.inner x (LeviCivita g (fun p => raised g B p (U p)) x X) Z =
      nablaBilinear g B x X (U x) Z + B x (LeviCivita g U x X) Z := by
  intro B
  let Z' : Vec := ⟨smoothExtensionTangent x Z, smoothExtensionTangent_contMDiff x Z⟩
  have hZ : Z' x = Z := smoothExtensionTangent_eq x Z
  obtain ⟨A, hA⟩ := form_section g v q
  have hn := nablaBilinear_eval_sections g B A hA U Z' x X
  have hm := (LeviCivita_isMetricCompatible g).mvfderiv_inner X
    ((raised_form_smooth g v q U).mdifferentiable (by simp) x)
    (Z'.contMDiff.mdifferentiable (by simp) x)
  have hf : (fun p => g.inner p (raised g B p (U p)) (Z' p)) =
      fun p => B p (U p) (Z' p) := funext fun p => inner_raised g _ p _ _
  rw [hf, hZ, inner_raised] at hm
  rw [hZ] at hn
  linarith only [hn, hm]

omit [SigmaCompactSpace M] in
private theorem form_contraction (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (q : ℝ) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E), nativeEntropyForm g v q x
      (LeviCivita g (gradientFun g u) x (smoothOrthoFrameBasis g x i))
      (smoothOrthoFrameBasis g x i)) =
      tensorPair g (nativeEntropyForm g v q) (hessFun g u) x := by
  classical
  let e := smoothOrthoFrameBasis g x
  unfold tensorPair
  apply Finset.sum_congr rfl
  intro i _
  let W := LeviCivita g (gradientFun g u) x (e i)
  change nativeEntropyForm g v q x W (e i) = _
  conv_lhs => rw [← e.sum_repr W]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [ortho_repr g x e (frame_orthonormal g x) W j]
  have hw : g.inner x W (e j) = hessFun g u x (e i) (e j) :=
    (hessFun_eq_cov_grad g u.contMDiff x (e i) (e j)).symm
  rw [g.symm x (e j) W, hw, form_symmetric g v q x (e j) (e i)]
  ring

omit [SigmaCompactSpace M] in
/-- The flux contracts the full real Hessian. Its divergence uses
the same Levi-Civita connection and metric trace as the cost. -/
theorem native_entropy_flux (g : Met) : nativeEntropyFluxContract g := by
  intro v q B
  refine ⟨rfl, form_symmetric g v q, form_section g v q, ?_⟩
  intro w
  let U := gradG g w
  let V : Vec := ⟨fun p => raised g B p (U p), raised_form_smooth g v q U⟩
  refine ⟨V, fun _ => rfl, ?_⟩
  intro x
  let e := smoothOrthoFrameBasis g x
  calc
    divergenceG g V x = ∑ i : Fin (Module.finrank ℝ E),
        (nablaBilinear g B x (e i) (U x) (e i) + B x (LeviCivita g U x (e i)) (e i)) := by
      rw [← divergence_levi_eq, divergence_eq_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact cov_raised_form g v q U x _ _
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        exact nablaBilinear_symm g B (form_symmetric g v q) x _ _ _
      · exact form_contraction g v w q x

end DifferentialGeometry.PDE.RicciFlow
end
