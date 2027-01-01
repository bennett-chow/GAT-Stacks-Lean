import IndexTheory.Connection.HodgeLaplacianConnectionBridge
import IndexTheory.Geometry.OddSignatureOperator3
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# The pointwise bridge between `Δ₀` and the connection Laplacian

On smooth zero-forms, `Δ₀ f x = -(rawBundleConnLap g ((LeviCivita g).alternating 0) f x)`: the
zero-form heat generator is the bundle connection Laplacian of the degree-zero alternating
Levi-Civita connection with zero potential, the form used by the joint heat-coefficient development.
-/

noncomputable section

namespace IndexTheory


section ZeroFormConnectionBridge
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- One frame term of the degree-zero connection Laplacian is the Levi-Civita covariant
derivative of `d f` evaluated on the frame vector twice. -/
private theorem zeroForm_frame_term (g : SmoothRiemannianMetric I M)
    (f : DifferentialForm I M 0) (x : M) (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun y => (⟨y, X y⟩ : TotalSpace E (TangentSpace I))))
    (v : Fin 0 → TangentSpace I x) :
    ((LeviCivita g).alternating 0 (covApply ((LeviCivita g).alternating 0) X (fun y => f y)) x
        (X x) -
      (LeviCivita g).alternating 0 (fun y => f y) x ((LeviCivita g) X x (X x))) v =
      (LeviCivita g).alternating 1 (fun y => DifferentialForm.exteriorDerivative f y) x (X x)
        ![X x] := by
  have hd (y : M) (u : TangentSpace I y) (w : Fin 0 → TangentSpace I y) :
      (LeviCivita g).alternating 0 (fun z => f z) y u w =
        DifferentialForm.exteriorDerivative f y ![u] := by
    rw [exteriorDerivative_zero_eq_leviCivita g f y u]
    congr 1
    funext i
    exact Fin.elim0 i
  have hfun : (fun y => covApply ((LeviCivita g).alternating 0) X (fun z => f z) y
      (fun i : Fin 0 => (Fin.elim0 i : ∀ z : M, TangentSpace I z) y)) =
      fun y => DifferentialForm.exteriorDerivative f y (fun _ : Fin 1 => X y) := by
    funext y
    rw [covApply_apply, hd]
    congr 1
    funext i
    fin_cases i
    rfl
  have hcov := covApply_mdifferentiableAt (cov := (LeviCivita g).alternating 0) hX
    (f.contMDiff.of_le (by simp)) (x := x)
  have h0 := CovariantDerivative.alternating_apply_of_mdifferentiableAt (LeviCivita g) 0
    (a := covApply ((LeviCivita g).alternating 0) X (fun z => f z))
    (fun i => Fin.elim0 i) hcov (fun i => Fin.elim0 i) (X x)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h0
  have h1 := CovariantDerivative.alternating_apply_of_mdifferentiableAt (LeviCivita g) 1
    (a := fun y => DifferentialForm.exteriorDerivative f y) (fun _ => X)
    (DifferentialForm.exteriorDerivative f).mdifferentiableAt
    (fun _ => hX.mdifferentiableAt (by simp)) (X x)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1
  have hv : v = fun i => (Fin.elim0 i : ∀ z : M, TangentSpace I z) x := funext fun i => Fin.elim0 i
  have e1 : (![X x] : Fin 1 → TangentSpace I x) = fun _ => X x := by
    funext i; fin_cases i; rfl
  rw [ContinuousAlternatingMap.sub_apply, hv, h0, hfun, hd, e1, h1]
  congr 2
  funext i
  fin_cases i
  rfl

/-- **Pointwise bridge for zero-forms.** `Δ₀ f x = -(rawBundleConnLap (LC.alternating 0) f x)`. -/
theorem metricHodgeLaplacianZeroForm_apply_eq_neg_rawBundleConnLap
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (f : DifferentialForm I M 0) (x : M) :
    metricHodgeLaplacianZeroForm g o f x =
      -rawBundleConnLap g ((LeviCivita g).alternating 0) (fun y => f y) x := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  apply ContinuousAlternatingMap.ext
  intro v
  let b := smoothOrthoFrameBasis g x
  have hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    simp only [b, smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_center g x i j
  change metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative f) x v = _
  rw [metricCodifferentialOneForm_apply_orthonormal g o _ x b hON, rawBundleConnLap_def,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [b, smoothOrthoFrameBasis_apply]
  exact (zeroForm_frame_term g f x (smoothOrthoFrame g x i)
    (smoothOrthoFrame_smooth g x i) v).symm

/-- The pointwise zero-form heat operator `rawBundleConnLap` (zero potential) is `−Δ₀`. -/
theorem rawBundleConnLap_zeroForm_eq_neg_metricHodgeLaplacianZeroForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (f : DifferentialForm I M 0) (x : M) :
    rawBundleConnLap g ((LeviCivita g).alternating 0) (fun y => f y) x =
      -(metricHodgeLaplacianZeroForm g o f x) := by
  rw [metricHodgeLaplacianZeroForm_apply_eq_neg_rawBundleConnLap, neg_neg]

end ZeroFormConnectionBridge

end IndexTheory
