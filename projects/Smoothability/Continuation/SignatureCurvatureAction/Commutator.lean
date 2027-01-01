import Continuation.SignatureCurvatureAction.Lowering
import Continuation.SignatureCurvatureAction.MetricTensor
import Continuation.SignatureCurvaturePotential.Potential
import Continuation.SignatureScalarCurvature.RicciContraction

/-! The original two-form potential is the contraction of the original curvature action. -/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace IndexTheory

private theorem ricci_kn_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → ι → ℝ) (a : ι → ι → ℝ)
    (ha : ∀ i j, a i j = -a j i) (i j : ι) :
    (1 / 2 : ℝ) * (∑ p, ∑ q,
      (S p i * (if q = j then 1 else 0) + S q j * (if p = i then 1 else 0) -
        S p j * (if q = i then 1 else 0) - S q i * (if p = j then 1 else 0)) * a p q) =
      ∑ p, S p i * a p j + ∑ p, S p j * a i p := by
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp_rw [ha j, ha i]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

private theorem curvature_commutator_contraction {ι : Type*} [Fintype ι]
    (R : ι → ι → ι → ι → ℝ) (a : ι → ι → ℝ)
    (ha : ∀ i j, a i j = -a j i)
    (hfirst : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hpair : ∀ i j k l, R i j k l = R k l i j)
    (hbianchi : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (i j : ι) :
    (∑ k : ι, (-(∑ p : ι, (a p j * R k i k p + a k p * R k i j p)) +
      (∑ p : ι, (a p i * R k j k p + a k p * R k j i p)))) =
      (∑ p, (∑ k, R k i p k) * a p j) +
      (∑ p, (∑ k, R k j p k) * a i p) +
      ∑ k, ∑ p, R k p i j * a k p := by
  have hcross (k p : ι) : -R k i j p + R k j i p = R k p i j := by
    have hb := hbianchi k i j p
    rw [hfirst j k i p, hpair i j k p] at hb
    linarith
  have hterm (k p : ι) :
      -(a p j * R k i k p + a k p * R k i j p) +
        (a p i * R k j k p + a k p * R k j i p) =
      R k i p k * a p j + R k j p k * a i p + R k p i j * a k p := by
    rw [hlast k i k p, hlast k j k p, ha p i, ← hcross k p]
    ring
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k p => R k i p k * a p j),
    Finset.sum_comm (f := fun k p => R k j p k * a i p)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem metricInverseInBasis_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (h : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    MetricInverseInBasis g x b (fun i j => if i = j then 1 else 0) := by
  intro i j
  constructor <;> simp [h]

private theorem metric_curvatureAction_two_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (i j k l : ι) :
    curvatureAction0SAt (metricRm13 g) α.toContinuousMultilinearMap
      (b i) (b j) ![b k, b l] =
      -(∑ p : ι, (α ![b p, b l] * metricRm04At g x ![b i, b j, b k, b p] +
        α ![b k, b p] * metricRm04At g x ![b i, b j, b l, b p])) := by
  have hLower := metricRm04_lowers_metricRm13 g x
  have h := curvatureAction0SAt_eq_rm04 g b (fun p q => if p = q then 1 else 0)
    (metricInverseInBasis_of_orthonormal g b hON) (metricRm13 g)
    (metricRm04 g x) hLower α.toContinuousMultilinearMap (b i) (b j) ![b k, b l]
  have hu0 (v : TangentSpace I x) : Function.update ![b k, b l] 0 v = ![v, b l] := by
    funext a; fin_cases a <;> simp
  have hu1 (v : TangentSpace I x) : Function.update ![b k, b l] 1 v = ![b k, v] := by
    funext a; fin_cases a <;> simp
  have hvec (a b c d : TangentSpace I x) : vec4 a b c d = ![a,b,c,d] := by
    funext z; fin_cases z <;> rfl
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Fin.sum_univ_two, hu0, hu1, Matrix.cons_val_zero, Matrix.cons_val_one,
    metricRm04_apply, hvec, Finset.sum_add_distrib] at h ⊢
  convert h using 1
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem two_form_skew {x : M} (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (u v : TangentSpace I x) : α ![u, v] = -α ![v, u] := by
  have h := α.map_swap (v := ![v, u]) (i := (0 : Fin 2)) (j := 1) (by decide)
  have hv : (![v, u] ∘ Equiv.swap 0 1) = ![u, v] := by
    funext a; fin_cases a <;> rfl
  rw [hv] at h
  exact h

private theorem potential_basis_contraction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (i j : ι) :
    metricTwoFormCurvaturePotential g x α ![b i, b j] =
      (∑ p, metricRicciAt g x ![b p, b i] * α ![b p, b j]) +
      (∑ p, metricRicciAt g x ![b p, b j] * α ![b i, b p]) +
      ∑ p, ∑ q, metricRm04At g x ![b p, b q, b i, b j] * α ![b p, b q] := by
  change curvatureOperatorEndomorphismAt g x
    ⟨metricTwoFormCurvaturePotentialTensor g x,
      metricTwoFormCurvaturePotentialTensor_mem g x⟩ α ![b i, b j] = _
  rw [curvatureOperatorEndomorphismAt_apply_orthonormal g x b hON]
  have hKN := ricci_kn_contraction (fun p q => metricRicciAt g x ![b p, b q])
    (fun p q => α ![b p, b q]) (fun p q => two_form_skew α (b p) (b q)) i j
  have ht (p q : ι) : metricTwoFormCurvaturePotentialTensor g x ![b p, b q, b i, b j] =
      -2 * metricRm04At g x ![b p, b q, b i, b j] -
      (metricRicciAt g x ![b p, b i] * (if q = j then 1 else 0) +
       metricRicciAt g x ![b q, b j] * (if p = i then 1 else 0) -
       metricRicciAt g x ![b p, b j] * (if q = i then 1 else 0) -
       metricRicciAt g x ![b q, b i] * (if p = j then 1 else 0)) := by
    change -2 * metricRm04 g x ![b p, b q, b i, b j] -
      kulkarniNomizuField (metricRicci g) (metricTensorField g) x ![b p, b q, b i, b j] = _
    simp only [kulkarniNomizuField_apply, metricTensorField_apply, metricRm04_apply,
      metricRicci_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hON]
  rw [← hKN]
  simp_rw [ht]
  generalize (fun p q => metricRm04At g x ![b p, b q, b i, b j]) = R
  generalize (fun p q => metricRicciAt g x ![b p, b q]) = S at *
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at *
  ring

/-- The actual two-form curvature potential is the contraction of the
curvature action appearing in the covariant-derivative commutator. -/
theorem metricTwoFormCurvaturePotential_apply_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (i j : ι) :
    metricTwoFormCurvaturePotential g x α ![b i, b j] =
      ∑ k, (curvatureAction0SAt (metricRm13 g) α.toContinuousMultilinearMap
        (b k) (b i) ![b k, b j] -
        curvatureAction0SAt (metricRm13 g) α.toContinuousMultilinearMap
        (b k) (b j) ![b k, b i]) := by
  let R := fun a b' c d : ι => metricRm04At g x ![b a, b b', b c, b d]
  have hvec (a b' c d : TangentSpace I x) : vec4 a b' c d = ![a,b',c,d] := by
    funext z; fin_cases z <;> rfl
  have hForm := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04_mem_algebraicCurvatureTensorSubmodule g x)
  have hfirst (a b' c d : ι) : R a b' c d = -R b' a c d := by
    simpa only [R, tensor04StandardAt, metricRm04_apply, hvec] using
      hForm.anti_first (b a) (b b') (b c) (b d)
  have hlast (a b' c d : ι) : R a b' c d = -R a b' d c := by
    simpa only [R, tensor04StandardAt, metricRm04_apply, hvec] using
      hForm.anti_last (b a) (b b') (b c) (b d)
  have hpair (a b' c d : ι) : R a b' c d = R c d a b' := by
    simpa only [R, tensor04StandardAt, metricRm04_apply, hvec] using
      hForm.pair_swap (b a) (b b') (b c) (b d)
  have hbianchi (a b' c d : ι) : R a b' c d + R b' c a d + R c a b' d = 0 := by
    simpa only [R, tensor04StandardAt, metricRm04_apply, hvec] using
      hForm.bianchi (b a) (b b') (b c) (b d)
  have hvec2 (u v : TangentSpace I x) : vec2 u v = ![u,v] := by
    funext z; fin_cases z <;> rfl
  have hRic (p q : ι) : metricRicciAt g x ![b p, b q] = ∑ k, R k p q k := by
    simpa only [R, hvec2, hvec] using
      metricRicciAt_eq_sum_orthonormalBasis g x b hON (b p) (b q)
  have hsymm (p q : ι) : metricRicciAt g x ![b p, b q] = metricRicciAt g x ![b q, b p] :=
    by simpa only [hvec2] using metricRicciAt_symm g x (b p) (b q)
  have h := curvature_commutator_contraction R (fun p q => α ![b p, b q])
    (fun p q => two_form_skew α (b p) (b q)) hfirst hlast hpair hbianchi i j
  rw [potential_basis_contraction g x b hON]
  simp_rw [metric_curvatureAction_two_basis g x b hON α]
  rw [show (∑ p, metricRicciAt g x ![b p, b i] * α ![b p, b j]) =
      ∑ p, (∑ k, R k i p k) * α ![b p, b j] by simp_rw [hsymm _ i, hRic],
    show (∑ p, metricRicciAt g x ![b p, b j] * α ![b i, b p]) =
      ∑ p, (∑ k, R k j p k) * α ![b i, b p] by simp_rw [hsymm _ j, hRic]]
  simpa only [R, sub_neg_eq_add] using h.symm

end IndexTheory
