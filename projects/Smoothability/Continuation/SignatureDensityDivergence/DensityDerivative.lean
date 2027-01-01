import Smoothability.LinearAlgebra.MatrixDensityDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-! Chart density derivative for any smooth Riemannian metric, in its actual tangent frame. -/
noncomputable section
open Bundle TauCeti TauCeti.Manifold Riemannian.Tensor Filter Set
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Operator
namespace TauCeti
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ F (TangentSpace I : M → Type _)]

local notation "∇" => CovariantDerivative.leviCivitaConnection I M

/-- The original chart density differentiates by the trace of the actual
metric connection in the same chart frame. No compatibility is supplied as an input. -/
theorem mvfderiv_chartVolumeDensity (a x : M)
    (hx : x ∈ (trivializationAt F (TangentSpace I) a).baseSet) (v : TangentSpace I x) :
    let e := trivializationAt F (TangentSpace I) a
    let b := Module.finBasis ℝ F
    mvfderiv I (chartVolumeDensity (I := I) a) x v =
      chartVolumeDensity (I := I) a x *
        ∑ j, e.localFrameCoeff I b j x ((∇) (e.localFrame b j) x v) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt F (TangentSpace I) a
  let b := Module.finBasis ℝ F
  let E := e.localFrame b
  let _ : TopologicalSpace (Matrix (Fin (Module.finrank ℝ F))
      (Fin (Module.finrank ℝ F)) ℝ) :=
    (Matrix.linftyOpNormedAddCommGroup (m := Fin (Module.finrank ℝ F))
      (n := Fin (Module.finrank ℝ F)) (α := ℝ)).toUniformSpace.toTopologicalSpace
  let G := chartGramMatrix (I := I) a
  let A : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
    fun k j => e.localFrameCoeff I b k x ((∇) (E j) x v)
  have hframe (j) : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (E j y)) x := by
    have h := (contMDiffOn_chartLocalFrame (I := I) (n := ∞) a j).contMDiffAt
      (e.open_baseSet.mem_nhds hx)
    rw [chartLocalFrame_def] at h
    exact h.mdifferentiableAt (by simp)
  have hentry (i j) : MDifferentiableAt I 𝓘(ℝ) (fun y => G y i j) x :=
    ((contMDiffOn_chartGramMatrix_entry (I := I) (n := ∞) a i j).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin (Module.finrank ℝ F))
      (Fin (Module.finrank ℝ F)) ℝ) G x := by
    have hfun : G = fun y => ∑ i, ∑ j, (G y i j) • Matrix.single i j (1 : ℝ) := by
      funext y
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        mul_ite, mul_one,
        mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hfun]
    have hsum := MDifferentiableAt.sum (t := Finset.univ) (fun i _ =>
      MDifferentiableAt.sum (t := Finset.univ) (fun j _ =>
        (hentry i j).smul (mdifferentiableAt_const (c := Matrix.single i j (1 : ℝ)))))
    convert hsum using 1
    ext y i j
    simp only [Finset.sum_apply]
    rfl
  have hcompat : mvfderiv I G x v = A.transpose * G x + G x * A := by
    ext i j
    let K : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
    have hd := mvfderiv_comp_apply_of_differentiableAt K.differentiableAt hG v
    rw [K.hasFDerivAt.fderiv] at hd
    change mvfderiv I (fun y => G y i j) x v = (mvfderiv I G x v) i j at hd
    rw [← hd]
    have heq : (fun y => G y i j) = fun y => inner ℝ (E i y) (E j y) := by
      funext y
      have h := chartGramMatrix_apply (I := I) a y i j
      rw [chartLocalFrame_def] at h
      exact h
    rw [heq]
    have hm := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend F v) (hframe i) (hframe j)
    simp only [FiberBundle.extend_apply_self] at hm
    rw [hm]
    have hi := congrArg (fun w => inner ℝ w (E j x))
      (e.eq_sum_localFrameCoeff_smul (I := I) (b := b)
        (s := fun y => (∇) (E i) y (FiberBundle.extend F v y)) hx)
    have hj := congrArg (fun w => inner ℝ (E i x) w)
      (e.eq_sum_localFrameCoeff_smul (I := I) (b := b)
        (s := fun y => (∇) (E j) y (FiberBundle.extend F v y)) hx)
    simp only [FiberBundle.extend_apply_self, sum_inner, inner_sum,
      real_inner_smul_left, inner_smul_right] at hi hj
    have hg (k l) : G x k l = inner ℝ (E k x) (E l x) := by
      have h := chartGramMatrix_apply (I := I) a x k l
      rw [chartLocalFrame_def] at h
      exact h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, hg]
    rw [hi]
    congr 1
    rw [hj]
    apply Finset.sum_congr rfl
    intro k _
    change A k j * inner ℝ (E i x) (E k x) =
      inner ℝ (E i x) (E k x) * A k j
    ring
  have hpos := chartGramMatrix_det_pos (I := I) a hx
  have hunit : IsUnit (G x).det := isUnit_iff_ne_zero.mpr hpos.ne'
  have ht : Matrix.trace ((G x)⁻¹ * mvfderiv I G x v) = 2 * Matrix.trace A := by
    rw [hcompat, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc (G x)⁻¹ A.transpose (G x),
      Matrix.trace_mul_cycle (G x)⁻¹ A.transpose (G x), Matrix.mul_nonsing_inv (G x) hunit,
      Matrix.one_mul, Matrix.trace_transpose, ← Matrix.mul_assoc (G x)⁻¹ (G x) A,
      Matrix.nonsing_inv_mul (G x) hunit, Matrix.one_mul]
    ring
  have hs := ((Matrix.differentiable_det (n := Fin (Module.finrank ℝ F))
    (𝕜 := ℝ) (G x)).hasFDerivAt.sqrt hpos.ne').differentiableAt
  have hd := mvfderiv_comp_apply_of_differentiableAt hs hG v
  have hfun : (fun y => Real.sqrt (G y).det) = chartVolumeDensity (I := I) a := by
    funext y
    exact (chartVolumeDensity_def a y).symm
  change mvfderiv I (fun y => Real.sqrt (G y).det) x v = _ at hd
  rw [hfun] at hd
  have hJac := Smoothability.MatrixDensity.fderiv_sqrt_det_apply (G x) (mvfderiv I G x v) hpos
  refine hd.trans (hJac.trans ?_)
  rw [ht]
  change (Real.sqrt (G x).det / 2) * (2 * Matrix.trace A) =
    chartVolumeDensity (I := I) a x * ∑ j, A j j
  rw [chartVolumeDensity_def, Matrix.trace]
  change (Real.sqrt (G x).det / 2) * (2 * ∑ j, A j j) =
    Real.sqrt (G x).det * ∑ j, A j j
  ring

end TauCeti
