import IndexTheory.Index.SpinCBundleConnection4
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# A smooth unitary connection on the actual determinant line

A smooth partition subordinate to the original spin-c cocycle cover averages
its chart-flat determinant connections. For the actual determinant transition
`δᵢⱼ`, the coefficients are `αᵢ = ∑ₖ ρₖ δᵢₖ⁻¹ dδᵢₖ`. The cocycle identity proves
`αⱼ = αᵢ − δᵢⱼ⁻¹ dδᵢⱼ`, and the circle-valued character proves that each `αᵢ` is
imaginary. No overlap, regularity, or connection conclusion is assumed.

The descended connection acts on the original `C.determinantCore.Fiber`.
Its smoothness is proved in the actual cotangent Hom bundle, and its complex
Leibniz and Hermitian metric laws are proved for differentiable sections.
A finite-dimensional Hausdorff sigma-compact smooth base supplies the chosen
partition; the local laws accept any subordinate smooth partition and need
no boundaryless assumption. No orientation, Chern class, or curvature
normalization is claimed.
-/

namespace IndexTheory.Index.Spin4.DeterminantConnection4.Helpers

noncomputable section
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mvfderiv_clm_comp_apply
    {W Q : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : W →L[ℝ] Q) {f : M → W} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x X = L (mvfderiv I f x X) := by
  have h := (mdifferentiableAt_const (c := L)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h

theorem mvfderiv_complex_mul_apply
    {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (X : TangentSpace I x) :
    mvfderiv I (fun y => f y * g y) x X =
      f x * mvfderiv I g x X + mvfderiv I f x X * g x := by
  let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hLf : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] ℂ) (fun y => L (f y)) x :=
    (hL.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp x hf
  have h := congrArg (fun D => D X) (hLf.mvfderiv_clm_apply hg)
  change mvfderiv I (fun y => f y * g y) x X =
    f x * mvfderiv I g x X + mvfderiv I (fun y => L (f y)) x X (g x) at h
  rw [mvfderiv_clm_comp_apply L hf X] at h
  exact h

theorem circle_star_eq_inv (z : Circle) : star (z : ℂ) = (z : ℂ)⁻¹ := by
  exact z.coe_inv_eq_conj.symm

def circleLogDerivative (f : M → Circle) (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  (f x : ℂ)⁻¹ • mvfderiv I (fun y => (f y : ℂ)) x

theorem circleLogDerivative_imaginary
    {f : M → Circle} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x)
    (X : TangentSpace I x) :
    star (circleLogDerivative (I := I) f x X) = -circleLogDerivative (I := I) f x X := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hstar : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => star (f y : ℂ)) x :=
    (hL.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp x hf
  have hderiv : mvfderiv I (fun y => star (f y : ℂ)) x X =
      star (mvfderiv I (fun y => (f y : ℂ)) x X) :=
    mvfderiv_clm_comp_apply L hf X
  have hprod : (fun y => (f y : ℂ) * star (f y : ℂ)) = (fun _ : M => (1 : ℂ)) := by
    funext y
    simp only [circle_star_eq_inv, mul_inv_cancel₀ (Circle.coe_ne_zero (f y))]
  have h := mvfderiv_complex_mul_apply hf hstar X
  rw [hprod, mvfderiv_const, zero_apply, hderiv] at h
  have hinv : star ((f x : ℂ)⁻¹) = (f x : ℂ) := by
    rw [← circle_star_eq_inv, star_star]
  change star ((f x : ℂ)⁻¹ * mvfderiv I (fun y => (f y : ℂ)) x X) =
    -((f x : ℂ)⁻¹ * mvfderiv I (fun y => (f y : ℂ)) x X)
  rw [star_mul, hinv]
  apply eq_neg_of_add_eq_zero_left
  simpa only [circle_star_eq_inv, mul_comm] using h.symm

theorem circleLogDerivative_mul
    {f g : M → Circle} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (g y : ℂ)) x) :
    circleLogDerivative (I := I) (fun y => f y * g y) x =
      circleLogDerivative (I := I) f x + circleLogDerivative (I := I) g x := by
  ext X
  change ((f x : ℂ) * (g x : ℂ))⁻¹ *
      mvfderiv I (fun y => (f y : ℂ) * (g y : ℂ)) x X =
    (f x : ℂ)⁻¹ * mvfderiv I (fun y => (f y : ℂ)) x X +
      (g x : ℂ)⁻¹ * mvfderiv I (fun y => (g y : ℂ)) x X
  rw [mvfderiv_complex_mul_apply hf hg X]
  field_simp
  ring

end
end IndexTheory.Index.Spin4.DeterminantConnection4.Helpers

namespace IndexTheory.Index.Spin4.DeterminantConnection4.Helpers

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem contMDiffAt_mvfderiv_hom
    {f : M → ℂ} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, mvfderiv I f y⟩ :
        TotalSpace (E →L[ℝ] ℂ)
          (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have h := hf.mfderiv_const (m := ∞) (by simp)
  convert h using 1
  ext y v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    TangentBundle.continuousLinearMapAt_model_space,
    mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

theorem contMDiffAt_complex_smul_cotangent
    {a : M → ℂ} {A : ∀ y, TangentSpace I y →L[ℝ] ℂ} {x₀ : M}
    (ha : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a x₀)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, A y⟩ :
        TotalSpace (E →L[ℝ] ℂ)
          (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, a y • A y⟩ :
        TotalSpace (E →L[ℝ] ℂ)
          (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x₀ := by
  rw [contMDiffAt_hom_bundle] at hA ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  have hmul : ContDiff ℝ ∞ (fun p : ℂ × (E →L[ℝ] ℂ) => p.1 • p.2) :=
    contDiff_fst.smul contDiff_snd
  have h := hmul.contMDiff.contMDiffAt.comp x₀ (ha.prodMk_space hA.2)
  convert h using 1
  ext y v
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

theorem contMDiffAt_mvfderiv_apply
    {f : M → ℂ} {X : ∀ x, TangentSpace I x} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x)
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => mvfderiv I f y (X y)) x := by
  have h := (contMDiffAt_mvfderiv_hom hf).clm_bundle_apply hX
  rw [contMDiffAt_section] at h
  exact h

end
end IndexTheory.Index.Spin4.DeterminantConnection4.Helpers

namespace IndexTheory.Index.Spin4.DeterminantConnection4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- The actual determinant transition, in the original `i → j` convention. -/
def determinantTransition (i j : ι) (x : M) : Circle :=
  spinCDeterminant (C.transition i j x)

/-- The logarithmic derivative of the actual determinant character.
No logarithm or square root is chosen. -/
def logForm (i j : ι) (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  (determinantTransition C i j x : ℂ)⁻¹ •
    mvfderiv I (fun y => (determinantTransition C i j y : ℂ)) x

@[simp] theorem logForm_apply (i j : ι) (x : M) (X : TangentSpace I x) :
    logForm C i j x X = (determinantTransition C i j x : ℂ)⁻¹ *
      mvfderiv I (fun y => (determinantTransition C i j y : ℂ)) x X := rfl

/-- The affine average of chart-flat determinant connections, on the same
cover and original determinant line. -/
def partitionForm (ρ : SmoothPartitionOfUnity ι I M univ) (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] ℂ :=
  ∑ k ∈ ρ.finsupport x, ρ k x • logForm C i k x

theorem partitionForm_apply_finsum (ρ : SmoothPartitionOfUnity ι I M univ)
    (i : ι) (X : ∀ y : M, TangentSpace I y) (x : M) :
    partitionForm C ρ i x (X x) = ∑ᶠ k, ρ k x • logForm C i k x (X x) := by
  simpa only [partitionForm, sum_apply, smul_apply] using
    ρ.sum_finsupport_smul_eq_finsum x (fun k y => logForm C i k y (X y))

theorem partitionForm_eq_finsum (ρ : SmoothPartitionOfUnity ι I M univ)
    (i : ι) (x : M) :
    partitionForm C ρ i x = ∑ᶠ k, ρ k x • logForm C i k x :=
  ρ.sum_finsupport_smul_eq_finsum x (fun k _ => logForm C i k x)

theorem logForm_imaginary (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    star (logForm C i j x X) = -logForm C i j x X := by
  have hδ : MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun y => (determinantTransition C i j y : ℂ)) x :=
    ((C.contMDiffOn_determinant i j).contMDiffAt
      (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt
        (by simp)
  exact Helpers.circleLogDerivative_imaginary hδ X

/-- Differentiation of the actual determinant cocycle on the open triple overlap. -/
theorem logForm_comp (i j k : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j ∩ C.baseSet k) :
    logForm C i k x = logForm C i j x + logForm C j k x := by
  have hδij := ((C.contMDiffOn_determinant i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx.1)).mdifferentiableAt
      (by simp)
  have hδjk := ((C.contMDiffOn_determinant j k).contMDiffAt
    (((C.isOpen_baseSet j).inter (C.isOpen_baseSet k)).mem_nhds ⟨hx.1.2, hx.2⟩)).mdifferentiableAt
      (by simp)
  have heq : (fun y => (determinantTransition C i k y : ℂ)) =ᶠ[𝓝 x]
      (fun y => (determinantTransition C j k y * determinantTransition C i j y : Circle)) := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx.1.1,
      (C.isOpen_baseSet j).mem_nhds hx.1.2, (C.isOpen_baseSet k).mem_nhds hx.2]
      with y hyi hyj hyk
    change (spinCDeterminant (C.transition i k y) : ℂ) =
      (spinCDeterminant (C.transition j k y) * spinCDeterminant (C.transition i j y) : Circle)
    rw [← map_mul, C.transition_comp i j k y ⟨⟨hyi, hyj⟩, hyk⟩]
  have hd : mvfderiv I (fun y => (determinantTransition C i k y : ℂ)) x =
      mvfderiv I (fun y => ((determinantTransition C j k y * determinantTransition C i j y : Circle) : ℂ)) x := by
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  have hl : logForm C i k x = Helpers.circleLogDerivative (I := I)
      (fun y => determinantTransition C j k y * determinantTransition C i j y) x := by
    exact congrArg₂ (fun (z : ℂ) (L : TangentSpace I x →L[ℝ] ℂ) => z⁻¹ • L)
      heq.self_of_nhds hd
  calc
    _ = _ := hl
    _ = Helpers.circleLogDerivative (I := I) (determinantTransition C j k) x +
        Helpers.circleLogDerivative (I := I) (determinantTransition C i j) x :=
      Helpers.circleLogDerivative_mul (f := determinantTransition C j k)
        (g := determinantTransition C i j) hδjk hδij
    _ = _ := add_comm _ _

theorem mem_baseSet_of_mem_finsupport (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) {k : ι} {x : M} (hk : k ∈ ρ.finsupport x) :
    x ∈ C.baseSet k := by
  exact hρ k (subset_closure ((ρ.mem_finsupport x).mp hk))

/-- Averaging unitary chart-flat forms preserves the genuine imaginary condition. -/
theorem partitionForm_imaginary (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    (X : TangentSpace I x) :
    star (partitionForm C ρ i x X) = -partitionForm C ρ i x X := by
  simp only [partitionForm, sum_apply, smul_apply, star_sum, star_smul, star_trivial]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [logForm_imaginary C i k ⟨hx, mem_baseSet_of_mem_finsupport C ρ hρ hk⟩,
    smul_neg]

/-- The affine law has the original determinant character and original sign. -/
theorem partitionForm_overlap (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    partitionForm C ρ j x = partitionForm C ρ i x - logForm C i j x := by
  have hsum : partitionForm C ρ i x = logForm C i j x + partitionForm C ρ j x := by
    unfold partitionForm
    calc
      _ = ∑ k ∈ ρ.finsupport x, ρ k x • (logForm C i j x + logForm C j k x) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [logForm_comp C i j k ⟨hx, mem_baseSet_of_mem_finsupport C ρ hρ hk⟩]
      _ = _ := by
        simp_rw [smul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_smul,
          ρ.sum_finsupport x (mem_univ x), one_smul]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hsum.symm)

variable [IsManifold I ∞ M]

theorem contMDiffAt_logForm_apply (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => logForm C i j y (X y)) x := by
  have hδ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => (determinantTransition C i j y : ℂ)) x :=
    (C.contMDiffOn_determinant i j).contMDiffAt
      (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hc : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => star (determinantTransition C i j y : ℂ)) x :=
    hL.contMDiff.contMDiffAt.comp x hδ
  have hmul : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
    contDiff_fst.mul contDiff_snd
  simpa only [Function.comp_def, logForm_apply, Helpers.circle_star_eq_inv] using
    hmul.contMDiff.contMDiffAt.comp x
      (hc.prodMk_space (Helpers.contMDiffAt_mvfderiv_apply hδ hX))

/-- Only the frame germ on the current chart is used: transitions outside
the overlap are annihilated by the subordinate partition. -/
theorem contMDiffAt_partitionForm_apply (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => partitionForm C ρ i y (X y)) x := by
  simp_rw [partitionForm_apply_finsum]
  exact ρ.contMDiffAt_finsum fun k hk => contMDiffAt_logForm_apply C i k ⟨hx, hρ k hk⟩ hX

theorem contMDiffOn_partitionForm_apply (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i : ι) {U : Set M}
    (hU : IsOpen U) (hUi : U ⊆ C.baseSet i)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) U) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => partitionForm C ρ i y (X y)) U := by
  intro x hx
  exact (contMDiffAt_partitionForm_apply C ρ hρ i (hUi hx)
    (hX.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- The logarithmic derivative is smooth in the actual cotangent Hom bundle. -/
theorem contMDiffAt_logForm (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, logForm C i j y⟩ : TotalSpace (E →L[ℝ] ℂ)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x := by
  have hδ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => (determinantTransition C i j y : ℂ)) x :=
    (C.contMDiffOn_determinant i j).contMDiffAt
      (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hc : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => star (determinantTransition C i j y : ℂ)) x :=
    hL.contMDiff.contMDiffAt.comp x hδ
  simpa only [Helpers.circle_star_eq_inv, logForm] using
    Helpers.contMDiffAt_complex_smul_cotangent hc (Helpers.contMDiffAt_mvfderiv_hom hδ)

/-- Local finiteness glues the constructed one-forms with genuine Hom-bundle regularity. -/
theorem contMDiffAt_partitionForm (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, partitionForm C ρ i y⟩ : TotalSpace (E →L[ℝ] ℂ)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x := by
  simp_rw [partitionForm_eq_finsum]
  apply ContMDiffAt.finsum_section_of_locallyFinite
  · apply ρ.locallyFinite.subset
    intro k y hy
    change ρ k y ≠ 0
    intro hk
    apply hy
    rw [hk]
    exact zero_smul ℝ (logForm C i k y)
  · intro k
    by_cases hk : x ∈ tsupport (ρ k)
    · exact (ρ k).contMDiff.contMDiffAt.smul_section
        (contMDiffAt_logForm C i k ⟨hx, hρ k hk⟩)
    · apply (contMDiff_zeroSection (IB := I) ℝ
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y)).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (ρ k)).isOpen_compl.mem_nhds hk] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy, zeroSection]
      congr 1
      exact zero_smul ℝ (logForm C i k y)

/-- Scalar multiplication by the constructed determinant one-form. -/
def partitionOperatorForm (ρ : SmoothPartitionOfUnity ι I M univ) (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.lsmul ℝ ℂ).comp (partitionForm C ρ i x)

omit [IsManifold I ∞ M] in
set_option backward.isDefEq.respectTransparency false in
theorem partitionOperatorForm_overlap (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    mvfderiv I (C.determinantRealCore.coordChange i j) x X +
      (partitionOperatorForm C ρ j x X).comp (C.determinantRealCore.coordChange i j x) =
      (C.determinantRealCore.coordChange i j x).comp (partitionOperatorForm C ρ i x X) := by
  have hδ := ((C.contMDiffOn_determinant i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
  have htr : C.determinantRealCore.coordChange i j = fun y =>
      ContinuousLinearMap.lsmul ℝ ℂ (spinCDeterminant (C.transition i j y) : ℂ) := by
    funext y
    rfl
  rw [htr, Helpers.mvfderiv_clm_comp_apply _ hδ X]
  apply ContinuousLinearMap.ext
  intro z
  change mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X * z +
    partitionForm C ρ j x X * ((spinCDeterminant (C.transition i j x) : ℂ) * z) =
      (spinCDeterminant (C.transition i j x) : ℂ) * (partitionForm C ρ i x X * z)
  have hα := congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L X)
    (partitionForm_overlap C ρ hρ i j hx)
  change partitionForm C ρ j x X = partitionForm C ρ i x X -
    (spinCDeterminant (C.transition i j x) : ℂ)⁻¹ *
      mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X at hα
  rw [hα]
  have hn : (spinCDeterminant (C.transition i j x) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  field_simp
  ring

private instance determinantRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)

private instance determinantRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

private instance determinantFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)

private instance determinantFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- The actual connection on the determinant line of the original cocycle.
Its affine chart laws are proved from the partition construction. -/
def partitionConnection (ρ : SmoothPartitionOfUnity ι I M univ) :
    CovariantDerivative I ℂ C.determinantCore.Fiber :=
  coreChartCovariantDerivative C.determinantRealCore (partitionOperatorForm C ρ)

omit [IsManifold I ∞ M] in
/-- Every original determinant chart gives the constructed `d + α` expression. -/
theorem partitionConnection_localFormula (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet)
    {s : ∀ x, C.determinantCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    (C.determinantCore.localTriv i ⟨x, partitionConnection C ρ s x X⟩).2 =
      mvfderiv I (coreChartCoordinates C.determinantRealCore i s) x X +
        partitionForm C ρ i x X * coreChartCoordinates C.determinantRealCore i s x :=
  coreChartCovariantDerivative_localFormula C.determinantRealCore (partitionOperatorForm C ρ)
    (partitionOperatorForm_overlap C ρ hρ) hs i hx X

set_option backward.isDefEq.respectTransparency false in
/-- The descended connection takes genuine smooth sections to genuine smooth
cotangent-valued sections on the original determinant bundle. -/
theorem contMDiff_partitionConnection (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet)
    {s : ∀ x, C.determinantCore.Fiber x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, partitionConnection C ρ s y⟩ : TotalSpace (E →L[ℝ] ℂ)
        (fun y => TangentSpace I y →L[ℝ] C.determinantCore.Fiber y))) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let : MemTrivializationAtlas (C.determinantRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (coreChartCoordinates C.determinantRealCore i s) x :=
    ((C.determinantRealCore.localTriv i).contMDiffAt_section_iff hx).mp hs.contMDiffAt
  have hd := Helpers.contMDiffAt_mvfderiv_hom hscoord
  have hα := Helpers.contMDiffAt_complex_smul_cotangent hscoord
    (contMDiffAt_partitionForm C ρ hρ i hx)
  have hsum := hd.add_section hα
  rw [contMDiffAt_hom_bundle] at hsum ⊢
  refine ⟨contMDiffAt_id, hsum.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  ext v
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rw [C.determinantRealCore.trivializationAt_continuousLinearMapAt hy]
  have hf := partitionConnection_localFormula C ρ hρ
    ((hs y).mdifferentiableAt (by simp)) i hy
    ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)
  change (C.determinantCore.localTriv i
    ⟨y, partitionConnection C ρ s y
      ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)⟩).2 = _
  simpa only [Pi.add_apply, add_apply, smul_apply, smul_eq_mul, mul_comm] using hf

/-- Actual bundle-valued smoothness, in the standard connection typeclass. -/
theorem partitionConnection_contMDiff (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) :
    (partitionConnection C ρ).ContMDiffCovariantDerivative ∞ := by
  constructor
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  exact contMDiff_partitionConnection C ρ hρ (by simpa using hs)

/-- The original cocycle cover admits a subordinate smooth partition with
the same index type. Compactness of the original target supplies sigma compactness. -/
theorem exists_subordinate_partition [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] :
    ∃ ρ : SmoothPartitionOfUnity ι I M univ, ρ.IsSubordinate C.baseSet :=
  SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    C.baseSet C.isOpen_baseSet
    (fun x _ => mem_iUnion.mpr ⟨C.indexAt x, C.mem_baseSet_at x⟩)

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- A subordinate partition on the original cocycle cover, whose existence
is supplied by the smooth partition theorem. -/
def chosenPartition : SmoothPartitionOfUnity ι I M univ :=
  Classical.choose (exists_subordinate_partition C)

theorem chosenPartition_subordinate : (chosenPartition C).IsSubordinate C.baseSet :=
  Classical.choose_spec (exists_subordinate_partition C)

/-- Constructed determinant coefficients; no compatible one-forms are input. -/
def determinantForm (i : ι) (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  partitionForm C (chosenPartition C) i x

theorem determinantForm_imaginary (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    (X : TangentSpace I x) :
    star (determinantForm C i x X) = -determinantForm C i x X :=
  partitionForm_imaginary C (chosenPartition C) (chosenPartition_subordinate C) i hx X

/-- Exactly the determinant affine law required by `SpinCConnectionForms4`,
with the full determinant character and no spurious factor one half. -/
theorem determinantForm_overlap (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    determinantForm C j x X = determinantForm C i x X -
      (spinCDeterminant (C.transition i j x) : ℂ)⁻¹ *
        mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X :=
  congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L X)
    (partitionForm_overlap C (chosenPartition C) (chosenPartition_subordinate C) i j hx)

theorem contMDiffAt_determinantForm (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, determinantForm C i y⟩ : TotalSpace (E →L[ℝ] ℂ)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x :=
  contMDiffAt_partitionForm C (chosenPartition C) (chosenPartition_subordinate C) i hx

theorem contMDiffOn_determinantForm_apply (i : ι)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) (C.baseSet i)) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => determinantForm C i y (X y)) (C.baseSet i) :=
  contMDiffOn_partitionForm_apply C (chosenPartition C) (chosenPartition_subordinate C)
    i (C.isOpen_baseSet i) (fun _ h => h) hX

/-- A smooth unitary determinant connection on the same actual cocycle line. -/
def determinantConnection : CovariantDerivative I ℂ C.determinantCore.Fiber :=
  partitionConnection C (chosenPartition C)

instance determinantConnection_contMDiff :
    (determinantConnection C).ContMDiffCovariantDerivative ∞ :=
  partitionConnection_contMDiff C (chosenPartition C) (chosenPartition_subordinate C)

theorem determinantConnection_localFormula
    {s : ∀ x, C.determinantCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    (C.determinantCore.localTriv i ⟨x, determinantConnection C s x X⟩).2 =
      mvfderiv I (coreChartCoordinates C.determinantRealCore i s) x X +
        determinantForm C i x X * coreChartCoordinates C.determinantRealCore i s x :=
  partitionConnection_localFormula C (chosenPartition C) (chosenPartition_subordinate C)
    hs i hx X

end
end IndexTheory.Index.Spin4.DeterminantConnection4

namespace IndexTheory.Index.Spin4.DeterminantConnection4

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- The original determinant fibers carry their standard complex Hermitian metric. -/
instance determinantFiberNormedAddCommGroup (x : M) :
    NormedAddCommGroup (C.determinantCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

instance determinantFiberInnerProductSpace (x : M) :
    InnerProductSpace ℂ (C.determinantCore.Fiber x) :=
  inferInstanceAs (InnerProductSpace ℂ ℂ)

/-- Every original determinant transition preserves the actual Hermitian pairing. -/
theorem determinantCore_coordChange_inner (i j : ι) (x : M) (v w : ℂ) :
    inner ℂ (C.determinantCore.coordChange i j x v)
      (C.determinantCore.coordChange i j x w) = inner ℂ v w := by
  change inner ℂ ((spinCDeterminant (C.transition i j x) : ℂ) • v)
    ((spinCDeterminant (C.transition i j x) : ℂ) • w) = _
  rw [inner_smul_left, inner_smul_right]
  change star (spinCDeterminant (C.transition i j x) : ℂ) *
    ((spinCDeterminant (C.transition i j x) : ℂ) * inner ℂ v w) = _
  rw [Helpers.circle_star_eq_inv, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]

theorem determinantLocalTriv_inner (i : ι) (x : M)
    (v w : C.determinantCore.Fiber x) :
    inner ℂ (C.determinantCore.localTriv i ⟨x, v⟩).2
      (C.determinantCore.localTriv i ⟨x, w⟩).2 = inner ℂ v w :=
  determinantCore_coordChange_inner C (C.indexAt x) i x v w

/-- The actual constructed determinant connection obeys the complex Leibniz rule. -/
theorem partitionConnection_complex_leibniz (ρ : SmoothPartitionOfUnity ι I M Set.univ)
    {s : ∀ x, C.determinantCore.Fiber x} {f : M → ℂ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (X : TangentSpace I x) :
    partitionConnection C ρ (f • s) x X =
      f x • partitionConnection C ρ s x X + mvfderiv I f x X • s x := by
  let Z := C.determinantRealCore
  have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
  have hsmul : coreChartCoordinates Z (Z.indexAt x) (f • s) =
      fun y => f y * coreChartCoordinates Z (Z.indexAt x) s y := by
    funext y
    exact (C.determinantCore.coordChange (C.indexAt y) (C.indexAt x) y).map_smul (f y) (s y)
  have hsel : coreChartCoordinates Z (Z.indexAt x) s x = (show ℂ from s x) :=
    coreChartCoordinates_selected Z s x
  change mvfderiv I (coreChartCoordinates Z (Z.indexAt x) (f • s)) x X +
    partitionForm C ρ (Z.indexAt x) x X * (f x * (show ℂ from s x)) = _
  rw [hsmul, Helpers.mvfderiv_complex_mul_apply hf hs' X, hsel]
  change f x * mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      mvfderiv I f x X * (show ℂ from s x) +
        partitionForm C ρ (Z.indexAt x) x X * (f x * (show ℂ from s x)) =
    f x * (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      partitionForm C ρ (Z.indexAt x) x X * (show ℂ from s x)) +
        mvfderiv I f x X * (show ℂ from s x)
  ring

private theorem mvfderiv_complex_inner_apply
    {s t : M → ℂ} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s x)
    (ht : MDifferentiableAt I 𝓘(ℝ, ℂ) t x) (X : TangentSpace I x) :
    mvfderiv I (fun y => inner ℂ (s y) (t y)) x X =
      inner ℂ (mvfderiv I s x X) (t x) + inner ℂ (s x) (mvfderiv I t x X) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hstar : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => star (s y)) x :=
    (hL.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp x hs
  have hderiv : mvfderiv I (fun y => star (s y)) x X = star (mvfderiv I s x X) :=
    Helpers.mvfderiv_clm_comp_apply L hs X
  change mvfderiv I (fun y => t y * star (s y)) x X =
    t x * star (mvfderiv I s x X) + mvfderiv I t x X * star (s x)
  rw [Helpers.mvfderiv_complex_mul_apply ht hstar X, hderiv]

/-- The descended connection preserves the original determinant line's
Hermitian metric, for actual differentiable bundle sections. -/
theorem partitionConnection_metric (ρ : SmoothPartitionOfUnity ι I M Set.univ)
    (hρ : ρ.IsSubordinate C.baseSet)
    {s t : ∀ x, C.determinantCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, t y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (X : TangentSpace I x) :
    mvfderiv I (fun y => inner ℂ (s y) (t y)) x X =
      inner ℂ (partitionConnection C ρ s x X) (t x) +
        inner ℂ (s x) (partitionConnection C ρ t x X) := by
  let Z := C.determinantRealCore
  have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
  have ht' := mdifferentiableAt_coreChartCoordinates Z ht _ (Z.mem_baseSet_at x)
  have heq : (fun y => inner ℂ (s y) (t y)) = fun y =>
      inner ℂ (coreChartCoordinates Z (Z.indexAt x) s y)
        (coreChartCoordinates Z (Z.indexAt x) t y) :=
    funext fun y => (determinantLocalTriv_inner C (Z.indexAt x) y (s y) (t y)).symm
  have hss : coreChartCoordinates Z (Z.indexAt x) s x = (show ℂ from s x) :=
    coreChartCoordinates_selected Z s x
  have htt : coreChartCoordinates Z (Z.indexAt x) t x = (show ℂ from t x) :=
    coreChartCoordinates_selected Z t x
  rw [heq, mvfderiv_complex_inner_apply hs' ht' X, hss, htt]
  change _ = inner ℂ (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      partitionForm C ρ (Z.indexAt x) x X * (show ℂ from s x)) (show ℂ from t x) +
    inner ℂ (show ℂ from s x)
      (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) t) x X +
        partitionForm C ρ (Z.indexAt x) x X * (show ℂ from t x))
  have ha := partitionForm_imaginary C ρ hρ (Z.indexAt x) (Z.mem_baseSet_at x) X
  change (show ℂ from t x) * star (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X) +
      mvfderiv I (coreChartCoordinates Z (Z.indexAt x) t) x X * star (show ℂ from s x) =
    (show ℂ from t x) * star (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      partitionForm C ρ (Z.indexAt x) x X * (show ℂ from s x)) +
    (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) t) x X +
      partitionForm C ρ (Z.indexAt x) x X * (show ℂ from t x)) * star (show ℂ from s x)
  rw [star_add, star_mul, ha]
  ring

end
end IndexTheory.Index.Spin4.DeterminantConnection4

namespace IndexTheory.Index.Spin4.DeterminantConnection4
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

theorem determinantConnection_complex_leibniz
    {s : ∀ x, C.determinantCore.Fiber x} {f : M → ℂ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (X : TangentSpace I x) :
    determinantConnection C (f • s) x X =
      f x • determinantConnection C s x X + mvfderiv I f x X • s x :=
  partitionConnection_complex_leibniz C (chosenPartition C) hs hf X

/-- The connection produced without input one-forms is unitary on the
original determinant line and its original Hermitian fibers. -/
theorem determinantConnection_metric
    {s t : ∀ x, C.determinantCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, t y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (X : TangentSpace I x) :
    mvfderiv I (fun y => inner ℂ (s y) (t y)) x X =
      inner ℂ (determinantConnection C s x X) (t x) +
        inner ℂ (s x) (determinantConnection C t x X) :=
  partitionConnection_metric C (chosenPartition C) (chosenPartition_subordinate C) hs ht X

end
end IndexTheory.Index.Spin4.DeterminantConnection4
