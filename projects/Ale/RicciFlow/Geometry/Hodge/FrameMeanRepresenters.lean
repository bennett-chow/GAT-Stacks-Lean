/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.CovectorWedge
import RicciFlow.Geometry.Hodge.FrameL2Coefficients
import RicciFlow.Geometry.Hodge.FrameClifford
/-!
# Smooth representatives of actual coefficient integrals

Metric-coframe wedges give explicit smooth representatives of every ordered
coefficient evaluation. Their normalized metric pairing is evaluation itself;
the only remaining factor is `1/sqrt(k!)` in the coefficient-integral API.
Their coefficients in an orthonormal frame are constant Kronecker determinants,
and their induced covariant derivatives vanish when that frame is parallel.

The resulting finite synthesis map realizes the actual L2 adjoint of the
coefficient-integral map. The proof preserves the original arbitrary normed
model, covers degree zero and degrees above dimension, and does not assert
surjectivity of the integral map onto unrestricted coefficient arrays.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*}
private def metricCovector (g : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, (fun x : M => TangentSpace I x →L[ℝ] ℝ)⟯ where
  toFun x := g.inner x (Y x)
  contMDiff_toFun := g.contMDiff.clm_bundle_apply Y.contMDiff_toFun

/-- The smooth metric-coframe wedge representing an ordered evaluation. -/
def coefficientRepresenter (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (k : ℕ) → (Fin k → ι) → DifferentialForm I M k
  | 0, _ => zeroFormLinearEquiv.symm (1 : C^∞⟮I, M; ℝ⟯)
  | k + 1, v => covectorWedgeForm (metricCovector g (X (v 0)))
      (coefficientRepresenter g X k (fun i => v i.succ))

omit [FiniteDimensional ℝ E] in
/-- Exact determinant formula on arbitrary tangent arguments, in every degree. -/
theorem coefficientRepresenter_apply (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (k : ℕ) (v : Fin k → ι) (x : M) (w : Fin k → TangentSpace I x) :
    coefficientRepresenter g X k v x w =
      Matrix.det (Matrix.of fun r c => g.inner x (X (v r) x) (w c)) := by
  induction k with
  | zero =>
    have he := congrArg (fun f : C^∞⟮I, M; ℝ⟯ => f x)
      (zeroFormLinearEquiv.apply_symm_apply (1 : C^∞⟮I, M; ℝ⟯))
    change (zeroFormLinearEquiv.symm (1 : C^∞⟮I, M; ℝ⟯) x) 0 = 1 at he
    rw [Matrix.det_isEmpty]
    change (zeroFormLinearEquiv.symm (1 : C^∞⟮I, M; ℝ⟯) x) w = 1
    convert he using 2
  | succ k ih =>
    change ContinuousAlternatingMap.uncurryFin
      ((g.inner x (X (v 0) x)).smulRight
        (coefficientRepresenter g X k (fun i => v i.succ) x)) w = _
    rw [ContinuousAlternatingMap.uncurryFin_apply, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, ih, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [mul_assoc]
    rfl

variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
/-- Normalized pairing with this smooth form is actual ordered evaluation. -/
theorem normalizedMetric_inner_coefficientRepresenter [Finite ι] (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (k : ℕ) (v : Fin k → ι) (x : M) (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedMetric g k).inner x (coefficientRepresenter g X k v x) a =
      a (fun i => X (v i) x) := by
  let := Fintype.ofFinite ι
  induction k with
  | zero =>
    rw [normalizedMetric_inner_zero]
    have he := congrArg (fun f : C^∞⟮I, M; ℝ⟯ => f x)
      (zeroFormLinearEquiv.apply_symm_apply (1 : C^∞⟮I, M; ℝ⟯))
    change (zeroFormLinearEquiv.symm (1 : C^∞⟮I, M; ℝ⟯) x) 0 = 1 at he
    change (zeroFormLinearEquiv.symm (1 : C^∞⟮I, M; ℝ⟯) x) 0 * a 0 = _
    rw [he, one_mul]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
    have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
    have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
      simpa only [hb] using horth x
    change (normalizedMetric g (k + 1)).inner x
      (ContinuousAlternatingMap.covectorWedge (g.inner x (X (v 0) x))
        (coefficientRepresenter g X k (fun i => v i.succ) x)) a = _
    rw [← hb (v 0), normalizedMetric_inner_covectorWedge_frame g k x b hbo,
      hb, ih]
    change a (Fin.cons (X (v 0) x) (fun i => X (v i.succ) x)) = _
    congr 1
    ext i
    cases i using Fin.cases <;> rfl

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- The actual frame coefficients are constant Kronecker determinants. -/
theorem formCoefficient_coefficientRepresenter (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (k : ℕ) (v w : Fin k → ι) :
    formCoefficient X (coefficientRepresenter g X k v) w =
      ContMDiffMap.const (Matrix.det
        (Matrix.of fun r c : Fin k => if v r = w c then 1 else 0)) := by
  ext x
  simp only [formCoefficient_apply, coefficientRepresenter_apply, horth]
  rfl

omit [Fintype ι] in
/-- The actual induced alternating connection annihilates each coefficient representer. -/
theorem alternating_coefficientRepresenter_eq_zero [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (k : ℕ) (v : Fin k → ι) (x : M) :
    D.alternating k (coefficientRepresenter g X k v) x = 0 := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hz : (D.alternating k (coefficientRepresenter g X k v) x).toLinearMap = 0 := by
    apply b.ext
    intro i
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    change D.alternating k (coefficientRepresenter g X k v) x (b i)
      (fun j => b (w j)) = 0
    simp only [hb]
    rw [alternating_apply_eq_derivative_coefficient D X hD,
      formCoefficient_coefficientRepresenter g X horth]
    change mfderiv I 𝓘(ℝ)
      (fun _ : M => Matrix.det (Matrix.of fun r c : Fin k => if v r = w c then 1 else 0))
      x (X i x) = 0
    rw [mfderiv_const]
    rfl
  ext y w
  exact congrArg (fun a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ => a w)
    (LinearMap.congr_fun hz y)

end DifferentialGeometry.Geometry.Hodge.Frame
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The actual L2 pairing represents the unscaled coefficient integral. -/
theorem l2Pairing_coefficientRepresenter [Finite ι] (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (v : Fin k → ι) (α : DifferentialForm I M k) :
    l2Pairing g k (coefficientRepresenter g X k v) α =
      integralSmooth g (formCoefficient X α v) := by
  rw [l2Pairing_apply, integralSmooth_apply]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    normalizedMetric_inner_coefficientRepresenter g X hframe horth k v x (α x)

/-- Exact L2 representer for each normalized coefficient integral, including its scaling. -/
theorem coefficientIntegralsL2_eq_inner (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (u : FormL2 g k) (v : Fin k → ι) :
    coefficientIntegralsL2 g X hframe horth k u v =
      ⟪toFormL2 g k ((Real.sqrt (k.factorial : ℝ))⁻¹ • coefficientRepresenter g X k v), u⟫_ℝ := by
  refine (toFormL2_denseRange g k).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  rw [coefficientIntegralsL2_apply_smooth, map_smul, real_inner_smul_left,
    toFormL2_inner, l2Pairing_coefficientRepresenter g X hframe horth]

/-- Smooth synthesis of the normalized coefficient-integral representers. -/
def meanRepresenter (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    PiLp 2 (fun _ : Fin k → ι => ℝ) →ₗ[ℝ] DifferentialForm I M k :=
  ∑ v, (PiLp.proj 2 (fun _ : Fin k → ι => ℝ) v).toLinearMap.smulRight
    ((Real.sqrt (k.factorial : ℝ))⁻¹ • coefficientRepresenter g X k v)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [DecidableEq ι] in
/-- The synthesis map is the explicit finite sum of smooth metric-coframe wedges. -/
theorem meanRepresenter_apply (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ)
    (a : PiLp 2 (fun _ : Fin k → ι => ℝ)) :
    meanRepresenter g X k a = ∑ v, a v •
      ((Real.sqrt (k.factorial : ℝ))⁻¹ • coefficientRepresenter g X k v) := by
  simp only [meanRepresenter, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rfl

/-- The smooth synthesis realizes the Hilbert adjoint pairing on every L2 value. -/
theorem inner_meanRepresenter (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (a : PiLp 2 (fun _ : Fin k → ι => ℝ)) (u : FormL2 g k) :
    ⟪toFormL2 g k (meanRepresenter g X k a), u⟫_ℝ =
      ⟪a, coefficientIntegralsL2 g X hframe horth k u⟫_ℝ := by
  rw [meanRepresenter_apply, _root_.map_sum, sum_inner]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, coefficientIntegralsL2_eq_inner g X hframe horth,
    map_smul, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The actual Hilbert adjoint has smooth image, given by the explicit synthesis map. -/
theorem coefficientIntegralsL2_adjoint (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (a : PiLp 2 (fun _ : Fin k → ι => ℝ)) :
    (coefficientIntegralsL2 g X hframe horth k).adjoint a =
      toFormL2 g k (meanRepresenter g X k a) := by
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, inner_meanRepresenter]
omit [CompactSpace M] in
/-- Every smooth synthesized mean correction is parallel for the frame connection. -/
theorem alternating_meanRepresenter_eq_zero
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (k : ℕ)
    (a : PiLp 2 (fun _ : Fin k → ι => ℝ)) (x : M) :
    D.alternating k (meanRepresenter g X k a) x = 0 := by
  let A : DifferentialForm I M k →ₗ[ℝ]
      TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
    { toFun α := D.alternating k α x
      map_add' α β := (D.alternating k).isCovariantDerivativeOnUniv.add
        α.mdifferentiableAt β.mdifferentiableAt (Set.mem_univ x)
      map_smul' c α := (D.alternating k).isCovariantDerivativeOnUniv.smul_const
        c α.mdifferentiableAt (Set.mem_univ x) }
  change A (meanRepresenter g X k a) = 0
  rw [meanRepresenter_apply, map_sum]
  apply Finset.sum_eq_zero
  intro v _
  rw [map_smul, map_smul]
  change a v • (Real.sqrt (k.factorial : ℝ))⁻¹ •
    D.alternating k (coefficientRepresenter g X k v) x = 0
  rw [alternating_coefficientRepresenter_eq_zero g D X hframe horth hD]
  ext y w
  change a v * ((Real.sqrt (k.factorial : ℝ))⁻¹ * 0) = 0
  ring

end DifferentialGeometry.Geometry.Hodge.Frame
