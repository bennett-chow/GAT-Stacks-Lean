import IndexTheory.SpinCIndex.ConnectionColumnFrame
import DifferentialGeometry.Bundle.TangentSpace
import IndexTheory.SpinCIndex.RadialGauge
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature of the original connection in an output-column frame

The same covariant derivative, coframe, and chart differential determine every
coefficient. The Cartan identity is proved by applying the original connection
twice to actual constant-frame sections. The Lie-bracket correction is retained.
C1 coefficient regularity follows from the local C2 frame and the original
smooth connection; it is not an independent input to the public identities.

At a radial centre, the actual pulled-back coefficient vanishes. A surjective
chart differential then makes the original coefficient vanish as well, including
its bracket term. Differentiating the radial identity gives the exact one-half
curvature first jet. No curvature equation or desired first jet is assumed.

This local calculus does not construct the radial frame, prove its gauge
identity, or identify the original spinor curvature with finite Clifford
matrices. Those remain separate geometric producers.
-/

noncomputable section
open Bundle DifferentialGeometry Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [ContMDiffVectorBundle ∞ F V I] in
private theorem contMDiffAt_column_coframe_apply
    [IsContMDiffRiemannianBundle I 1 F V]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    {σ : ∀ y, V y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x) :
    ContMDiffAt I 𝓘(ℝ, F) 1 (fun y => q y (σ y)) x := by
  let b := stdOrthonormalBasis ℝ F
  have hs : ContMDiffAt I 𝓘(ℝ, F) 1
      (fun y => ∑ i, inner ℝ ((q y).symm (b i)) (σ y) • b i) x := by
    apply ContMDiffAt.sum
    intro i _
    exact ((hq (b i)).inner_bundle hσ).smul contMDiffAt_const
  apply hs.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  rw [← b.sum_repr (q y (σ y))]
  apply Finset.sum_congr rfl
  intro i _
  rw [b.repr_apply_apply]
  congr 1
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (q y).inner_map_map ((q y).symm (b i)) (σ y)

/-- The actual column coefficient on a C1 tangent field is C1 near the given
point, derived from the C2 inverse-frame germs and the same smooth connection. -/
theorem contMDiffAt_columnConnectionForm_vectorField
    [IsContMDiffRiemannianBundle I 1 F V]
    (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ᶠ y in 𝓝 x, ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y)
    (X : ∀ y, TangentSpace I y)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% X) x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) 1
      (fun y => columnConnectionForm cov q y (X y)) x := by
  apply contMDiffAt_clm_of_pointwise
  intro w
  have hD := hc.contMDiffAt (m := 1) (hq.self_of_nhds w) (by norm_num)
  have hs := contMDiffAt_column_coframe_apply q
    (fun v => (hq.self_of_nhds v).of_le (by norm_num)) (hD.clm_bundle_apply hX)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hq] with y hqy
  exact columnConnectionForm_apply cov q (fun v => (hqy v).of_le (by norm_num)) (X y) w

private theorem column_covariantDerivative_iterated_constFrame
    (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ᶠ y in 𝓝 x, ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y)
    (Y : ∀ y, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x)
    (haY : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F)
      (fun y => columnConnectionForm cov q y (Y y)) x)
    (X : TangentSpace I x) (w : F) :
    q x (cov (fun y => cov (fun z => (q z).symm w) y (Y y)) x X) =
      mvfderiv I (fun y => columnConnectionForm cov q y (Y y)) x X w +
        columnConnectionForm cov q x X (columnConnectionForm cov q x (Y x) w) := by
  have hD := (hc.contMDiffAt (m := 1) (hq.self_of_nhds w) (by norm_num)).mdifferentiableAt
    (by simp)
  have heq : (fun y => q y (cov (fun z => (q z).symm w) y (Y y))) =ᶠ[𝓝 x]
      (fun y => columnConnectionForm cov q y (Y y) w) := by
    filter_upwards [hq] with y hqy
    exact (columnConnectionForm_apply cov q (fun v => (hqy v).of_le (by norm_num))
      (Y y) w).symm
  have heqd : mvfderiv I (fun y => q y (cov (fun z => (q z).symm w) y (Y y))) x =
      mvfderiv I (fun y => columnConnectionForm cov q y (Y y) w) x := heq.mfderiv_eq
  rw [column_covariantDerivative cov q
    (fun v => (hq.self_of_nhds v).of_le (by norm_num)) (hD.clm_bundle_apply hY),
    heqd]
  have hd := congrArg (fun L => L X)
    (haY.mvfderiv_clm_apply (mdifferentiableAt_const (c := w)))
  refine congrArg₂ (· + ·) ?_ (congrArg (columnConnectionForm cov q x X) heq.self_of_nhds)
  simpa only [mvfderiv_const, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hd

/-- Cartan's formula on actual constant-frame sections, for arbitrary C1
vector fields. The geometric Lie-bracket correction occurs on both sides;
no coordinate-frame assumption is hidden in this identity. -/
theorem column_curvature_constFrame
    [IsContMDiffRiemannianBundle I 1 F V]
    (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ᶠ y in 𝓝 x, ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y)
    (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% X) x)
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% Y) x)
    (w : F) :
    q x (cov (fun y => cov (fun z => (q z).symm w) y (Y y)) x (X x) -
      cov (fun y => cov (fun z => (q z).symm w) y (X y)) x (Y x) -
        cov (fun z => (q z).symm w) x (VectorField.mlieBracket I X Y x)) =
      (mvfderiv I (fun y => columnConnectionForm cov q y (Y y)) x (X x) -
        mvfderiv I (fun y => columnConnectionForm cov q y (X y)) x (Y x) +
          columnConnectionForm cov q x (X x) * columnConnectionForm cov q x (Y x) -
          columnConnectionForm cov q x (Y x) * columnConnectionForm cov q x (X x) -
          columnConnectionForm cov q x (VectorField.mlieBracket I X Y x)) w := by
  have haX := (contMDiffAt_columnConnectionForm_vectorField cov q hq X hX).mdifferentiableAt (by simp)
  have haY := (contMDiffAt_columnConnectionForm_vectorField cov q hq Y hY).mdifferentiableAt (by simp)
  rw [map_sub, map_sub,
    column_covariantDerivative_iterated_constFrame cov q hq Y (hY.mdifferentiableAt (by simp)) haY (X x),
    column_covariantDerivative_iterated_constFrame cov q hq X (hX.mdifferentiableAt (by simp)) haX (Y x),
    ← columnConnectionForm_apply cov q
      (fun v => (hq.self_of_nhds v).of_le (by norm_num))
      (VectorField.mlieBracket I X Y x) w]
  simp only [sub_apply, add_apply, mul_apply_eq_comp]
  abel

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Pull back the SAME column connection by the actual differential of the
parameter map. This is the output-column convention `d + a`. -/
def pulledColumnConnectionForm (cov : CovariantDerivative I F V)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) (Φ : D → M) (u : D) : D →L[ℝ] F →L[ℝ] F :=
  ((columnConnectionForm cov q (Φ u)).comp (mfderiv 𝓘(ℝ, D) I Φ u)).comp
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) u).symm.toContinuousLinearMap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem fderiv_pulledColumnConnectionForm_apply
    (cov : CovariantDerivative I F V) (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    {Φ : D → M} {u : D} (v w : D) (X Y : ∀ y, TangentSpace I y)
    (hΦ : MDifferentiableAt 𝓘(ℝ, D) I Φ u)
    (ha : DifferentiableAt ℝ (pulledColumnConnectionForm cov q Φ) u)
    (haY : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F)
      (fun y => columnConnectionForm cov q y (Y y)) (Φ u))
    (hX : mfderiv 𝓘(ℝ, D) I Φ u
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) u).symm v) = X (Φ u))
    (hY : ∀ᶠ z in 𝓝 u, mfderiv 𝓘(ℝ, D) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm w) = Y (Φ z)) :
    fderiv ℝ (pulledColumnConnectionForm cov q Φ) u v w =
      mvfderiv I (fun y => columnConnectionForm cov q y (Y y)) (Φ u) (X (Φ u)) := by
  have heq : (fun z => pulledColumnConnectionForm cov q Φ z w) =ᶠ[𝓝 u]
      (fun z => columnConnectionForm cov q (Φ z) (Y (Φ z))) := by
    filter_upwards [hY] with z hz
    simp only [pulledColumnConnectionForm, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hz]
  have hd := congrArg (fun L : D →L[ℝ] (F →L[ℝ] F) => L v) heq.fderiv_eq
  rw [fderiv_clm_apply ha (differentiableAt_const w)] at hd
  change pulledColumnConnectionForm cov q Φ u (fderiv ℝ (fun _ : D => w) u v) +
    fderiv ℝ (pulledColumnConnectionForm cov q Φ) u v w = _ at hd
  rw [fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, zero_add] at hd
  have hcomp := mvfderiv_comp_apply u haY hΦ
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) u).symm v)
  rw [mvfderiv_model_apply_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply, hX] at hcomp
  exact hd.trans hcomp

/-- The actual curvature commutator in the parameter coordinates. The two
fields must be related to the indicated constant vectors on a neighborhood.
The formula keeps the bracket correction even without a coordinate-frame proof. -/
theorem column_curvature_pullback_constFrame
    [IsContMDiffRiemannianBundle I 1 F V]
    (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {Φ : D → M} {u : D}
    (hq : ∀ᶠ y in 𝓝 (Φ u), ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, (q z).symm ξ⟩ : TotalSpace F V)) y)
    (v w : D) (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% X) (Φ u))
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% Y) (Φ u))
    (hΦ : MDifferentiableAt 𝓘(ℝ, D) I Φ u)
    (ha : DifferentiableAt ℝ (pulledColumnConnectionForm cov q Φ) u)
    (hXΦ : ∀ᶠ z in 𝓝 u, mfderiv 𝓘(ℝ, D) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm v) = X (Φ z))
    (hYΦ : ∀ᶠ z in 𝓝 u, mfderiv 𝓘(ℝ, D) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm w) = Y (Φ z))
    (ξ : F) :
    let a := pulledColumnConnectionForm cov q Φ
    q (Φ u) (cov (fun y => cov (fun z => (q z).symm ξ) y (Y y)) (Φ u) (X (Φ u)) -
      cov (fun y => cov (fun z => (q z).symm ξ) y (X y)) (Φ u) (Y (Φ u)) -
        cov (fun z => (q z).symm ξ) (Φ u) (VectorField.mlieBracket I X Y (Φ u))) =
      (fderiv ℝ a u v w - fderiv ℝ a u w v + a u v * a u w - a u w * a u v -
        columnConnectionForm cov q (Φ u) (VectorField.mlieBracket I X Y (Φ u))) ξ := by
  have haX := (contMDiffAt_columnConnectionForm_vectorField cov q hq X hX).mdifferentiableAt (by simp)
  have haY := (contMDiffAt_columnConnectionForm_vectorField cov q hq Y hY).mdifferentiableAt (by simp)
  dsimp only
  rw [column_curvature_constFrame cov q hq X Y hX hY,
    fderiv_pulledColumnConnectionForm_apply cov q v w X Y hΦ ha haY hXΦ.self_of_nhds hYΦ,
    fderiv_pulledColumnConnectionForm_apply cov q w v Y X hΦ ha haX hYΦ.self_of_nhds hXΦ]
  simp only [pulledColumnConnectionForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hXΦ.self_of_nhds, hYΦ.self_of_nhds]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Surjectivity of the actual chart differential transfers vanishing of its
pulled-back coefficient to the original connection coefficient. -/
theorem columnConnectionForm_zero_of_pullback
    (cov : CovariantDerivative I F V) (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    {Φ : D → M} {u : D}
    (hΦ : Function.Surjective (mfderiv 𝓘(ℝ, D) I Φ u))
    (ha : pulledColumnConnectionForm cov q Φ u = 0) :
    columnConnectionForm cov q (Φ u) = 0 := by
  ext Z ξ
  obtain ⟨v, rfl⟩ := hΦ Z
  have h := congrArg (fun L : D →L[ℝ] F →L[ℝ] F =>
    L (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) u v) ξ) ha
  simpa only [pulledColumnConnectionForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    zero_apply] using h

/-- The first radial jet is one half of the curvature of the SAME original
connection, evaluated on its actual constant-frame sections. Surjectivity of
the chart differential kills the original bracket coefficient at the centre;
no independent commuting-frame or curvature-identification premise is used. -/
theorem radial_columnConnection_first_jet
    [IsContMDiffRiemannianBundle I 1 F V]
    (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {Φ : D → M}
    (hq : ∀ᶠ y in 𝓝 (Φ 0), ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, (q z).symm ξ⟩ : TotalSpace F V)) y)
    (v w : D) (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% X) (Φ 0))
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% Y) (Φ 0))
    (hΦ : MDifferentiableAt 𝓘(ℝ, D) I Φ 0)
    (ha : ContDiffAt ℝ 2 (pulledColumnConnectionForm cov q Φ) 0)
    (hXΦ : ∀ᶠ z in 𝓝 (0 : D), mfderiv 𝓘(ℝ, D) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm v) = X (Φ z))
    (hYΦ : ∀ᶠ z in 𝓝 (0 : D), mfderiv 𝓘(ℝ, D) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm w) = Y (Φ z))
    (hΦsurj : Function.Surjective (mfderiv 𝓘(ℝ, D) I Φ 0))
    (hrad : (fun z => pulledColumnConnectionForm cov q Φ z z) =ᶠ[𝓝 (0 : D)] fun _ => 0)
    (ξ : F) :
    fderiv ℝ (pulledColumnConnectionForm cov q Φ) 0 v w ξ = (1 / 2 : ℝ) •
      q (Φ 0) (cov (fun y => cov (fun z => (q z).symm ξ) y (Y y)) (Φ 0) (X (Φ 0)) -
        cov (fun y => cov (fun z => (q z).symm ξ) y (X y)) (Φ 0) (Y (Φ 0)) -
          cov (fun z => (q z).symm ξ) (Φ 0) (VectorField.mlieBracket I X Y (Φ 0))) := by
  let a := pulledColumnConnectionForm cov q Φ
  have ha0 : a 0 = 0 := radial_oneForm_zero_center (ha.differentiableAt (by norm_num)) hrad
  have hcol0 := columnConnectionForm_zero_of_pullback cov q hΦsurj ha0
  have hc := column_curvature_pullback_constFrame cov q hq v w X Y hX hY hΦ
    (ha.differentiableAt (by norm_num)) hXΦ hYΦ ξ
  change _ = (fderiv ℝ a 0 v w - fderiv ℝ a 0 w v + a 0 v * a 0 w - a 0 w * a 0 v -
    columnConnectionForm cov q (Φ 0) (VectorField.mlieBracket I X Y (Φ 0))) ξ at hc
  simp only [hcol0, zero_apply, sub_zero, ha0, zero_mul, add_zero] at hc
  rw [hc]
  have hs := congrArg (fun L : F →L[ℝ] F => L ξ)
    (radial_oneForm_first_jet_antisymm ha hrad v w)
  simp only [add_apply, zero_apply] at hs
  change fderiv ℝ a 0 v w ξ = (1 / 2 : ℝ) •
    (fderiv ℝ a 0 v w ξ - fderiv ℝ a 0 w v ξ)
  rw [eq_neg_of_add_eq_zero_right hs, sub_neg_eq_add]
  module

end IndexTheory.SpinCIndex
