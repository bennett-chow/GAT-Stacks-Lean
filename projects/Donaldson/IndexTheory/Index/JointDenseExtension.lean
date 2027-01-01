import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linter

/-! Two successive uses of the pinned `LinearMap.extendOfNorm` API.
The smooth domains are only modules: no norm, topology, injectivity, or
completion structure is imposed on either of them. -/
noncomputable section
namespace IndexTheory.Index.JointDenseExtension

variable {S T X Y Z : Type*}
  [AddCommGroup S] [Module ℝ S]
  [AddCommGroup T] [Module ℂ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]

omit [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z] in
private theorem eq_on_dense_complex (f : T →ₗ[ℂ] Y) (hf : DenseRange f)
    (A D : Y →L[ℂ] Z) (h : ∀ t, A (f t) = D (f t)) : A = D := by
  apply ContinuousLinearMap.ext
  intro y
  apply isClosed_property hf (isClosed_eq A.continuous D.continuous)
  exact h

omit [CompleteSpace Z] in
/-- Two dense original images determine the actual mixed-scalar continuous
bilinear map. Neither source module needs a norm or an injective image. -/
theorem eq_of_dense (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y)
    (he : DenseRange e) (hf : DenseRange f)
    (V W : X →L[ℝ] (Y →L[ℂ] Z))
    (h : ∀ s t, V (e s) (f t) = W (e s) (f t)) : V = W := by
  apply ContinuousLinearMap.ext
  intro x
  apply isClosed_property he (isClosed_eq V.continuous W.continuous)
  intro s
  exact eq_on_dense_complex f hf _ _ (h s)

/-- A uniform bound measured through the two literal dense images produces
one unique real-linear coefficient family of complex-linear operators, with
its original smooth law and the same constant in the operator norm. -/
theorem exists_unique_extension (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y)
    (he : DenseRange e) (hf : DenseRange f)
    (B : S →ₗ[ℝ] (T →ₗ[ℂ] Z)) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ s t, ‖B s t‖ ≤ K * ‖e s‖ * ‖f t‖) :
    ∃! V : X →L[ℝ] (Y →L[ℂ] Z),
      (∀ s t, V (e s) (f t) = B s t) ∧ ‖V‖ ≤ K := by
  let A (s : S) : Y →L[ℂ] Z := (B s).extendOfNorm f
  have hA (s : S) (t : T) : A s (f t) = B s t :=
    LinearMap.extendOfNorm_eq hf ⟨K * ‖e s‖, hB s⟩ t
  have hAn (s : S) : ‖A s‖ ≤ K * ‖e s‖ :=
    LinearMap.opNorm_extendOfNorm_le hf (mul_nonneg hK (norm_nonneg _)) (hB s)
  let L : S →ₗ[ℝ] (Y →L[ℂ] Z) :=
    { toFun := A
      map_add' := fun s r => eq_on_dense_complex f hf _ _ (by
        intro t
        simp only [add_apply, hA, map_add, LinearMap.add_apply])
      map_smul' := fun c s => eq_on_dense_complex f hf _ _ (by
        intro t
        simp only [smul_apply, hA, map_smul, LinearMap.smul_apply,
          RingHom.id_apply]) }
  let V := LinearMap.extendOfNorm (F := Y →L[ℂ] Z) (σ₁₂ := RingHom.id ℝ) L e
  have hV (s : S) : V (e s) = L s :=
    LinearMap.extendOfNorm_eq he ⟨K, hAn⟩ s
  have hVs (s : S) (t : T) : V (e s) (f t) = B s t := by
    rw [hV]
    exact hA s t
  refine ⟨V, ⟨hVs, LinearMap.opNorm_extendOfNorm_le he hK hAn⟩, ?_⟩
  intro W hW
  exact eq_of_dense e f he hf W V (fun s t => (hW.1 s t).trans (hVs s t).symm)

omit [CompleteSpace Z] in
/-- A commuting lower-map identity on both original smooth inputs extends
by the two densities. The existing output carrier is retained. -/
theorem lower_map_eq_of_dense
    {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀]
    (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y)
    (he : DenseRange e) (hf : DenseRange f)
    (V : X →L[ℝ] (Y →L[ℂ] Z))
    (W : X →L[ℝ] (Y →L[ℂ] Z₀)) (L : Z →L[ℂ] Z₀)
    (h : ∀ s t, L (V (e s) (f t)) = W (e s) (f t)) :
    ∀ x y, L (V x y) = W x y := by
  have hs (s : S) (y : Y) : L (V (e s) y) = W (e s) y := by
    apply isClosed_property hf (isClosed_eq (L.continuous.comp (V (e s)).continuous) (W (e s)).continuous)
    exact h s
  intro x y
  apply isClosed_property he (isClosed_eq
    (show Continuous (fun x => L (V x y)) by fun_prop)
    (show Continuous (fun x => W x y) by fun_prop))
  exact fun s => hs s y

end IndexTheory.Index.JointDenseExtension
