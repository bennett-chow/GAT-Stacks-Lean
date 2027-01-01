import IndexTheory.Geometry.SignatureCurvatureDensity4
import IndexTheory.Integration.MetricVolumeForm
import DifferentialGeometry.Geometry.Curvature.MetricPairing

/-! # The Chern–Weil first Pontryagin form in dimension four

`pontryaginFormAt g x` is `-(1/(8π²)) tr(Ω ∧ Ω)` at `x`, built from the actual
Levi-Civita curvature endomorphisms `R(u,w)` of the tangent space. It uses
neither an orientation nor a frame. In a positive orthonormal basis it equals
three times the signature density times the metric volume form.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4

/-! ### Finite algebra -/

private theorem continuous_multilinear_of_finiteDimensional
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    (f : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) : Continuous f := by
  let b := Module.finBasis ℝ E
  have hf : ⇑f = fun v => ∑ r : Fin 4 → Fin (Module.finrank ℝ E),
      (∏ i, b.coord (r i) (v i)) * f (fun i => b (r i)) := by
    funext v
    have hv : v = fun i => ∑ j, b.coord j (v i) • b j := by
      funext i
      simp only [Module.Basis.coord_apply]
      exact (b.sum_repr (v i)).symm
    conv_lhs => rw [hv]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rw [hf]
  refine continuous_finsetSum _ fun r _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ => ?_
  exact (b.coord (r i)).continuous_of_finiteDimensional.comp (continuous_apply i)

private theorem sum_perm_fin_succ {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, f σ = ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (p, e)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv Equiv.Perm.decomposeFin.symm _ _ (fun _ => rfl)).symm

private theorem sum_perm_four (f : Equiv.Perm (Fin 4) → ℝ) :
    ∑ σ, f σ = ∑ p : Fin 4, ∑ e : Equiv.Perm (Fin 3),
      f (Equiv.Perm.decomposeFin.symm (p, e)) :=
  sum_perm_fin_succ f

private theorem sum_perm_three (f : Equiv.Perm (Fin 3) → ℝ) :
    ∑ σ, f σ = ∑ p : Fin 3, ∑ e : Equiv.Perm (Fin 2),
      f (Equiv.Perm.decomposeFin.symm (p, e)) :=
  sum_perm_fin_succ f

private theorem sum_perm_two (f : Equiv.Perm (Fin 2) → ℝ) :
    ∑ σ, f σ = ∑ p : Fin 2, f (Equiv.swap 0 p) := by
  rw [sum_perm_fin_succ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_unique, Equiv.Perm.default_eq, Equiv.Perm.decomposeFin_symm_of_one]

private theorem decomposeFin_symm_apply_two_four (e : Equiv.Perm (Fin 3)) (p : Fin 4) :
    Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 1

private theorem decomposeFin_symm_apply_three_four (e : Equiv.Perm (Fin 3)) (p : Fin 4) :
    Equiv.Perm.decomposeFin.symm (p, e) 3 = Equiv.swap 0 p (e 2).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 2

private theorem decomposeFin_symm_apply_two_three (e : Equiv.Perm (Fin 2)) (p : Fin 3) :
    Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 1

/-- The full antisymmetrization of a pair-antisymmetric, pair-symmetric
four-index function collapses to the three pairings, each counted eight times. -/
private theorem alt_sum_four (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b c d, F b a c d = -F a b c d) (h2 : ∀ a b c d, F c d a b = F a b c d) :
    ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * F (σ 0) (σ 1) (σ 2) (σ 3) =
      8 * (F 0 1 2 3 - F 0 2 1 3 + F 0 3 1 2) := by
  simp only [sum_perm_four, sum_perm_three, sum_perm_two, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one,
    decomposeFin_symm_apply_two_four, decomposeFin_symm_apply_three_four,
    decomposeFin_symm_apply_two_three]
  simp [Equiv.swap_apply_def, Equiv.Perm.sign_swap']
  linarith [h1 0 1 2 3, h2 0 1 2 3, h1 0 1 3 2, h2 0 1 3 2, h1 0 2 1 3, h2 0 2 1 3,
    h1 0 2 3 1, h2 0 2 3 1, h1 0 3 1 2, h2 0 3 1 2, h1 0 3 2 1, h2 0 3 2 1,
    h1 1 0 2 3, h2 1 0 2 3, h1 1 0 3 2, h2 1 0 3 2, h1 1 2 0 3, h2 1 2 0 3,
    h1 1 2 3 0, h2 1 2 3 0, h1 1 3 0 2, h2 1 3 0 2, h1 1 3 2 0, h2 1 3 2 0,
    h1 2 0 1 3, h2 2 0 1 3, h1 2 0 3 1, h2 2 0 3 1, h1 2 1 0 3, h2 2 1 0 3,
    h1 2 1 3 0, h2 2 1 3 0, h1 2 3 0 1, h2 2 3 0 1, h1 2 3 1 0, h2 2 3 1 0,
    h1 3 0 1 2, h2 3 0 1 2, h1 3 0 2 1, h2 3 0 2 1, h1 3 1 0 2, h2 3 1 0 2,
    h1 3 1 2 0, h2 3 1 2 0, h1 3 2 0 1, h2 3 2 0 1, h1 3 2 1 0, h2 3 2 1 0]

/-- `tr(R(e_k,e_l) R(e_m,e_n))` written through the curvature tensor coordinates. -/
private def pairTrace (c : Coefficients) (k l m n : Fin 4) : ℝ :=
  -∑ i : Fin 4, ∑ j : Fin 4, tensor c i j k l * tensor c i j m n

private theorem pairTrace_swap_first (c : Coefficients) (a b k l : Fin 4) :
    pairTrace c b a k l = -pairTrace c a b k l := by
  have h : ∀ i j : Fin 4, tensor c i j b a * tensor c i j k l =
      -(tensor c i j a b * tensor c i j k l) := fun i j => by
    rw [tensor_skew_last c i j b a, neg_mul]
  simp only [pairTrace, h, Finset.sum_neg_distrib]

private theorem pairTrace_swap_pairs (c : Coefficients) (k l m n : Fin 4) :
    pairTrace c k l m n = pairTrace c m n k l := by
  unfold pairTrace
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem pairTrace_combination (c : Coefficients) :
    pairTrace c 0 1 2 3 - pairTrace c 0 2 1 3 + pairTrace c 0 3 1 2 =
      -Matrix.trace (hodgeStarMatrix * (matrix c * matrix c)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp [pairTrace, tensor, twoFormValue, Fin.sum_univ_succ, hodgeStarMatrix, matrix]
  ring

/-! ### The pointwise form -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The four-linear map `v ↦ tr(R(v₀,v₁) ∘ R(v₂,v₃))` of the Levi-Civita curvature. -/
private def pontryaginTraceMultilinear (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) : MultilinearMap ℝ (fun _ : Fin 4 => TangentSpace 𝓘(ℝ, Euclidean4) x) ℝ where
  toFun v := LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
    ((riemannOp (LeviCivita g) x (v 0) (v 1)).toLinearMap.comp
      (riemannOp (LeviCivita g) x (v 2) (v 3)).toLinearMap)
  map_update_add' v i a b := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp [LinearMap.add_comp, LinearMap.comp_add]
  map_update_smul' v i r a := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp [LinearMap.smul_comp, LinearMap.comp_smul]

private def pontryaginTraceMap (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace 𝓘(ℝ, Euclidean4) x) ℝ where
  toMultilinearMap := pontryaginTraceMultilinear g x
  cont := by
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      inferInstanceAs (FiniteDimensional ℝ Euclidean4)
    exact continuous_multilinear_of_finiteDimensional _

/-- The Chern–Weil first Pontryagin form `-(1/(8π²)) tr(Ω ∧ Ω)` at `x`, with
`(α ∧ β)(v₀,…,v₃) = (1/(2!2!)) Σ_σ sgn σ α(v_σ0,v_σ1) β(v_σ2,v_σ3)` and `Ω` the
actual curvature of the Levi-Civita connection on the tangent bundle. -/
def pontryaginFormAt (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ :=
  (-(1 / (8 * Real.pi ^ 2)) * (1 / 4)) •
    ContinuousMultilinearMap.alternatization (pontryaginTraceMap g x)

/-- The permutation-sum formula for the Pontryagin form. -/
theorem pontryaginFormAt_apply (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (v : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) :
    pontryaginFormAt g x v = -(1 / (8 * Real.pi ^ 2)) * (1 / 4) *
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
          ((riemannOp (LeviCivita g) x (v (σ 0)) (v (σ 1))).toLinearMap.comp
            (riemannOp (LeviCivita g) x (v (σ 2)) (v (σ 3))).toLinearMap) := by
  rw [pontryaginFormAt, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

private theorem riemannOp_toLinearMap_swap (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) (u w : TangentSpace 𝓘(ℝ, Euclidean4) x) :
    (riemannOp (LeviCivita g) x u w).toLinearMap =
      -(riemannOp (LeviCivita g) x w u).toLinearMap := by
  ext z
  rw [LinearMap.neg_apply]
  exact riemannOp_swap (LeviCivita g) x u w z

/-- On any frame, the permutation sum collapses to the three pairings. -/
theorem pontryaginFormAt_apply_frame (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) (e : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) :
    pontryaginFormAt g x e = -(1 / (4 * Real.pi ^ 2)) *
      (LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
          ((riemannOp (LeviCivita g) x (e 0) (e 1)).toLinearMap.comp
            (riemannOp (LeviCivita g) x (e 2) (e 3)).toLinearMap) -
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
          ((riemannOp (LeviCivita g) x (e 0) (e 2)).toLinearMap.comp
            (riemannOp (LeviCivita g) x (e 1) (e 3)).toLinearMap) +
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
          ((riemannOp (LeviCivita g) x (e 0) (e 3)).toLinearMap.comp
            (riemannOp (LeviCivita g) x (e 1) (e 2)).toLinearMap)) := by
  let F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun k l m n =>
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
      ((riemannOp (LeviCivita g) x (e k) (e l)).toLinearMap.comp
        (riemannOp (LeviCivita g) x (e m) (e n)).toLinearMap)
  have h1 : ∀ a b c d, F b a c d = -F a b c d := fun a b c d => by
    change LinearMap.trace ℝ _ (_ ∘ₗ _) = -LinearMap.trace ℝ _ (_ ∘ₗ _)
    rw [riemannOp_toLinearMap_swap g x (e b) (e a), LinearMap.neg_comp, map_neg]
  have h2 : ∀ a b c d, F c d a b = F a b c d := fun a b c d =>
    LinearMap.trace_comp_comm' _ _
  rw [pontryaginFormAt_apply]
  change -(1 / (8 * Real.pi ^ 2)) * (1 / 4) *
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * F (σ 0) (σ 1) (σ 2) (σ 3) =
    -(1 / (4 * Real.pi ^ 2)) * (F 0 1 2 3 - F 0 2 1 3 + F 0 3 1 2)
  rw [alt_sum_four F h1 h2]
  ring

omit [T2Space M] in
private theorem repr_eq_inner (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace 𝓘(ℝ, Euclidean4) x) (i : Fin 4) :
    b.repr v i = g.inner x v (b i) := by
  have h := congrArg ((g.inner x).flip (b i)) (b.sum_repr v)
  simpa only [_root_.map_sum, _root_.map_smul, ContinuousLinearMap.flip_apply, hON,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h

private theorem toMatrix_riemannOp (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (k l i j : Fin 4) :
    LinearMap.toMatrix b b (riemannOp (LeviCivita g) x (b k) (b l)).toLinearMap i j =
      tensor (coefficients g x b) i j k l := by
  rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, repr_eq_inner g x b hON,
    tensor_coefficients, frameTensor, DifferentialGeometry.PDE.RicciFlow.metricRm04At_inner]
  rfl

/-- Each curvature trace in an orthonormal basis, in curvature-tensor coordinates. -/
private theorem trace_riemannOp_comp (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (k l m n : Fin 4) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
        ((riemannOp (LeviCivita g) x (b k) (b l)).toLinearMap.comp
          (riemannOp (LeviCivita g) x (b m) (b n)).toLinearMap) =
      pairTrace (coefficients g x b) k l m n := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, toMatrix_riemannOp g x b hON]
  have h : ∀ i j : Fin 4, tensor (coefficients g x b) i j k l *
      tensor (coefficients g x b) j i m n =
      -(tensor (coefficients g x b) i j k l * tensor (coefficients g x b) i j m n) :=
    fun i j => by rw [tensor_skew_first (coefficients g x b) j i m n, mul_neg]
  simp only [h, Finset.sum_neg_distrib, pairTrace]

/-- In an orthonormal basis, `tr(R(bₖ,bₗ) ∘ R(bₘ,bₙ)) = -Σᵢⱼ Rᵢⱼₖₗ Rᵢⱼₘₙ`, with the
repository's curvature coordinates `Rᵢⱼₖₗ = ⟨R(bₖ,bₗ)bⱼ,bᵢ⟩`. -/
theorem trace_riemannOp_comp_eq_tensor_sum (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (k l m n : Fin 4) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
        ((riemannOp (LeviCivita g) x (b k) (b l)).toLinearMap.comp
          (riemannOp (LeviCivita g) x (b m) (b n)).toLinearMap) =
      -∑ i : Fin 4, ∑ j : Fin 4, tensor (coefficients g x b) i j k l *
        tensor (coefficients g x b) i j m n :=
  trace_riemannOp_comp g x b hON k l m n

/-- The Chern–Weil Pontryagin form is three times the signature density
times the metric volume form. -/
theorem pontryaginFormAt_eq_smul_metricVolumeFormAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    pontryaginFormAt g x = (3 * metricSignatureDensity4 g o x) • metricVolumeFormAt g o x := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  have hvol : metricVolumeFormAt g o x b = 1 :=
    metricVolumeFormAt_apply_basis g o x b hON hpos
  have hval : pontryaginFormAt g x b = 3 * metricSignatureDensity4 g o x := by
    rw [pontryaginFormAt_apply_frame, trace_riemannOp_comp g x b hON,
      trace_riemannOp_comp g x b hON, trace_riemannOp_comp g x b hON]
    rw [pairTrace_combination, metricSignatureDensity4_eq_weyl_norm g o x b hON hpos,
      trace_hodgeStar_matrix_sq_eq_weyl_norm]
    ring
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (pontryaginFormAt g x).toAlternatingMap =
    (3 * metricSignatureDensity4 g o x) • (metricVolumeFormAt g o x).toAlternatingMap
  rw [(pontryaginFormAt g x).toAlternatingMap.eq_smul_basis_det b,
    (metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det b]
  change pontryaginFormAt g x b • b.det =
    (3 * metricSignatureDensity4 g o x) • (metricVolumeFormAt g o x b • b.det)
  rw [hval, hvol, one_smul]

end IndexTheory
