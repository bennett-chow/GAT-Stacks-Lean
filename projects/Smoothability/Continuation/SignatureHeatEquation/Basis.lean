import Continuation.SignatureHodgeSpectrum.RealHeat

/-! Square summability and Parseval for the original real heat series. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal RealInnerProductSpace InnerProductSpace BigOperators
namespace DifferentialGeometry.Analysis.Parabolic
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
private lemma summable_basis_coeff_sq (b : HilbertBasis ι ℝ X) (v : X) :
    Summable (fun i : ι => ‖⟪b i, v⟫_ℝ‖ ^ 2) := by
  have h_orthonormal : Orthonormal ℝ b := b.orthonormal
  have h_orthFam :
      OrthogonalFamily ℝ (fun _ : ι => ℝ)
        (fun i => LinearIsometry.toSpanSingleton ℝ X (h_orthonormal.1 i)) :=
    h_orthonormal.orthogonalFamily
  have h_summable_smul : Summable (fun i : ι => ⟪b i, v⟫_ℝ • b i) := by
    have h_hsum : HasSum (fun i => b.repr v i • b i) v := b.hasSum_repr v
    have h_eq : (fun i => b.repr v i • b i) = (fun i => ⟪b i, v⟫_ℝ • b i) := by
      funext i; rw [b.repr_apply_apply]
    rw [h_eq] at h_hsum
    exact h_hsum.summable
  have h_iff := h_orthFam.summable_iff_norm_sq_summable (fun i : ι => ⟪b i, v⟫_ℝ)
  have h_map_eq : (fun i : ι =>
        LinearIsometry.toSpanSingleton ℝ X (h_orthonormal.1 i) (⟪b i, v⟫_ℝ)) =
      (fun i => ⟪b i, v⟫_ℝ • b i) := by
    funext i; rw [LinearIsometry.toSpanSingleton_apply]
  rw [h_map_eq] at h_iff
  exact h_iff.mp h_summable_smul

lemma summable_basis_real_inner_sq (b : HilbertBasis ι ℝ X) (v : X) :
    Summable (fun i : ι => (⟪b i, v⟫_ℝ) ^ 2) := by
  have h := summable_basis_coeff_sq b v
  have h_eq : (fun i : ι => ‖⟪b i, v⟫_ℝ‖ ^ 2) = (fun i => (⟪b i, v⟫_ℝ) ^ 2) := by
    funext i; rw [Real.norm_eq_abs, sq_abs]
  rwa [h_eq] at h

omit [CompleteSpace X] in
lemma summable_heatTerm (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {t : ℝ} (ht : 0 ≤ t) (v : X) :
    Summable (fun i => heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i) := by
  have h := (b.spectralHeat_hasSum lam hlam ⟨t, ht⟩ v).summable
  exact h.congr fun i => by
    rw [b.repr_apply_apply]
    change (_ * _) • b i = _ • _ • b i
    rw [smul_smul]
    rfl

lemma orthonormal_norm_sq_eq_tsum_sq (b : HilbertBasis ι ℝ X)
    (f : ι → ℝ) (h_summable : Summable (fun i => (f i) ^ 2)) :
    ‖∑' i : ι, f i • b i‖ ^ 2 = ∑' i, (f i) ^ 2 := by
  have h_orthonormal : Orthonormal ℝ b := b.orthonormal
  have h_orthFam :
      OrthogonalFamily ℝ (fun _ : ι => ℝ)
        (fun i => LinearIsometry.toSpanSingleton ℝ X (h_orthonormal.1 i)) :=
    h_orthonormal.orthogonalFamily
  have h_memℓp : Memℓp (fun i : ι => f i) 2 := by
    apply memℓp_gen
    have hpr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h_eq : (fun i : ι => ‖f i‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun i => (f i) ^ 2) := by
      funext i; rw [hpr, Real.norm_eq_abs, ← sq_abs]; norm_cast
    rw [h_eq]; exact h_summable
  set f_lp : lp (fun _ : ι => ℝ) 2 := ⟨fun i => f i, h_memℓp⟩
  have h_iso_norm : ‖h_orthFam.linearIsometry f_lp‖ = ‖f_lp‖ :=
    h_orthFam.linearIsometry.norm_map f_lp
  have h_iso_apply : h_orthFam.linearIsometry f_lp =
      ∑' i : ι, f i • b i := by
    rw [h_orthFam.linearIsometry_apply f_lp]
    apply tsum_congr
    intro i; rw [LinearIsometry.toSpanSingleton_apply]
  have h_lp_norm_sq : ‖f_lp‖ ^ 2 = ∑' i : ι, (f i) ^ 2 := by
    have h_norm_sq := lp.norm_rpow_eq_tsum (p := 2) (E := fun _ : ι => ℝ)
      (by norm_num) f_lp
    have hpr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [hpr] at h_norm_sq
    have h_lhs : ‖f_lp‖ ^ (2 : ℝ) = ‖f_lp‖ ^ 2 := by norm_cast
    rw [h_lhs] at h_norm_sq
    have h_rhs_eq : (∑' i : ι, ‖(f_lp : ι → ℝ) i‖ ^ (2 : ℝ)) =
        ∑' i, (f i) ^ 2 := by
      apply tsum_congr
      intro i
      have h_eq_pt : (f_lp : ι → ℝ) i = f i := rfl
      rw [h_eq_pt, Real.norm_eq_abs, ← sq_abs]; norm_cast
    rw [h_rhs_eq] at h_norm_sq
    exact h_norm_sq
  have h_eq1 : ∑' i : ι, f i • b i = h_orthFam.linearIsometry f_lp :=
    h_iso_apply.symm
  rw [h_eq1, h_iso_norm, h_lp_norm_sq]


end DifferentialGeometry.Analysis.Parabolic
