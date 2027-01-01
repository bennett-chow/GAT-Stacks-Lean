import IndexTheory.Algebra.LeftSubstitutionAlgebra

/-!
# Two-sided traces on the frame eigenspaces

Let `W_j = H_j × H_j³` carry the frame form `B = frameB (frameOp j)` of the odd signature operator.
For a `3 × 3` matrix `M` and `L ∈ End(H_j)` let `rotW M L (F, G) = (L F, (Σ_r M_{rs} L G_r)_s)`;
the pullback by `x ↦ a x b̄` will be of this form with `L = L_a ∘ R_b`.

The dimensions of the eigenspaces of `B` add up to `dim W_j`, so the projection onto each
eigenspace is a polynomial in `B` (`exists_eigen_proj`). The operators whose `4 × 4` blocks lie in
the left algebra `leftAlg j` form a subalgebra (`blockAlg`) containing `B` and `rotW M L_a`, and
their traces factorize against `R_b`. Hence (`trace_ker_rotW_factor`)
`(j + 1) tr(rotW M (L_a R_b) | ker(B - μ)) = tr(rotW M L_a | ker(B - μ)) U_j(Re b)`.
-/

noncomputable section

universe u

namespace IndexTheory

namespace TwoSidedChar

open Module MvPolynomial SphericalCotangentDefect SU2Character HarmonicFrame FrameAlgebra
open scoped Quaternion

/-! ### Spectral projectors from a dimension count -/

section Proj

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

theorem pow_apply_of_eigen (D : Module.End ℝ V) {v : V} {ν : ℝ} (hv : D v = ν • v) (n : ℕ) :
    (D ^ n) v = ν ^ n • v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]

theorem aeval_apply_of_eigen (D : Module.End ℝ V) {v : V} {ν : ℝ} (hv : D v = ν • v)
    (p : Polynomial ℝ) : Polynomial.aeval D p v = p.eval ν • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, pow_apply_of_eigen D hv,
      Module.algebraMap_end_apply, Polynomial.eval_monomial, smul_smul]

/-- An operator commuting with `D` commutes with every polynomial in `D`. -/
theorem commute_aeval {D T : Module.End ℝ V} (h : ∀ v, T (D v) = D (T v)) (p : Polynomial ℝ) :
    Commute T (Polynomial.aeval D p) := by
  have hTD : Commute T D := LinearMap.ext fun v => h v
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right a T).mul_right (hTD.pow_right n)

/-- The Lagrange numerator `∏_{ν ∈ Λ, ν ≠ μ} (X - ν)`. -/
def lagrangeNum (Λ : Finset ℝ) (μ : ℝ) : Polynomial ℝ :=
  ∏ ν ∈ Λ.erase μ, (Polynomial.X - Polynomial.C ν)

theorem eval_lagrangeNum (Λ : Finset ℝ) (μ x : ℝ) :
    (lagrangeNum Λ μ).eval x = ∏ ν ∈ Λ.erase μ, (x - ν) := by
  rw [lagrangeNum, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

theorem eval_lagrangeNum_eq_zero {Λ : Finset ℝ} {μ ν : ℝ} (hν : ν ∈ Λ) (hne : ν ≠ μ) :
    (lagrangeNum Λ μ).eval ν = 0 := by
  rw [eval_lagrangeNum]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hν⟩) (sub_self ν)

theorem eval_lagrangeNum_ne_zero (Λ : Finset ℝ) (μ : ℝ) : (lagrangeNum Λ μ).eval μ ≠ 0 := by
  rw [eval_lagrangeNum]
  exact Finset.prod_ne_zero_iff.mpr fun ν hν => sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm

variable [FiniteDimensional ℝ V]

/-- If the eigenspaces of `D` for the eigenvalues in `Λ` have dimensions adding up to `dim V`,
every vector is a sum of eigenvectors. -/
theorem exists_eigen_sum (D : Module.End ℝ V) (Λ : Finset ℝ)
    (h : ∑ ν ∈ Λ, finrank ℝ (LinearMap.ker (D - ν • LinearMap.id)) = finrank ℝ V) (v : V) :
    ∃ g : ℝ → V, (∀ ν, D (g ν) = ν • g ν) ∧ v = ∑ ν ∈ Λ, g ν := by
  let K : Λ → Submodule ℝ V := fun ν => LinearMap.ker (D - (ν : ℝ) • LinearMap.id)
  have hK : ∀ (ν : Λ) (x : K ν), D x = (ν : ℝ) • (x : V) := by
    intro ν x
    have hx := x.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx
    exact hx
  have : ∀ ν, Module.Free ℝ (K ν) := fun ν => Module.Free.of_divisionRing ℝ (K ν)
  let Φ : (∀ ν : Λ, K ν) →ₗ[ℝ] V := ∑ ν : Λ, (K ν).subtype ∘ₗ LinearMap.proj ν
  have hΦ : ∀ g, Φ g = ∑ ν : Λ, (g ν : V) := fun g => by
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    funext μ
    apply Subtype.ext
    show (g μ : V) = 0
    have hz : ∀ ν : Λ, ν ≠ μ →
        Polynomial.aeval D (lagrangeNum Λ μ) (g ν : V) = 0 := by
      intro ν hνμ
      rw [aeval_apply_of_eigen D (hK ν (g ν)),
        eval_lagrangeNum_eq_zero ν.2 (fun h => hνμ (Subtype.ext h)), zero_smul]
    have e := congrArg (Polynomial.aeval D (lagrangeNum Λ μ)) hg
    rw [hΦ, map_sum, map_zero, Finset.sum_eq_single μ (fun ν _ h => hz ν h)
      (fun h => absurd (Finset.mem_univ μ) h), aeval_apply_of_eigen D (hK μ (g μ))] at e
    exact (smul_eq_zero.mp e).resolve_left (eval_lagrangeNum_ne_zero Λ μ)
  have hdim : finrank ℝ (∀ ν : Λ, K ν) = finrank ℝ V := by
    rw [Module.finrank_pi_fintype, ← h]
    exact Finset.sum_coe_sort Λ (fun ν => finrank ℝ (LinearMap.ker (D - ν • LinearMap.id)))
  obtain ⟨g, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj v
  refine ⟨fun ν => if hν : ν ∈ Λ then (g ⟨ν, hν⟩ : V) else 0, fun ν => ?_, ?_⟩
  · dsimp only
    by_cases hν : ν ∈ Λ
    · rw [dite_eq_left hν]
      exact hK ⟨ν, hν⟩ _
    · rw [dite_eq_right hν, map_zero, smul_zero]
  · rw [hΦ, ← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [dite_eq_left ν.2]

/-- **Spectral projector.** Under the dimension count, the projection onto the `μ`-eigenspace
along the other eigenspaces is a polynomial in `D`. -/
theorem exists_eigen_proj (D : Module.End ℝ V) (Λ : Finset ℝ)
    (h : ∑ ν ∈ Λ, finrank ℝ (LinearMap.ker (D - ν • LinearMap.id)) = finrank ℝ V)
    (μ : ℝ) :
    ∃ p : Polynomial ℝ, (∀ v, D (Polynomial.aeval D p v) = μ • Polynomial.aeval D p v) ∧
      ∀ v, D v = μ • v → Polynomial.aeval D p v = v := by
  refine ⟨Polynomial.C ((lagrangeNum Λ μ).eval μ)⁻¹ * lagrangeNum Λ μ, fun v => ?_,
    fun v hv => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := exists_eigen_sum D Λ h v
    rw [map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [aeval_apply_of_eigen D (hg ν), map_smul, hg ν]
    by_cases hνμ : ν = μ
    · rw [hνμ, smul_comm]
    · simp [Polynomial.eval_mul, eval_lagrangeNum_eq_zero hν hνμ]
  · rw [aeval_apply_of_eigen D hv, Polynomial.eval_mul, Polynomial.eval_C,
      inv_mul_cancel₀ (eval_lagrangeNum_ne_zero Λ μ), one_smul]

/-- The trace of `T` on the `μ`-eigenspace of `D` is `tr(T ∘ P)` for the spectral projector. -/
theorem trace_restrict_eq_aeval (D T : Module.End ℝ V) (hT : ∀ v, T (D v) = D (T v)) (μ : ℝ)
    (p : Polynomial ℝ) (hp1 : ∀ v, D (Polynomial.aeval D p v) = μ • Polynomial.aeval D p v)
    (hp2 : ∀ v, D v = μ • v → Polynomial.aeval D p v = v) :
    LinearMap.trace ℝ _ (T.restrict (mapsTo_ker_sub_smul D T hT μ)) =
      LinearMap.trace ℝ V (T * Polynomial.aeval D p) := by
  have hmem : ∀ v, v ∈ LinearMap.ker (D - μ • LinearMap.id) ↔ D v = μ • v := fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
  exact trace_restrict_eq_comp _ _ T (fun v => (hmem _).mpr (hp1 v))
    (fun v hv => hp2 v ((hmem v).mp hv)) _

end Proj

/-! ### Block operators on `H × H³` -/

section Blocks

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- The four coordinate projections `H × H³ → H`. -/
def wProj : Fin 4 → ((H × (Fin 3 → H)) →ₗ[ℝ] H) :=
  ![LinearMap.fst ℝ H (Fin 3 → H),
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => H) 0 ∘ₗ LinearMap.snd ℝ H (Fin 3 → H),
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => H) 1 ∘ₗ LinearMap.snd ℝ H (Fin 3 → H),
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => H) 2 ∘ₗ LinearMap.snd ℝ H (Fin 3 → H)]

/-- The four coordinate inclusions `H → H × H³`. -/
def wInj : Fin 4 → (H →ₗ[ℝ] (H × (Fin 3 → H))) :=
  ![LinearMap.inl ℝ H (Fin 3 → H),
    LinearMap.inr ℝ H (Fin 3 → H) ∘ₗ LinearMap.single ℝ (fun _ : Fin 3 => H) 0,
    LinearMap.inr ℝ H (Fin 3 → H) ∘ₗ LinearMap.single ℝ (fun _ : Fin 3 => H) 1,
    LinearMap.inr ℝ H (Fin 3 → H) ∘ₗ LinearMap.single ℝ (fun _ : Fin 3 => H) 2]

theorem wProj_wInj (i k : Fin 4) (v : H) : wProj i (wInj k v) = if i = k then v else 0 := by
  fin_cases i <;> fin_cases k <;> simp [wProj, wInj]

theorem sum_wInj_wProj (w : H × (Fin 3 → H)) : ∑ i, wInj i (wProj i w) = w := by
  obtain ⟨F, G⟩ := w
  refine Prod.ext ?_ (funext fun s => ?_)
  · simp [Fin.sum_univ_four, wProj, wInj]
  · fin_cases s <;> simp [Fin.sum_univ_four, wProj, wInj]

theorem wProj_liftW (L : Module.End ℝ H) (i : Fin 4) (w : H × (Fin 3 → H)) :
    wProj i (liftW L w) = L (wProj i w) := by
  obtain ⟨F, G⟩ := w
  fin_cases i <;> simp [wProj]

theorem liftW_wInj (L : Module.End ℝ H) (k : Fin 4) (v : H) :
    liftW L (wInj k v) = wInj k (L v) := by
  refine Prod.ext ?_ (funext fun s => ?_)
  · fin_cases k <;> simp [wInj]
  · fin_cases k <;> fin_cases s <;> simp [wInj]

theorem block_mul (M N : Module.End ℝ (H × (Fin 3 → H))) (i k : Fin 4) :
    wProj i ∘ₗ (M * N) ∘ₗ wInj k =
      ∑ l, (wProj i ∘ₗ M ∘ₗ wInj l) * (wProj l ∘ₗ N ∘ₗ wInj k) := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.sum_apply]
  conv_lhs => rw [← sum_wInj_wProj (N (wInj k v))]
  rw [map_sum, map_sum]
  rfl

theorem block_one (i k : Fin 4) :
    wProj i ∘ₗ (1 : Module.End ℝ (H × (Fin 3 → H))) ∘ₗ wInj k = if i = k then 1 else 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.one_apply, wProj_wInj]
  split_ifs <;> rfl

/-- The operators on `H × H³` all of whose blocks lie in `S`. -/
def blockAlg (S : Subalgebra ℝ (Module.End ℝ H)) :
    Subalgebra ℝ (Module.End ℝ (H × (Fin 3 → H))) where
  carrier := {M | ∀ i k, wProj i ∘ₗ M ∘ₗ wInj k ∈ S}
  mul_mem' {M N} hM hN i k := by
    rw [block_mul]
    exact Subalgebra.sum_mem _ fun l _ => S.mul_mem (hM i l) (hN l k)
  one_mem' i k := by
    rw [block_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  add_mem' {M N} hM hN i k := by
    rw [LinearMap.add_comp, LinearMap.comp_add]
    exact S.add_mem (hM i k) (hN i k)
  zero_mem' i k := by
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
    exact S.zero_mem
  algebraMap_mem' r i k := by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_comp, LinearMap.comp_smul, block_one]
    split_ifs
    · exact S.smul_mem S.one_mem r
    · rw [smul_zero]
      exact S.zero_mem

theorem mem_blockAlg {S : Subalgebra ℝ (Module.End ℝ H)} {M : Module.End ℝ (H × (Fin 3 → H))} :
    M ∈ blockAlg S ↔ ∀ i k, wProj i ∘ₗ M ∘ₗ wInj k ∈ S := Iff.rfl

theorem mem_blockAlg_of (S : Subalgebra ℝ (Module.End ℝ H)) (M : Module.End ℝ (H × (Fin 3 → H)))
    (A : Fin 4 → Fin 4 → Module.End ℝ H) (hA : ∀ i k, A i k ∈ S)
    (hM : ∀ i w, wProj i (M w) = ∑ k, A i k (wProj k w)) : M ∈ blockAlg S := by
  intro i k
  have e : wProj i ∘ₗ M ∘ₗ wInj k = A i k := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hM,
      Finset.sum_eq_single k (fun l _ hl => by rw [wProj_wInj, ite_eq_right hl, map_zero])
        (fun h => absurd (Finset.mem_univ k) h), wProj_wInj, ite_eq_left rfl]
  rw [e]
  exact hA i k

theorem aeval_mem_blockAlg {S : Subalgebra ℝ (Module.End ℝ H)}
    {M : Module.End ℝ (H × (Fin 3 → H))} (hM : M ∈ blockAlg S) (p : Polynomial ℝ) :
    Polynomial.aeval M p ∈ blockAlg S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ hM n)

/-- `rotW M L (F, G) = (L F, (Σ_r M_{rs} L G_r)_s)`. -/
def rotW (M : Matrix (Fin 3) (Fin 3) ℝ) (L : Module.End ℝ H) :
    Module.End ℝ (H × (Fin 3 → H)) :=
  LinearMap.prodMap L (LinearMap.pi fun s => ∑ r, M r s • (L ∘ₗ LinearMap.proj r))

theorem rotW_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (L : Module.End ℝ H) (F : H) (G : Fin 3 → H) :
    rotW M L (F, G) = (L F, fun s => ∑ r, M r s • L (G r)) := by
  refine Prod.ext rfl (funext fun s => ?_)
  simp [rotW]

theorem rotW_mul_liftW (M : Matrix (Fin 3) (Fin 3) ℝ) (L R : Module.End ℝ H) :
    rotW M L * liftW R = rotW M (L * R) := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨F, G⟩ := w
  rw [Module.End.mul_apply, liftW_apply, rotW_apply, rotW_apply]
  rfl

theorem rotW_mem_blockAlg (S : Subalgebra ℝ (Module.End ℝ H)) (M : Matrix (Fin 3) (Fin 3) ℝ)
    {L : Module.End ℝ H} (hL : L ∈ S) : rotW M L ∈ blockAlg S := by
  refine mem_blockAlg_of S _ !![L, 0, 0, 0; 0, M 0 0 • L, M 1 0 • L, M 2 0 • L;
    0, M 0 1 • L, M 1 1 • L, M 2 1 • L; 0, M 0 2 • L, M 1 2 • L, M 2 2 • L] ?_ ?_
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [hL, Subalgebra.smul_mem]
  · rintro i ⟨F, G⟩
    fin_cases i <;> simp [wProj, rotW_apply, Fin.sum_univ_four, Fin.sum_univ_three]

variable [FiniteDimensional ℝ H]

/-- The trace is the sum of the traces of the diagonal blocks. -/
theorem trace_eq_sum_block (M : Module.End ℝ (H × (Fin 3 → H))) :
    LinearMap.trace ℝ _ M = ∑ i, LinearMap.trace ℝ H (wProj i ∘ₗ M ∘ₗ wInj i) := by
  have hM : M = ∑ i, (M ∘ₗ wInj i) ∘ₗ wProj i := by
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply]
    rw [← map_sum, sum_wInj_wProj]
  conv_lhs => rw [hM]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact LinearMap.trace_comp_comm' (wProj i) (M ∘ₗ wInj i)

end Blocks

/-! ### Factorization on `H_j × H_j³` -/

/-- **Block factorization.** For `M` with all blocks in the left algebra,
`(j + 1) tr(M ∘ R_b) = tr(M) U_j(Re b)`. -/
theorem trace_mul_liftW_rightSubst {j : ℕ}
    {M : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j))}
    (hM : M ∈ blockAlg (leftAlg j)) {b : ℍ} (hb : Quaternion.normSq b = 1) :
    ((j : ℝ) + 1) * LinearMap.trace ℝ _ (M * liftW (rightSubst hb j)) =
      LinearMap.trace ℝ _ M * chebVal b.re j := by
  rw [trace_eq_sum_block, trace_eq_sum_block, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : wProj i ∘ₗ (M * liftW (rightSubst hb j)) ∘ₗ wInj i =
      (wProj i ∘ₗ M ∘ₗ wInj i) * rightSubst hb j := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply, liftW_wInj]
    rfl
  rw [e]
  exact trace_mul_rightSubst (hM i i) hb

/-- The frame operator `B` has all its blocks in the left algebra. -/
theorem frameB_mem_blockAlg (j : ℕ) : frameB (frameOp j) ∈ blockAlg (leftAlg j) := by
  have h0 := frameOp_mem_leftAlg j 0
  have h1 := frameOp_mem_leftAlg j 1
  have h2 := frameOp_mem_leftAlg j 2
  refine mem_blockAlg_of _ _ !![0, (-1 : ℝ) • frameOp j 0, (-1 : ℝ) • frameOp j 1,
      (-1 : ℝ) • frameOp j 2;
    frameOp j 0, (2 : ℝ) • 1, (-1 : ℝ) • frameOp j 2, frameOp j 1;
    frameOp j 1, frameOp j 2, (2 : ℝ) • 1, (-1 : ℝ) • frameOp j 0;
    frameOp j 2, (-1 : ℝ) • frameOp j 1, frameOp j 0, (2 : ℝ) • 1] ?_ ?_
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [h0, h1, h2, Subalgebra.smul_mem]
  · rintro i ⟨F, G⟩
    fin_cases i <;> simp [wProj, Fin.sum_univ_four] <;> abel

theorem rotW_rightSubst_comm {j : ℕ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    {L : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j)}
    (hT : ∀ w, rotW M L (frameB (frameOp j) w) = frameB (frameOp j) (rotW M L w))
    {b : ℍ} (hb : Quaternion.normSq b = 1) (w) :
    rotW M (L * rightSubst hb j) (frameB (frameOp j) w) =
      frameB (frameOp j) (rotW M (L * rightSubst hb j) w) := by
  rw [← rotW_mul_liftW, Module.End.mul_apply, Module.End.mul_apply,
    liftW_frameB _ (fun s v => substHarm_frameOp hb j s v), hT]

/-! ### The frame spectrum and the dimension count -/

theorem trace_id_submodule {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (p : Submodule ℝ V) : LinearMap.trace ℝ p LinearMap.id = finrank ℝ p :=
  LinearMap.trace_id ℝ p

/-- The eigenvalues of the frame operator on `H_j × H_j³`. -/
def frameSpec (j : ℕ) : Finset ℝ :=
  if j = 0 then {2, 0} else
    {(j : ℝ) + 2, -(j : ℝ), Real.sqrt (j * (j + 2)), -Real.sqrt (j * (j + 2))}

theorem finrank_ker_frameB (j : ℕ) (μ : ℝ) :
    (finrank ℝ (LinearMap.ker (frameB (frameOp j) - μ • LinearMap.id)) : ℝ) =
      if j = 0 then
        (if μ = 2 then 3 * (finrank ℝ (Fischer.harmonic (σ := Fin 4) j) : ℝ)
          else if μ = 0 then (finrank ℝ (Fischer.harmonic (σ := Fin 4) j) : ℝ) else 0)
      else if μ = j + 2 then
        ((j : ℝ) + 3) / (j + 1) * (finrank ℝ (Fischer.harmonic (σ := Fin 4) j) : ℝ)
      else if μ = -j then
        ((j : ℝ) - 1) / (j + 1) * (finrank ℝ (Fischer.harmonic (σ := Fin 4) j) : ℝ)
      else if μ ^ 2 = j * (j + 2) then (finrank ℝ (Fischer.harmonic (σ := Fin 4) j) : ℝ)
      else 0 := by
  have ht := trace_ker_frameB_harmonic_any j LinearMap.id (fun _ _ => rfl) μ
  have h : (liftW (LinearMap.id : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j))).restrict
      (mapsTo_ker_sub_smul (frameB (frameOp j)) _ (liftW_frameB _ (fun _ _ => rfl)) μ) =
      LinearMap.id := by
    ext w : 2
    obtain ⟨⟨F, G⟩, hw⟩ := w
    simp [liftW_apply]
    rfl
  rw [h, trace_id_submodule, LinearMap.trace_id] at ht
  exact ht

/-- **Dimension count**: the frame eigenspaces fill `H_j × H_j³`. -/
theorem sum_finrank_ker_frameB (j : ℕ) :
    ∑ ν ∈ frameSpec j, finrank ℝ (LinearMap.ker (frameB (frameOp j) - ν • LinearMap.id)) =
      finrank ℝ (Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) := by
  have hW : finrank ℝ (Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j))
      = 4 * finrank ℝ (Fischer.harmonic (σ := Fin 4) j) := by
    have : Module.Free ℝ (Fischer.harmonic (σ := Fin 4) j) :=
      Module.Free.of_divisionRing ℝ (Fischer.harmonic (σ := Fin 4) j)
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have key : ∑ ν ∈ frameSpec j,
      (finrank ℝ (LinearMap.ker (frameB (frameOp j) - ν • LinearMap.id)) : ℝ) =
        4 * (finrank ℝ (Fischer.harmonic (σ := Fin 4) j) : ℝ) := by
    by_cases hj : j = 0
    · subst hj
      have hs : frameSpec 0 = {2, 0} := by rw [frameSpec, ite_eq_left rfl]
      rw [hs, Finset.sum_insert (by norm_num), Finset.sum_singleton, finrank_ker_frameB,
        finrank_ker_frameB, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right (by norm_num), ite_eq_left rfl]
      ring
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      set s := Real.sqrt (j * (j + 2)) with hsdef
      have hs2 : s ^ 2 = j * (j + 2) := Real.sq_sqrt (by positivity)
      have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs1 : s < j + 2 := by nlinarith
      have hs3 : (j : ℝ) < s := by nlinarith
      have hspec : frameSpec j = {(j : ℝ) + 2, -(j : ℝ), s, -s} := by
        rw [frameSpec, ite_eq_right hj]
      rw [hspec, Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨by intro h; linarith, by intro h; linarith, by intro h; linarith⟩),
        Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨by intro h; linarith, by intro h; linarith⟩),
        Finset.sum_insert (by
          simp only [Finset.mem_singleton]
          intro h; linarith),
        Finset.sum_singleton, finrank_ker_frameB, finrank_ker_frameB, finrank_ker_frameB,
        finrank_ker_frameB, ite_eq_right hj, ite_eq_right hj, ite_eq_right hj, ite_eq_right hj,
        ite_eq_left rfl, ite_eq_right (show -(j : ℝ) ≠ j + 2 by intro h; linarith),
        ite_eq_left rfl, ite_eq_right (show s ≠ j + 2 by intro h; linarith),
        ite_eq_right (show s ≠ -j by intro h; linarith), ite_eq_left hs2,
        ite_eq_right (show -s ≠ j + 2 by intro h; linarith),
        ite_eq_right (show -s ≠ -j by intro h; linarith), ite_eq_left (by rw [neg_sq, hs2])]
      field_simp
      ring
  rw [hW]
  exact_mod_cast key

/-! ### The factorization on the frame eigenspaces -/

/-- **Two-sided traces on the frame eigenspaces factorize.** If `rotW M L_a` commutes with the
frame operator `B`, then for every unit `b`,
`(j + 1) tr(rotW M (L_a R_b) | ker(B - μ)) = tr(rotW M L_a | ker(B - μ)) U_j(Re b)`. -/
theorem trace_ker_rotW_factor (j : ℕ) (μ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (a : ℍ) {b : ℍ}
    (hb : Quaternion.normSq b = 1)
    (hT : ∀ w, rotW M (leftSubst j a) (frameB (frameOp j) w) =
      frameB (frameOp j) (rotW M (leftSubst j a) w)) :
    ((j : ℝ) + 1) * LinearMap.trace ℝ _ ((rotW M (leftSubst j a * rightSubst hb j)).restrict
        (mapsTo_ker_sub_smul (frameB (frameOp j)) _ (rotW_rightSubst_comm hT hb) μ)) =
      LinearMap.trace ℝ _ ((rotW M (leftSubst j a)).restrict
        (mapsTo_ker_sub_smul (frameB (frameOp j)) _ hT μ)) * chebVal b.re j := by
  obtain ⟨p, hp1, hp2⟩ :=
    exists_eigen_proj (frameB (frameOp j)) (frameSpec j) (sum_finrank_ker_frameB j) μ
  rw [trace_restrict_eq_aeval _ _ (rotW_rightSubst_comm hT hb) μ p hp1 hp2,
    trace_restrict_eq_aeval _ _ hT μ p hp1 hp2,
    ← rotW_mul_liftW, mul_assoc,
    (commute_aeval (fun v => liftW_frameB _ (fun s v => substHarm_frameOp hb j s v) v) p).eq,
    ← mul_assoc]
  exact trace_mul_liftW_rightSubst (Subalgebra.mul_mem _
    (rotW_mem_blockAlg _ M (leftSubst_mem_leftAlg j a))
    (aeval_mem_blockAlg (frameB_mem_blockAlg j) p)) hb

end TwoSidedChar

end IndexTheory

end
