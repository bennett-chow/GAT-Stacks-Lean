import RicciFlow.VolumeDichotomy.LocalTopLineGerm

/-! # Eigenpairs constructed from the smooth spectral-projector germ

The domain assumption includes local analyticity of the canonical projector;
a spectral gap alone is not asserted here to produce membership in that domain.
-/
noncomputable section
open Filter Set Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def eigenpairEntry (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem lineProjection_trace {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Matrix.trace (lineProjectionMatrix v) = 1 := by
  have hn : (∑ i, v i ^ 2) ≠ 0 := by
    intro h
    apply hv
    funext i
    exact ((Finset.sum_sq_eq_zero_iff Finset.univ v).mp h) i (Finset.mem_univ i)
  simp only [Matrix.trace, Matrix.diag, lineProjectionMatrix, Matrix.of_apply,
    ← pow_two, ← Finset.sum_div]
  exact div_self hn

private theorem IsSimpleTopLine.mul_projection {A : Mat} {l : ℝ} {v : Fin 3 → ℝ}
    (h : IsSimpleTopLine A l v) : A * topLineProjection A = l • topLineProjection A := by
  rw [h.projection_eq]
  ext i j
  change (∑ k, A i k * (v k * v j / ∑ a, v a ^ 2)) =
    l * (v i * v j / ∑ a, v a ^ 2)
  calc
    _ = (∑ k, A i k * v k) * v j / (∑ a, v a ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      have hi := congrFun h.eigen i
      change (∑ k, A i k * v k) = l * v i at hi
      rw [hi]
      ring

/-- Every column of the actual projector is an eigenvector (possibly zero),
with the eigenvalue given canonically by the trace. -/
theorem topLineProjection_column_eigen {A : Mat}
    (hA : A ∈ simpleTopProjectionDomain) (k : Fin 3) :
    A *ᵥ (fun i => topLineProjection A i k) =
      Matrix.trace (A * topLineProjection A) • (fun i => topLineProjection A i k) := by
  obtain ⟨l,v,h⟩ := (interior_subset hA).2
  have ht : Matrix.trace (A * topLineProjection A) = l := by
    rw [h.mul_projection, Matrix.trace_smul, h.projection_eq, lineProjection_trace h.nonzero]
    simp
  rw [ht]
  ext i
  exact congrArg (fun B : Mat => B i k) h.mul_projection

private theorem diagonal_simple_top (μ : Fin 3 → ℝ) (k : Fin 3)
    (hgap : ∀ j, j ≠ k → μ j < μ k) :
    IsSimpleTopLine (Matrix.diagonal μ) (μ k) (fun j => if j = k then 1 else 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simpa using congrFun h k
  · ext i
    by_cases hi : i = k <;> simp [Matrix.mulVec_diagonal, hi]
  · intro l hl y hy he
    have hz (j : Fin 3) (hj : j ≠ k) : y j = 0 := by
      have hi := congrFun he j
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
      have hne : μ j - l ≠ 0 := by linarith [hgap j hj]
      exact (mul_eq_zero.mp (show (μ j - l) * y j = 0 by linarith)).resolve_left hne
    have hyk : y k ≠ 0 := by
      intro hk
      apply hy
      funext j
      by_cases hj : j = k
      · simpa [hj] using hk
      · exact hz j hj
    have hi := congrFun he k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
    have hval : l = μ k := by
      have hh := (mul_eq_zero.mp (show (μ k - l) * y k = 0 by linarith)).resolve_right hyk
      linarith
    refine ⟨hval, y k, ?_⟩
    funext j
    by_cases hj : j = k
    · simp [hj]
    · simp [hj, hz j hj]

/-- A diagonal simple top has its expected canonical coordinate projector. -/
theorem topLineProjection_diagonal_simple_top (μ : Fin 3 → ℝ) (k : Fin 3)
    (hgap : ∀ j, j ≠ k → μ j < μ k) :
    topLineProjection (Matrix.diagonal μ) =
      Matrix.diagonal (fun j => if j = k then 1 else 0) := by
  classical
  rw [(diagonal_simple_top μ k hgap).projection_eq]
  ext i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp_all [lineProjectionMatrix, Matrix.diagonal_apply]
  all_goals aesop

/-- A smooth matrix curve with a diagonal simple top admits a genuine local
smooth eigenpair, constructed from its projector, without an eigencurve input.
The eigenvector is unnormalized and equals the principal basis vector at t. -/
theorem exists_smooth_eigenpair_germ
    {A : ℝ → Mat} {t : ℝ} {μ : Fin 3 → ℝ} (k : Fin 3)
    (hA : ContDiffAt ℝ ∞ A t) (hdiag : A t = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : A t ∈ simpleTopProjectionDomain) :
    ∃ (v : ℝ → Fin 3 → ℝ) (w : ℝ → ℝ),
      (∀ j, ContDiffAt ℝ ∞ (fun s => v s j) t) ∧ ContDiffAt ℝ ∞ w t ∧
      v t = (fun j => if j = k then 1 else 0) ∧ w t = μ k ∧
      ∀ᶠ s in 𝓝 t,
        w s = Matrix.trace (A s * topLineProjection (A s)) ∧
        v s ≠ 0 ∧ A s *ᵥ v s = w s • v s := by
  classical
  let P := fun s => smoothTopLineGerm hdom (A s)
  let v := fun s i => P s i k
  let w := fun s => Matrix.trace (A s * P s)
  have hP : ContDiffAt ℝ ∞ P t := (smoothTopLineGerm_contDiff hdom).contDiffAt.comp t hA
  have hv (j) : ContDiffAt ℝ ∞ (fun s => v s j) t := by
    exact (eigenpairEntry j k).contDiff.contDiffAt.comp t hP
  have hw : ContDiffAt ℝ ∞ w t := by
    change ContDiffAt ℝ ∞ (fun s => ∑ i, ∑ j, A s i j * P s j i) t
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact ((eigenpairEntry i j).contDiff.contDiffAt.comp t hA).mul
      ((eigenpairEntry j i).contDiff.contDiffAt.comp t hP)
  have hPe := (smoothTopLineGerm_eventuallyEq hdom).comp_tendsto hA.continuousAt
  have hP0 : P t = Matrix.diagonal (fun j => if j = k then 1 else 0) := by
    apply hPe.eq_of_nhds.trans
    change topLineProjection (A t) = _
    rw [hdiag]
    exact topLineProjection_diagonal_simple_top μ k hgap
  have hv0 : v t = (fun j => if j = k then 1 else 0) := by
    funext j
    simp [v, hP0, Matrix.diagonal_apply]
  have hw0 : w t = μ k := by
    simp [w, hP0, hdiag, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hn : ∀ᶠ s in 𝓝 t, v s k ≠ 0 :=
    (hv k).continuousAt.eventually_ne (by simp [hv0])
  refine ⟨v,w,hv,hw,hv0,hw0,?_⟩
  filter_upwards [hPe, hn, hA.continuousAt.eventually
    (isOpen_interior.mem_nhds hdom)] with s hs hns hds
  change smoothTopLineGerm hdom (A s) = topLineProjection (A s) at hs
  refine ⟨by simp only [w, P, hs], fun h => hns (congrFun h k), ?_⟩
  simpa only [v,w,P,hs] using topLineProjection_column_eigen hds k

/-- Normalizing the actual projector column gives a smooth unit top
 eigenvector germ, with its eigenvalue tied to the canonical trace function. -/
theorem exists_smooth_unit_top_eigenpair_germ
    {A : ℝ → Mat} {t : ℝ} {μ : Fin 3 → ℝ} (k : Fin 3)
    (hA : ContDiffAt ℝ ∞ A t) (hdiag : A t = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : A t ∈ simpleTopProjectionDomain) :
    ∃ (u : ℝ → Fin 3 → ℝ) (w : ℝ → ℝ),
      (∀ j, ContDiffAt ℝ ∞ (fun s => u s j) t) ∧ ContDiffAt ℝ ∞ w t ∧
      u t = (fun j => if j = k then 1 else 0) ∧ w t = μ k ∧
      ∀ᶠ s in 𝓝 t,
        w s = Matrix.trace (A s * topLineProjection (A s)) ∧
        (∑ j, (u s j) ^ 2) = 1 ∧ A s *ᵥ u s = w s • u s := by
  classical
  obtain ⟨v,w,hv,hw,hv0,hw0,he⟩ := exists_smooth_eigenpair_germ k hA hdiag hgap hdom
  let q := fun s => ∑ j, (v s j) ^ 2
  let d := fun s => Real.sqrt (q s)
  let u := fun s j => v s j / d s
  have hq : ContDiffAt ℝ ∞ q t := by
    apply ContDiffAt.sum
    intro j _
    exact (hv j).pow 2
  have hq0 : q t = 1 := by simp [q,hv0]
  have hd : ContDiffAt ℝ ∞ d t :=
    (Real.contDiffAt_sqrt (show q t ≠ 0 by rw [hq0]; norm_num)).comp t hq
  have hd0 : d t = 1 := by simp [d,hq0]
  have hu (j) : ContDiffAt ℝ ∞ (fun s => u s j) t :=
    (hv j).div hd (by rw [hd0]; norm_num)
  have hu0 : u t = (fun j => if j = k then 1 else 0) := by
    funext j
    simp [u,hd0,hv0]
  refine ⟨u,w,hu,hw,hu0,hw0,?_⟩
  filter_upwards [he, hd.continuousAt.eventually_ne
    (show d t ≠ 0 by rw [hd0]; norm_num)] with s hs hds
  refine ⟨hs.1,?_,?_⟩
  · have hsum : 0 ≤ q s := Finset.sum_nonneg fun j _ => sq_nonneg (v s j)
    have hsq : d s ^ 2 = q s := Real.sq_sqrt hsum
    change (∑ j, (v s j / d s) ^ 2) = 1
    simp only [div_pow,← Finset.sum_div]
    change q s / d s ^ 2 = 1
    rw [← hsq]
    exact div_self (pow_ne_zero 2 hds)
  · have hu' : u s = (d s)⁻¹ • v s := by
      funext j
      simp [u,div_eq_mul_inv,mul_comm]
    rw [hu',Matrix.mulVec_smul,hs.2.2]
    simp only [smul_smul,mul_comm]

end RicciFlow.VolumeDichotomy
