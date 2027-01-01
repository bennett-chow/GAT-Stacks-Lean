import IndexTheory.Index.SecondMatrixProduct

/-! Ordered third product calculus for genuine compact smooth matrix fields.
The eight rough input jets keep their derivative order; no Hilbert structure,
completeness or weak derivative realization is assumed. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.ThirdMatrixProduct
open MeasureTheory Set
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Literal directional differentiation, with the direction outside the input expression. -/
abbrev directional (v : E) (u : E → F) : E → F := fun x => fderiv ℝ u x v

/-- The eight input jets in the ordered third Leibniz rule: value; v,w,t;
w-after-v, t-after-v, t-after-w; t-after-w-after-v. -/
abbrev orderedJets (v w t : E) (u : E → F) : Fin 8 → E → F :=
  ![u, directional v u, directional w u, directional t u,
    directional w (directional v u), directional t (directional v u),
    directional t (directional w u), directional t (directional w (directional v u))]

private theorem directional_contDiff {u : E → F} (hu : ContDiff ℝ ∞ u) (v : E) :
    ContDiff ℝ ∞ (directional v u) :=
  (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem directional_add {u r : E → F} (hu : ContDiff ℝ ∞ u)
    (hr : ContDiff ℝ ∞ r) (v : E) :
    directional v (fun x => u x + r x) = fun x => directional v u x + directional v r x := by
  funext x
  exact congrArg (fun A : E →L[ℝ] F => A v)
    (fderiv_fun_add (hu.differentiable (by simp) x) (hr.differentiable (by simp) x))

private theorem directional_apply {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v : E) :
    directional v (fun x => B x (u x)) = fun x =>
      B x (directional v u x) + directional v B x (u x) := by
  funext x
  change fderiv ℝ (fun y => B y (u y)) x v = _
  rw [fderiv_clm_apply (hB.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  rfl

/-- All eight actual terms, with v innermost, then w, then t. In particular
no mixed derivative of the rough input is commuted or dropped. -/
theorem third_product_rule {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v w t x : E) :
    directional t (directional w (directional v (fun y => B y (u y)))) x =
      B x (directional t (directional w (directional v u)) x) +
      directional t B x (directional w (directional v u) x) +
      directional w B x (directional t (directional v u) x) +
      directional t (directional w B) x (directional v u x) +
      directional v B x (directional t (directional w u) x) +
      directional t (directional v B) x (directional w u x) +
      directional w (directional v B) x (directional t u x) +
      directional t (directional w (directional v B)) x (u x) := by
  have huv := directional_contDiff hu v
  have huw := directional_contDiff hu w
  have huvw := directional_contDiff huv w
  have hBv := directional_contDiff hB v
  have hBw := directional_contDiff hB w
  have hBvw := directional_contDiff hBv w
  have he : directional w (directional v (fun y => B y (u y))) = fun z =>
      B z (directional w (directional v u) z) +
      directional w B z (directional v u z) +
      directional v B z (directional w u z) +
      directional w (directional v B) z (u z) :=
    funext (SecondMatrixProduct.second_product_rule hB hu v w)
  rw [he, directional_add (((hB.clm_apply huvw).add (hBw.clm_apply huv)).add
    (hBv.clm_apply huw)) (hBvw.clm_apply hu),
    directional_add ((hB.clm_apply huvw).add (hBw.clm_apply huv)) (hBv.clm_apply huw),
    directional_add (hB.clm_apply huvw) (hBw.clm_apply huv),
    directional_apply hB huvw, directional_apply hBw huv,
    directional_apply hBv huw, directional_apply hBvw hu]
  simp only
  abel

/-- Smooth compact coefficient data produces one bound for all eight coefficient
jets, independently of the input function. -/
theorem exists_thirdJet_bound (B : E → F →L[ℝ] G)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (v w t : E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x i, ‖orderedJets v w t B i x‖ ≤ K := by
  obtain ⟨K₀,hK₀,h₀⟩ := SecondMatrixProduct.exists_secondJet_bound B hB hBc w t
  obtain ⟨K₁,hK₁,h₁⟩ := SecondMatrixProduct.exists_secondJet_bound
    (directional v B) (directional_contDiff hB v) (hBc.fderiv_apply ℝ v) w t
  refine ⟨K₀+K₁,add_nonneg hK₀ hK₁,fun x i => ?_⟩
  fin_cases i
  · exact (h₀ x).1.trans (le_add_of_nonneg_right hK₁)
  · exact (h₁ x).1.trans (le_add_of_nonneg_left hK₀)
  · exact (h₀ x).2.1.trans (le_add_of_nonneg_right hK₁)
  · exact (h₀ x).2.2.1.trans (le_add_of_nonneg_right hK₁)
  · exact (h₁ x).2.1.trans (le_add_of_nonneg_left hK₀)
  · exact (h₁ x).2.2.1.trans (le_add_of_nonneg_left hK₀)
  · exact (h₀ x).2.2.2.trans (le_add_of_nonneg_right hK₁)
  · exact (h₁ x).2.2.2.trans (le_add_of_nonneg_left hK₀)

private theorem apply_norm_le {A : F →L[ℝ] G} {K : ℝ} (h : ‖A‖ ≤ K) (y : F) :
    ‖A y‖ ≤ K * ‖y‖ :=
  (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg y))

/-- The genuine pointwise eight-term estimate. Its finite sum retains every
input jet, so no unstated derivative bound is hidden in this step. -/
theorem norm_third_product_le {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v w t : E) {K : ℝ}
    (hbound : ∀ x i, ‖orderedJets v w t B i x‖ ≤ K) (x : E) :
    ‖directional t (directional w (directional v (fun y => B y (u y)))) x‖ ≤
      K * ∑ i : Fin 8, ‖orderedJets v w t u i x‖ := by
  let terms : Fin 8 → G :=
    ![B x (orderedJets v w t u 7 x), orderedJets v w t B 3 x (orderedJets v w t u 4 x),
      orderedJets v w t B 2 x (orderedJets v w t u 5 x),
      orderedJets v w t B 6 x (orderedJets v w t u 1 x),
      orderedJets v w t B 1 x (orderedJets v w t u 6 x),
      orderedJets v w t B 5 x (orderedJets v w t u 2 x),
      orderedJets v w t B 4 x (orderedJets v w t u 3 x),
      orderedJets v w t B 7 x (u x)]
  let perm : Fin 8 → Fin 8 := ![7,4,5,1,6,2,3,0]
  have he : directional t (directional w (directional v (fun y => B y (u y)))) x =
      ∑ i : Fin 8, terms i := by
    rw [third_product_rule hB hu]
    simp only [terms,orderedJets,Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero]
    abel
  have ht (i : Fin 8) : ‖terms i‖ ≤ K * ‖orderedJets v w t u (perm i) x‖ := by
    fin_cases i
    · exact apply_norm_le (hbound x 0) _
    · exact apply_norm_le (hbound x 3) _
    · exact apply_norm_le (hbound x 2) _
    · exact apply_norm_le (hbound x 6) _
    · exact apply_norm_le (hbound x 1) _
    · exact apply_norm_le (hbound x 5) _
    · exact apply_norm_le (hbound x 4) _
    · exact apply_norm_le (hbound x 7) _
  rw [he]
  apply (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ht i).trans_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  exact (Equiv.ofBijective perm (by decide)).sum_comp
    (fun i : Fin 8 => ‖orderedJets v w t u i x‖)

/-- The eight-term pointwise estimate gives the ordinary L2 norm estimate on
actual Lp classes. The coefficient bound is supplied only at this intermediate step. -/
theorem third_product_toLp_le [MeasurableSpace E] {μ : Measure E}
    {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B) (v w t : E)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ x i, ‖orderedJets v w t B i x‖ ≤ K)
    {u : E → F} (hu : ContDiff ℝ ∞ u)
    (hj : ∀ i, MemLp (orderedJets v w t u i) 2 μ)
    (hp : MemLp (directional t (directional w (directional v (fun y => B y (u y))))) 2 μ) :
    ‖hp.toLp _‖ ≤ K * ∑ i : Fin 8, ‖(hj i).toLp (orderedJets v w t u i)‖ := by
  have hbnd (x : E) :
      ‖directional t (directional w (directional v (fun y => B y (u y)))) x‖ ≤
        K * (‖orderedJets v w t u 0 x‖ + ∑ i : Fin 7, ‖orderedJets v w t u i.succ x‖) := by
    simpa only [Fin.sum_univ_succ] using norm_third_product_le hB hu v w t hbound x
  have hh := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum hK hp
    (hj 0) (fun i : Fin 7 => hj i.succ) hbnd
  simpa only [Fin.sum_univ_succ] using hh

/-- Compactness of the coefficient alone gives output integrability for every
smooth input; no output MemLp or norm bound is an assumption. -/
theorem third_product_memLp [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v w t : E) :
    MemLp (directional t (directional w (directional v (fun y => B y (u y))))) 2 μ := by
  have hc : HasCompactSupport (fun y => B y (u y)) := by
    apply hBc.mono
    intro x hx
    change B x (u x) ≠ 0 at hx
    change B x ≠ 0
    intro hz
    exact hx (by rw [hz]; rfl)
  exact (directional_contDiff (directional_contDiff (directional_contDiff
    (hB.clm_apply hu) v) w) t).continuous.memLp_of_hasCompactSupport
      (((hc.fderiv_apply ℝ v).fderiv_apply ℝ w).fderiv_apply ℝ t)

/-- Every one of the eight actual jets of a smooth compact input is an L2
function for the same measure. This is useful for original cutoff coordinates. -/
theorem orderedJets_memLp [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {u : E → F} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (v w t : E) (i : Fin 8) : MemLp (orderedJets v w t u i) 2 μ := by
  have hv := directional_contDiff hu v
  have hw := directional_contDiff hu w
  have ht := directional_contDiff hu t
  have hvw := directional_contDiff hv w
  have hvt := directional_contDiff hv t
  have hwt := directional_contDiff hw t
  have hvwt := directional_contDiff hvw t
  fin_cases i
  · exact hu.continuous.memLp_of_hasCompactSupport huc
  · exact hv.continuous.memLp_of_hasCompactSupport (huc.fderiv_apply ℝ v)
  · exact hw.continuous.memLp_of_hasCompactSupport (huc.fderiv_apply ℝ w)
  · exact ht.continuous.memLp_of_hasCompactSupport (huc.fderiv_apply ℝ t)
  · exact hvw.continuous.memLp_of_hasCompactSupport ((huc.fderiv_apply ℝ v).fderiv_apply ℝ w)
  · exact hvt.continuous.memLp_of_hasCompactSupport ((huc.fderiv_apply ℝ v).fderiv_apply ℝ t)
  · exact hwt.continuous.memLp_of_hasCompactSupport ((huc.fderiv_apply ℝ w).fderiv_apply ℝ t)
  · exact hvwt.continuous.memLp_of_hasCompactSupport
      (((huc.fderiv_apply ℝ v).fderiv_apply ℝ w).fderiv_apply ℝ t)

/-- A single constant is produced before the input function. Coefficient bounds
and output integrability are derived from actual smooth compact data. -/
theorem exists_uniform_third_product_bound [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (v w t : E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → F) (hu : ContDiff ℝ ∞ u)
      (hj : ∀ i, MemLp (orderedJets v w t u i) 2 μ),
      ‖(third_product_memLp (μ := μ) hB hBc hu v w t).toLp _‖ ≤
        K * ∑ i : Fin 8, ‖(hj i).toLp (orderedJets v w t u i)‖ := by
  obtain ⟨K,hK,hbound⟩ := exists_thirdJet_bound B hB hBc v w t
  exact ⟨K,hK,fun u hu hj => third_product_toLp_le hB v w t hK hbound hu hj
    (third_product_memLp (μ := μ) hB hBc hu v w t)⟩

/-- One uniform constant for a finite family of fixed compact matrix fields and
ordered directions, chosen before every input family. Every Leibniz jet remains
in the finite sum and all output L2 classes are genuinely constructed. -/
theorem exists_uniform_finite_third_product_bound
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {J : Type*} [Fintype J]
    (B : J → E → F →L[ℝ] G) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hBc : ∀ j, HasCompactSupport (B j)) (v w t : J → E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : J → E → F) (hu : ∀ j, ContDiff ℝ ∞ (u j))
      (hj : ∀ j i, MemLp (orderedJets (v j) (w j) (t j) (u j) i) 2 μ),
      (∑ j, ‖(third_product_memLp (μ := μ) (hB j) (hBc j) (hu j) (v j) (w j) (t j)).toLp _‖) ≤
        K * ∑ j, ∑ i : Fin 8, ‖(hj j i).toLp (orderedJets (v j) (w j) (t j) (u j) i)‖ := by
  classical
  choose K hK hbound using fun j => exists_uniform_third_product_bound
    (μ := μ) (B j) (hB j) (hBc j) (v j) (w j) (t j)
  refine ⟨∑ j, K j, Finset.sum_nonneg fun j _ => hK j, fun u hu hj => ?_⟩
  calc
    _ ≤ ∑ j, K j * ∑ i : Fin 8,
        ‖(hj j i).toLp (orderedJets (v j) (w j) (t j) (u j) i)‖ :=
      Finset.sum_le_sum fun j _ => hbound j (u j) (hu j) (hj j)
    _ ≤ ∑ j, (∑ k, K k) * ∑ i : Fin 8,
        ‖(hj j i).toLp (orderedJets (v j) (w j) (t j) (u j) i)‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hK k) (Finset.mem_univ j))
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end IndexTheory.Index.ThirdMatrixProduct
