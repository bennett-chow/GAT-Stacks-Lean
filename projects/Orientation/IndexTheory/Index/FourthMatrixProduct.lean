import IndexTheory.Index.ThirdMatrixProduct

/-! Genuine fixed-smooth ordered fourth matrix products, with all sixteen
subset terms and one uniform coefficient constant before the input.
No rough mixed-partial commutation, rough multiplier or H5 result is asserted. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.FourthMatrixProduct
open MeasureTheory Set
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev directional (v : E) (u : E → F) : E → F := fun x => fderiv ℝ u x v

/-- The old eight ordered v,w,t jets, followed by the outer r derivative
of each of those exact eight jets. No permutation of derivatives is used. -/
abbrev orderedJets (v w t r : E) (u : E → F) : Fin 16 → E → F :=
  ![u,
    directional v u,
    directional w u,
    directional t u,
    directional w (directional v u),
    directional t (directional v u),
    directional t (directional w u),
    directional t (directional w (directional v u)),
    directional r (u),
    directional r (directional v u),
    directional r (directional w u),
    directional r (directional t u),
    directional r (directional w (directional v u)),
    directional r (directional t (directional v u)),
    directional r (directional t (directional w u)),
    directional r (directional t (directional w (directional v u)))]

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

private theorem oldJet_contDiff {u : E → F} (hu : ContDiff ℝ ∞ u)
    (v w t : E) (i : Fin 8) : ContDiff ℝ ∞ (ThirdMatrixProduct.orderedJets v w t u i) := by
  fin_cases i
  · exact hu
  · exact (directional_contDiff hu v)
  · exact (directional_contDiff hu w)
  · exact (directional_contDiff hu t)
  · exact (directional_contDiff (directional_contDiff hu v) w)
  · exact (directional_contDiff (directional_contDiff hu v) t)
  · exact (directional_contDiff (directional_contDiff hu w) t)
  · exact (directional_contDiff (directional_contDiff (directional_contDiff hu v) w) t)

private theorem oldJet_compact {u : E → F} (hu : HasCompactSupport u)
    (v w t : E) (i : Fin 8) : HasCompactSupport (ThirdMatrixProduct.orderedJets v w t u i) := by
  fin_cases i
  · exact hu
  · exact (hu.fderiv_apply ℝ v)
  · exact (hu.fderiv_apply ℝ w)
  · exact (hu.fderiv_apply ℝ t)
  · exact ((hu.fderiv_apply ℝ v).fderiv_apply ℝ w)
  · exact ((hu.fderiv_apply ℝ v).fderiv_apply ℝ t)
  · exact ((hu.fderiv_apply ℝ w).fderiv_apply ℝ t)
  · exact (((hu.fderiv_apply ℝ v).fderiv_apply ℝ w).fderiv_apply ℝ t)

/-- All sixteen ordered Leibniz terms: v innermost, then w, then t, then r.
The coefficient and input receive complementary subsets with their inherited order. -/
theorem fourth_product_rule {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v w t r x : E) :
    directional r (directional t (directional w (directional v (fun y => B y (u y))))) x =
      (B) x ((directional r (directional t (directional w (directional v u)))) x) +
      (directional r (B)) x ((directional t (directional w (directional v u))) x) +
      (directional t B) x ((directional r (directional w (directional v u))) x) +
      (directional r (directional t B)) x ((directional w (directional v u)) x) +
      (directional w B) x ((directional r (directional t (directional v u))) x) +
      (directional r (directional w B)) x ((directional t (directional v u)) x) +
      (directional t (directional w B)) x ((directional r (directional v u)) x) +
      (directional r (directional t (directional w B))) x ((directional v u) x) +
      (directional v B) x ((directional r (directional t (directional w u))) x) +
      (directional r (directional v B)) x ((directional t (directional w u)) x) +
      (directional t (directional v B)) x ((directional r (directional w u)) x) +
      (directional r (directional t (directional v B))) x ((directional w u) x) +
      (directional w (directional v B)) x ((directional r (directional t u)) x) +
      (directional r (directional w (directional v B))) x ((directional t u) x) +
      (directional t (directional w (directional v B))) x ((directional r (u)) x) +
      (directional r (directional t (directional w (directional v B)))) x ((u) x) := by
  have hB0 : ContDiff ℝ ∞ (B) := oldJet_contDiff hB v w t (0 : Fin 8)
  have hu0 : ContDiff ℝ ∞ (u) := oldJet_contDiff hu v w t (0 : Fin 8)
  have hB1 : ContDiff ℝ ∞ (directional v B) := oldJet_contDiff hB v w t (1 : Fin 8)
  have hu1 : ContDiff ℝ ∞ (directional v u) := oldJet_contDiff hu v w t (1 : Fin 8)
  have hB2 : ContDiff ℝ ∞ (directional w B) := oldJet_contDiff hB v w t (2 : Fin 8)
  have hu2 : ContDiff ℝ ∞ (directional w u) := oldJet_contDiff hu v w t (2 : Fin 8)
  have hB3 : ContDiff ℝ ∞ (directional t B) := oldJet_contDiff hB v w t (3 : Fin 8)
  have hu3 : ContDiff ℝ ∞ (directional t u) := oldJet_contDiff hu v w t (3 : Fin 8)
  have hB4 : ContDiff ℝ ∞ (directional w (directional v B)) := oldJet_contDiff hB v w t (4 : Fin 8)
  have hu4 : ContDiff ℝ ∞ (directional w (directional v u)) := oldJet_contDiff hu v w t (4 : Fin 8)
  have hB5 : ContDiff ℝ ∞ (directional t (directional v B)) := oldJet_contDiff hB v w t (5 : Fin 8)
  have hu5 : ContDiff ℝ ∞ (directional t (directional v u)) := oldJet_contDiff hu v w t (5 : Fin 8)
  have hB6 : ContDiff ℝ ∞ (directional t (directional w B)) := oldJet_contDiff hB v w t (6 : Fin 8)
  have hu6 : ContDiff ℝ ∞ (directional t (directional w u)) := oldJet_contDiff hu v w t (6 : Fin 8)
  have hB7 : ContDiff ℝ ∞ (directional t (directional w (directional v B))) := oldJet_contDiff hB v w t (7 : Fin 8)
  have hu7 : ContDiff ℝ ∞ (directional t (directional w (directional v u))) := oldJet_contDiff hu v w t (7 : Fin 8)
  have he : directional t (directional w (directional v (fun y => B y (u y)))) = fun x =>
      (B) x ((directional t (directional w (directional v u))) x) +
      (directional t B) x ((directional w (directional v u)) x) +
      (directional w B) x ((directional t (directional v u)) x) +
      (directional t (directional w B)) x ((directional v u) x) +
      (directional v B) x ((directional t (directional w u)) x) +
      (directional t (directional v B)) x ((directional w u) x) +
      (directional w (directional v B)) x ((directional t u) x) +
      (directional t (directional w (directional v B))) x ((u) x) :=
    funext (ThirdMatrixProduct.third_product_rule hB hu v w t)
  rw [he,
    directional_add (((((((hB0.clm_apply hu7).add (hB3.clm_apply hu4)).add (hB2.clm_apply hu5)).add (hB6.clm_apply hu1)).add (hB1.clm_apply hu6)).add (hB5.clm_apply hu2)).add (hB4.clm_apply hu3)) (hB7.clm_apply hu0),
    directional_add ((((((hB0.clm_apply hu7).add (hB3.clm_apply hu4)).add (hB2.clm_apply hu5)).add (hB6.clm_apply hu1)).add (hB1.clm_apply hu6)).add (hB5.clm_apply hu2)) (hB4.clm_apply hu3),
    directional_add (((((hB0.clm_apply hu7).add (hB3.clm_apply hu4)).add (hB2.clm_apply hu5)).add (hB6.clm_apply hu1)).add (hB1.clm_apply hu6)) (hB5.clm_apply hu2),
    directional_add ((((hB0.clm_apply hu7).add (hB3.clm_apply hu4)).add (hB2.clm_apply hu5)).add (hB6.clm_apply hu1)) (hB1.clm_apply hu6),
    directional_add (((hB0.clm_apply hu7).add (hB3.clm_apply hu4)).add (hB2.clm_apply hu5)) (hB6.clm_apply hu1),
    directional_add ((hB0.clm_apply hu7).add (hB3.clm_apply hu4)) (hB2.clm_apply hu5),
    directional_add (hB0.clm_apply hu7) (hB3.clm_apply hu4),
    directional_apply hB0 hu7,
    directional_apply hB3 hu4,
    directional_apply hB2 hu5,
    directional_apply hB6 hu1,
    directional_apply hB1 hu6,
    directional_apply hB5 hu2,
    directional_apply hB4 hu3,
    directional_apply hB7 hu0]
  simp only
  abel

/-- Compact smooth coefficients yield a common global bound for every ordered
coefficient jet. Eight existing first-jet estimates avoid derivative reordering. -/
theorem exists_fourthJet_bound (B : E → F →L[ℝ] G)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (v w t r : E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x i, ‖orderedJets v w t r B i x‖ ≤ K := by
  classical
  choose K hK hb using fun i : Fin 8 => ZeroOrderH1.exists_matrix_firstJet_bound
    (ThirdMatrixProduct.orderedJets v w t B i) (oldJet_contDiff hB v w t i)
    (oldJet_compact hBc v w t i) r
  have hk (i : Fin 8) : K i ≤ ∑ j, K j :=
    Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), fun x i => ?_⟩
  fin_cases i
  · exact ((hb 0 x).1).trans (hk 0)
  · exact ((hb 1 x).1).trans (hk 1)
  · exact ((hb 2 x).1).trans (hk 2)
  · exact ((hb 3 x).1).trans (hk 3)
  · exact ((hb 4 x).1).trans (hk 4)
  · exact ((hb 5 x).1).trans (hk 5)
  · exact ((hb 6 x).1).trans (hk 6)
  · exact ((hb 7 x).1).trans (hk 7)
  · exact ((hb 0 x).2).trans (hk 0)
  · exact ((hb 1 x).2).trans (hk 1)
  · exact ((hb 2 x).2).trans (hk 2)
  · exact ((hb 3 x).2).trans (hk 3)
  · exact ((hb 4 x).2).trans (hk 4)
  · exact ((hb 5 x).2).trans (hk 5)
  · exact ((hb 6 x).2).trans (hk 6)
  · exact ((hb 7 x).2).trans (hk 7)
private theorem apply_norm_le {A : F →L[ℝ] G} {K : ℝ} (h : ‖A‖ ≤ K) (y : F) :
    ‖A y‖ ≤ K * ‖y‖ :=
  (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg y))

/-- The pointwise sixteen-term bound retains every actual input jet. -/
theorem norm_fourth_product_le {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v w t r : E) {K : ℝ}
    (hbound : ∀ x i, ‖orderedJets v w t r B i x‖ ≤ K) (x : E) :
    ‖directional r (directional t (directional w (directional v (fun y => B y (u y))))) x‖ ≤
      K * ∑ i : Fin 16, ‖orderedJets v w t r u i x‖ := by
  let terms : Fin 16 → G :=
    ![orderedJets v w t r B 0 x (orderedJets v w t r u 15 x),
      orderedJets v w t r B 8 x (orderedJets v w t r u 7 x),
      orderedJets v w t r B 3 x (orderedJets v w t r u 12 x),
      orderedJets v w t r B 11 x (orderedJets v w t r u 4 x),
      orderedJets v w t r B 2 x (orderedJets v w t r u 13 x),
      orderedJets v w t r B 10 x (orderedJets v w t r u 5 x),
      orderedJets v w t r B 6 x (orderedJets v w t r u 9 x),
      orderedJets v w t r B 14 x (orderedJets v w t r u 1 x),
      orderedJets v w t r B 1 x (orderedJets v w t r u 14 x),
      orderedJets v w t r B 9 x (orderedJets v w t r u 6 x),
      orderedJets v w t r B 5 x (orderedJets v w t r u 10 x),
      orderedJets v w t r B 13 x (orderedJets v w t r u 2 x),
      orderedJets v w t r B 4 x (orderedJets v w t r u 11 x),
      orderedJets v w t r B 12 x (orderedJets v w t r u 3 x),
      orderedJets v w t r B 7 x (orderedJets v w t r u 8 x),
      orderedJets v w t r B 15 x (orderedJets v w t r u 0 x)]
  let perm : Fin 16 → Fin 16 := ![15,7,12,4,13,5,9,1,14,6,10,2,11,3,8,0]
  have he : directional r (directional t (directional w (directional v (fun y => B y (u y))))) x =
      ∑ i : Fin 16, terms i := by
    rw [fourth_product_rule hB hu]
    simp only [terms,orderedJets,Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero]
    abel
  have ht (i : Fin 16) : ‖terms i‖ ≤ K * ‖orderedJets v w t r u (perm i) x‖ := by
    fin_cases i
    · exact apply_norm_le (hbound x 0) _
    · exact apply_norm_le (hbound x 8) _
    · exact apply_norm_le (hbound x 3) _
    · exact apply_norm_le (hbound x 11) _
    · exact apply_norm_le (hbound x 2) _
    · exact apply_norm_le (hbound x 10) _
    · exact apply_norm_le (hbound x 6) _
    · exact apply_norm_le (hbound x 14) _
    · exact apply_norm_le (hbound x 1) _
    · exact apply_norm_le (hbound x 9) _
    · exact apply_norm_le (hbound x 5) _
    · exact apply_norm_le (hbound x 13) _
    · exact apply_norm_le (hbound x 4) _
    · exact apply_norm_le (hbound x 12) _
    · exact apply_norm_le (hbound x 7) _
    · exact apply_norm_le (hbound x 15) _
  rw [he]
  apply (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ht i).trans_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  exact (Equiv.ofBijective perm (by decide)).sum_comp
    (fun i : Fin 16 => ‖orderedJets v w t r u i x‖)

/-- The sixteen-term pointwise estimate gives the ordinary L2 norm estimate on
actual Lp classes. The coefficient bound is supplied only at this intermediate step. -/
theorem fourth_product_toLp_le [MeasurableSpace E] {μ : Measure E}
    {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B) (v w t r : E)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ x i, ‖orderedJets v w t r B i x‖ ≤ K)
    {u : E → F} (hu : ContDiff ℝ ∞ u)
    (hj : ∀ i, MemLp (orderedJets v w t r u i) 2 μ)
    (hp : MemLp (directional r (directional t (directional w (directional v (fun y => B y (u y)))))) 2 μ) :
    ‖hp.toLp _‖ ≤ K * ∑ i : Fin 16, ‖(hj i).toLp (orderedJets v w t r u i)‖ := by
  have hbnd (x : E) :
      ‖directional r (directional t (directional w (directional v (fun y => B y (u y))))) x‖ ≤
        K * (‖orderedJets v w t r u 0 x‖ + ∑ i : Fin 15, ‖orderedJets v w t r u i.succ x‖) := by
    simpa only [Fin.sum_univ_succ] using norm_fourth_product_le hB hu v w t r hbound x
  have hh := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum hK hp
    (hj 0) (fun i : Fin 15 => hj i.succ) hbnd
  simpa only [Fin.sum_univ_succ] using hh

/-- Compactness of the coefficient alone gives output integrability for every
smooth input; no output MemLp or norm bound is an assumption. -/
theorem fourth_product_memLp [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v w t r : E) :
    MemLp (directional r (directional t (directional w (directional v (fun y => B y (u y)))))) 2 μ := by
  have hc : HasCompactSupport (fun y => B y (u y)) := by
    apply hBc.mono
    intro x hx
    change B x (u x) ≠ 0 at hx
    change B x ≠ 0
    intro hz
    exact hx (by rw [hz]; rfl)
  exact (directional_contDiff (directional_contDiff (directional_contDiff (directional_contDiff
    (hB.clm_apply hu) v) w) t) r).continuous.memLp_of_hasCompactSupport
      ((((hc.fderiv_apply ℝ v).fderiv_apply ℝ w).fderiv_apply ℝ t).fderiv_apply ℝ r)

/-- Every one of the sixteen actual jets of a smooth compact input is an L2
function for the same measure. This is useful for original cutoff coordinates. -/
theorem orderedJets_memLp [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {u : E → F} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (v w t r : E) (i : Fin 16) : MemLp (orderedJets v w t r u i) 2 μ := by
  fin_cases i
  · exact (oldJet_contDiff hu v w t (0 : Fin 8)).continuous.memLp_of_hasCompactSupport (oldJet_compact huc v w t (0 : Fin 8))
  · exact (oldJet_contDiff hu v w t (1 : Fin 8)).continuous.memLp_of_hasCompactSupport (oldJet_compact huc v w t (1 : Fin 8))
  · exact (oldJet_contDiff hu v w t (2 : Fin 8)).continuous.memLp_of_hasCompactSupport (oldJet_compact huc v w t (2 : Fin 8))
  · exact (oldJet_contDiff hu v w t (3 : Fin 8)).continuous.memLp_of_hasCompactSupport (oldJet_compact huc v w t (3 : Fin 8))
  · exact (oldJet_contDiff hu v w t (4 : Fin 8)).continuous.memLp_of_hasCompactSupport (oldJet_compact huc v w t (4 : Fin 8))
  · exact (oldJet_contDiff hu v w t (5 : Fin 8)).continuous.memLp_of_hasCompactSupport (oldJet_compact huc v w t (5 : Fin 8))
  · exact (oldJet_contDiff hu v w t (6 : Fin 8)).continuous.memLp_of_hasCompactSupport (oldJet_compact huc v w t (6 : Fin 8))
  · exact (oldJet_contDiff hu v w t (7 : Fin 8)).continuous.memLp_of_hasCompactSupport (oldJet_compact huc v w t (7 : Fin 8))
  · exact (directional_contDiff (oldJet_contDiff hu v w t (0 : Fin 8)) r).continuous.memLp_of_hasCompactSupport ((oldJet_compact huc v w t (0 : Fin 8)).fderiv_apply ℝ r)
  · exact (directional_contDiff (oldJet_contDiff hu v w t (1 : Fin 8)) r).continuous.memLp_of_hasCompactSupport ((oldJet_compact huc v w t (1 : Fin 8)).fderiv_apply ℝ r)
  · exact (directional_contDiff (oldJet_contDiff hu v w t (2 : Fin 8)) r).continuous.memLp_of_hasCompactSupport ((oldJet_compact huc v w t (2 : Fin 8)).fderiv_apply ℝ r)
  · exact (directional_contDiff (oldJet_contDiff hu v w t (3 : Fin 8)) r).continuous.memLp_of_hasCompactSupport ((oldJet_compact huc v w t (3 : Fin 8)).fderiv_apply ℝ r)
  · exact (directional_contDiff (oldJet_contDiff hu v w t (4 : Fin 8)) r).continuous.memLp_of_hasCompactSupport ((oldJet_compact huc v w t (4 : Fin 8)).fderiv_apply ℝ r)
  · exact (directional_contDiff (oldJet_contDiff hu v w t (5 : Fin 8)) r).continuous.memLp_of_hasCompactSupport ((oldJet_compact huc v w t (5 : Fin 8)).fderiv_apply ℝ r)
  · exact (directional_contDiff (oldJet_contDiff hu v w t (6 : Fin 8)) r).continuous.memLp_of_hasCompactSupport ((oldJet_compact huc v w t (6 : Fin 8)).fderiv_apply ℝ r)
  · exact (directional_contDiff (oldJet_contDiff hu v w t (7 : Fin 8)) r).continuous.memLp_of_hasCompactSupport ((oldJet_compact huc v w t (7 : Fin 8)).fderiv_apply ℝ r)

/-- A single constant is produced before the input function. Coefficient bounds
and output integrability are derived from actual smooth compact data. -/
theorem exists_uniform_fourth_product_bound [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (v w t r : E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → F) (hu : ContDiff ℝ ∞ u)
      (hj : ∀ i, MemLp (orderedJets v w t r u i) 2 μ),
      ‖(fourth_product_memLp (μ := μ) hB hBc hu v w t r).toLp _‖ ≤
        K * ∑ i : Fin 16, ‖(hj i).toLp (orderedJets v w t r u i)‖ := by
  obtain ⟨K,hK,hbound⟩ := exists_fourthJet_bound B hB hBc v w t r
  exact ⟨K,hK,fun u hu hj => fourth_product_toLp_le hB v w t r hK hbound hu hj
    (fourth_product_memLp (μ := μ) hB hBc hu v w t r)⟩

/-- One uniform constant for a finite family of fixed compact matrix fields and
ordered directions, chosen before every input family. Every Leibniz jet remains
in the finite sum and all output L2 classes are genuinely constructed. -/
theorem exists_uniform_finite_fourth_product_bound
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {J : Type*} [Fintype J]
    (B : J → E → F →L[ℝ] G) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hBc : ∀ j, HasCompactSupport (B j)) (v w t r : J → E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : J → E → F) (hu : ∀ j, ContDiff ℝ ∞ (u j))
      (hj : ∀ j i, MemLp (orderedJets (v j) (w j) (t j) (r j) (u j) i) 2 μ),
      (∑ j, ‖(fourth_product_memLp (μ := μ) (hB j) (hBc j) (hu j) (v j) (w j) (t j) (r j)).toLp _‖) ≤
        K * ∑ j, ∑ i : Fin 16, ‖(hj j i).toLp (orderedJets (v j) (w j) (t j) (r j) (u j) i)‖ := by
  classical
  choose K hK hbound using fun j => exists_uniform_fourth_product_bound
    (μ := μ) (B j) (hB j) (hBc j) (v j) (w j) (t j) (r j)
  refine ⟨∑ j, K j, Finset.sum_nonneg fun j _ => hK j, fun u hu hj => ?_⟩
  calc
    _ ≤ ∑ j, K j * ∑ i : Fin 16,
        ‖(hj j i).toLp (orderedJets (v j) (w j) (t j) (r j) (u j) i)‖ :=
      Finset.sum_le_sum fun j _ => hbound j (u j) (hu j) (hj j)
    _ ≤ ∑ j, (∑ k, K k) * ∑ i : Fin 16,
        ‖(hj j i).toLp (orderedJets (v j) (w j) (t j) (r j) (u j) i)‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hK k) (Finset.mem_univ j))
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end IndexTheory.Index.FourthMatrixProduct
