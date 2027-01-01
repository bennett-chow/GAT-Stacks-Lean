import IndexTheory.Analysis.TwoFormHeatUniformColumnExpansion3
import IndexTheory.Geometry.EtaEven3
import IndexTheory.Analysis.TwoFormEigenformSupBound3

/-!
# The two-form part of the heat diagonal of `B` on a closed three-manifold

* `exists_twoFormHeatKernel_diag_le3`: the diagonal two-form heat kernel satisfies
  `⟨K_t(p,p) b, b⟩ ≤ C t^{-3/2}` for `0 < t ≤ 1`, all `p` and `|b|² ≤ 2`, from the tracked
  centre-uniform column expansion `exists_uniform_twoFormHeatKernel_radial_column_expansion3`.
* `hasSum_evenSig_twoFormSlot3`: in the eigenbasis `φᵢ = (fᵢ, wᵢ)` of `B` on `Ω⁰ ⊕ Ω²`,
  `Σᵢ e^{-λᵢ² t} ⟨wᵢ(p), e⟩² = 2 ⟨K_t(p,p) e, e⟩` (Parseval for the heat evaluation adjoint).
* `exists_evenSig_twoForm_heatDiag_le3`: `Σᵢ e^{-λᵢ² t} |wᵢ(p)|² ≤ C t^{-3/2}`.
-/

noncomputable section

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

namespace HeatDiag

open Analysis DifferentialGeometry.Geometry.Curvature

/-! ### Metric fibres -/

section Fibre

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem fibre_inner_add_left (D : MetricFiberData V) (u v w : V) :
    D.inner (u + v) w = D.inner u w + D.inner v w := by
  simp only [MetricFiberData.inner_apply, map_add, LinearMap.add_apply]

theorem fibre_inner_sub_left (D : MetricFiberData V) (u v w : V) :
    D.inner (u - v) w = D.inner u w - D.inner v w := by
  simp only [MetricFiberData.inner_apply, map_sub, LinearMap.sub_apply]

theorem fibre_inner_smul_left (D : MetricFiberData V) (c : ℝ) (v w : V) :
    D.inner (c • v) w = c * D.inner v w := by
  simp only [MetricFiberData.inner_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem fibre_inner_smul_right (D : MetricFiberData V) (c : ℝ) (v w : V) :
    D.inner v (c • w) = c * D.inner v w := by
  simp only [MetricFiberData.inner_apply, map_smul, smul_eq_mul]

theorem fibre_inner_sum_left (D : MetricFiberData V) {ι : Type*} (s : Finset ι) (v : ι → V)
    (w : V) : D.inner (∑ i ∈ s, v i) w = ∑ i ∈ s, D.inner (v i) w := by
  simp only [MetricFiberData.inner_apply, map_sum, LinearMap.sum_apply]

/-- Cauchy–Schwarz for a fibre metric. -/
theorem fibre_inner_sq_le (D : MetricFiberData V) (v w : V) :
    D.inner v w ^ 2 ≤ D.inner v v * D.inner w w := by
  by_cases hw : D.inner w w = 0
  · rw [(D.inner_self_eq_zero_iff w).mp hw]
    simp [MetricFiberData.inner_apply]
  · have hpos : 0 < D.inner w w := lt_of_le_of_ne (D.inner_nonneg w) (Ne.symm hw)
    set s := D.inner v w / D.inner w w
    have h := D.inner_nonneg (v - s • w)
    have e : D.inner (v - s • w) (v - s • w) =
        D.inner v v - 2 * s * D.inner v w + s ^ 2 * D.inner w w := by
      simp only [MetricFiberData.inner_apply, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
      rw [D.symm w v]
      ring
    rw [e] at h
    have hs : s * D.inner w w = D.inner v w := div_mul_cancel₀ _ hw
    nlinarith

theorem le_of_sq_le_sq' {y z : ℝ} (hz : 0 ≤ z) (h : y ^ 2 ≤ z ^ 2) : y ≤ z := by
  nlinarith

/-- `|⟨v, w⟩| ≤ √(⟨v,v⟩ ⟨w,w⟩)` in the form used below. -/
theorem fibre_inner_le_of_le (D : MetricFiberData V) {v w : V} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : D.inner v v ≤ a ^ 2) (hw : D.inner w w ≤ b ^ 2) : D.inner v w ≤ a * b := by
  refine le_of_sq_le_sq' (mul_nonneg ha hb) ((fibre_inner_sq_le D v w).trans ?_)
  rw [mul_pow]
  exact mul_le_mul hv hw (D.inner_nonneg w) (sq_nonneg a)

/-- Every fibre metric has an orthonormal frame. -/
theorem exists_fibre_orthonormal (D : MetricFiberData V) :
    ∃ e : Fin (Module.finrank ℝ V) → V, (∀ k, D.inner (e k) (e k) = 1) ∧
      ∀ v, D.inner v v = ∑ k, D.inner v (e k) ^ 2 := by
  obtain ⟨L, hL⟩ := MetricFiberData.exists_metric_linearEquiv D
    (MetricFiberData.ofInnerProductSpace (F := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))))
    (by simp)
  refine ⟨fun k => L.symm (EuclideanSpace.single k 1), fun k => ?_, fun v => ?_⟩
  · rw [← hL, LinearEquiv.apply_symm_apply, MetricFiberData.ofInnerProductSpace_inner]
    simp
  · have hk : ∀ k, D.inner v (L.symm (EuclideanSpace.single k 1)) = L v k := fun k => by
      rw [← hL, LinearEquiv.apply_symm_apply, MetricFiberData.ofInnerProductSpace_inner,
        EuclideanSpace.inner_single_right]
      simp
    simp only [hk]
    rw [← hL, MetricFiberData.ofInnerProductSpace_inner, PiLp.inner_apply]
    simp [sq]

end Fibre

/-! ### The diagonal of the two-form heat kernel -/

section Diagonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **The two-form heat diagonal is `O(t^{-3/2})`.** -/
theorem exists_twoFormHeatKernel_diag_le3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ (p : M)
      (b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ), (twoFormMetricData g p).inner b b ≤ 2 →
        (twoFormMetricData g p).inner (twoFormHeatKernel3 g o t ht p p b) b ≤
          C * t ^ (-(3 : ℝ) / 2) := by
  choose U hU hcU A hA hexp using fun c : M =>
    exists_uniform_twoFormHeatKernel_radial_column_expansion3 g o c
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun c _ => Set.mem_iUnion.mpr ⟨c, hcU c⟩)
  set Amax := ∑ c ∈ s, A c with hAmax
  have hAmax0 : 0 ≤ Amax := Finset.sum_nonneg fun c _ => hA c
  set κ := (4 * Real.pi) ^ (-(3 : ℝ) / 2) with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
  refine ⟨2 * Amax + 14 * Amax * κ, by positivity, fun t ht ht1 p b hb => ?_⟩
  obtain ⟨c, hcs, hpc⟩ : ∃ c ∈ s, p ∈ U c := by
    have := hs (Set.mem_univ p)
    simp only [Set.mem_iUnion] at this
    obtain ⟨c, hc, hp⟩ := this
    exact ⟨c, hc, hp⟩
  have hAc : A c ≤ Amax := Finset.single_le_sum (fun c _ => hA c) hcs
  obtain ⟨hU6, hK⟩ := hexp c p hpc b hb
  have hK' := hK t ht ht1
  set D := twoFormMetricData g p
  set cv := ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
    ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j b p
  have hb2 : D.inner b b ≤ (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; exact hb
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 : D.inner (twoFormHeatKernel3 g o t ht p p b - cv) b ≤ 2 * A c * t := by
    have := fibre_inner_le_of_le D (mul_nonneg (hA c) ht.le) (Real.sqrt_nonneg 2) hK' hb2
    nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_nonneg (hA c) ht.le)]
  have h2 : ∀ j ∈ Finset.range (6 + 1),
      D.inner (radialHeatCoefficientSection g p j b p) b ≤ 2 * A c := fun j hj => by
    have := fibre_inner_le_of_le D (hA c) (Real.sqrt_nonneg 2)
      (hU6 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hb2
    nlinarith [hA c]
  have htk : (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) = κ * t ^ (-(3 : ℝ) / 2) := by
    rw [hκ, Real.mul_rpow (by positivity) ht.le]
  have h3 : D.inner cv b ≤ κ * t ^ (-(3 : ℝ) / 2) * (14 * A c) := by
    rw [fibre_inner_smul_left, fibre_inner_sum_left, htk]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hκ0 (Real.rpow_nonneg ht.le _))
    calc ∑ j ∈ Finset.range (6 + 1), D.inner (t ^ j • radialHeatCoefficientSection g p j b p) b
        ≤ ∑ j ∈ Finset.range (6 + 1), 2 * A c := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [fibre_inner_smul_left]
          have hdot := h2 j hj
          have htj : t ^ j ≤ 1 := pow_le_one₀ ht.le ht1
          have htj0 : 0 ≤ t ^ j := pow_nonneg ht.le j
          rcases le_or_gt 0 (D.inner (radialHeatCoefficientSection g p j b p) b) with hn | hn
          · nlinarith [hA c]
          · nlinarith [hA c]
      _ = 14 * A c := by simp; ring
  have htt : t ≤ t ^ (-(3 : ℝ) / 2) := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 (show -(3 : ℝ) / 2 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hsplit : D.inner (twoFormHeatKernel3 g o t ht p p b) b =
      D.inner (twoFormHeatKernel3 g o t ht p p b - cv) b + D.inner cv b := by
    rw [fibre_inner_sub_left]; ring
  rw [hsplit]
  have hT : 0 ≤ t ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg ht.le _
  nlinarith [mul_le_mul_of_nonneg_left hAc (by norm_num : (0 : ℝ) ≤ 2),
    mul_le_mul_of_nonneg_left htt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hA c)),
    mul_le_mul_of_nonneg_left hAc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14) (mul_nonneg hκ0 hT)),
    mul_le_mul_of_nonneg_left hAc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hT)]

/-- A `B`-eigenform's two-form part is a Hodge eigenform with eigenvalue `λ²`. -/
theorem evenSigForm_snd_hodge3 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i : evenSigIdx g o) :
    metricHodgeLaplacian3Two g o (evenSigForm g o i).2 =
      (evenSigEigenvalue g o i ^ 2) • (evenSigForm g o i).2 := by
  have hsq := evenSignatureOperator3_sq g o (evenSigForm g o i)
  rw [(evenSigEigenvalue_spec g o).2.1 i, map_smul, (evenSigEigenvalue_spec g o).2.1 i,
    smul_smul] at hsq
  rw [sq]
  exact (congrArg Prod.snd hsq).symm

/-- **Parseval in the two-form slot.** For `φᵢ = (fᵢ, wᵢ)` the eigenbasis of `B`,
`Σᵢ e^{-λᵢ² t} ⟨e, wᵢ(p)⟩² = 2 ⟨K_t(p,p) e, e⟩`. -/
theorem hasSum_evenSig_twoFormSlot3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (t : ℝ) (ht : 0 < t) (p : M)
    (e : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    HasSum (fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
        (twoFormMetricData g p).inner e ((evenSigForm g o i).2 p) ^ 2)
      (2 * (twoFormMetricData g p).inner (twoFormHeatKernel3 g o t ht p p e) e) := by
  set Y := twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) p e with hY
  set X : evenFormL2 g := WithLp.toLp 2 (0, Y) with hX
  have hP := HilbertBasis.hasSum_inner_mul_inner (evenSigBasis g o) X X
  have hXX : ⟪X, X⟫ = (twoFormMetricData g p).inner (twoFormHeatKernel3 g o t ht p p e) e := by
    rw [twoFormHeatKernel_inner3, WithLp.prod_inner_apply]
    simp [hX, hY]
  have hXb : ∀ i, ⟪X, evenSigBasis g o i⟫ = (Real.sqrt 2)⁻¹ *
      (Real.exp (-(evenSigEigenvalue g o i ^ 2) * (t / 2)) *
        (twoFormMetricData g p).inner e ((evenSigForm g o i).2 p)) := by
    intro i
    rw [← (evenSigEigenvalue_spec g o).1 i, evenFormToL2_apply, WithLp.prod_inner_apply]
    simp only [hX, WithLp.ofLp_toLp, inner_zero_left, zero_add]
    have hsm : ∀ (c : ℝ) (a b : (tensorL2AlternatingProjection g 2).range),
        ⟪a, c • b⟫ = c * ⟪a, b⟫ := fun c a b => by
      rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right]
    refine (hsm _ _ _).trans ?_
    rw [twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluation_apply3,
      smoothTwoFormHeatSemigroup_eigenform3 g o (half_pos ht) _ (evenSigForm_snd_hodge3 g o i),
      DifferentialForm.smul_apply, fibre_inner_smul_right]
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hfun : (fun i => ⟪X, evenSigBasis g o i⟫ * ⟪evenSigBasis g o i, X⟫) =
      fun i => (1 / 2) * (Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
        (twoFormMetricData g p).inner e ((evenSigForm g o i).2 p) ^ 2) := by
    funext i
    rw [real_inner_comm X (evenSigBasis g o i), hXb, ← h2]
    have he : Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) =
        Real.exp (-(evenSigEigenvalue g o i ^ 2) * (t / 2)) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_add]; ring_nf
    rw [he]; ring
  rw [hfun, hXX] at hP
  have := hP.mul_left 2
  convert this using 1
  · funext i; ring

/-- **Two-form slot of the heat diagonal of `B`.** For the eigenbasis `φᵢ = (fᵢ, wᵢ)` of `B`,
`Σᵢ e^{-λᵢ² t} |wᵢ(p)|² ≤ C t^{-3/2}` for `0 < t ≤ 1`, uniformly in `p`. -/
theorem exists_evenSig_twoForm_heatDiag_le3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p : M,
      HasSum (fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          (twoFormMetricData g p).inner ((evenSigForm g o i).2 p) ((evenSigForm g o i).2 p))
        (∑' i, Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          (twoFormMetricData g p).inner ((evenSigForm g o i).2 p) ((evenSigForm g o i).2 p)) ∧
      ∑' i, Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          (twoFormMetricData g p).inner ((evenSigForm g o i).2 p) ((evenSigForm g o i).2 p) ≤
        C * t ^ (-(3 : ℝ) / 2) := by
  obtain ⟨C, hC, hdiag⟩ := exists_twoFormHeatKernel_diag_le3 g o
  set N := Module.finrank ℝ (E [⋀^Fin 2]→L[ℝ] ℝ)
  refine ⟨2 * N * C, by positivity, fun t ht ht1 p => ?_⟩
  set D := twoFormMetricData g p
  obtain ⟨e, he1, hframe⟩ := exists_fibre_orthonormal D
  have hS : HasSum (fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
      D.inner ((evenSigForm g o i).2 p) ((evenSigForm g o i).2 p))
      (∑ k, 2 * D.inner (twoFormHeatKernel3 g o t ht p p (e k)) (e k)) := by
    have h := hasSum_sum (s := Finset.univ) fun k _ => hasSum_evenSig_twoFormSlot3 g o t ht p (e k)
    convert h using 1
    funext i
    rw [hframe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.inner_comm]
  refine ⟨hS.tsum_eq ▸ hS, ?_⟩
  rw [hS.tsum_eq]
  have hk : ∀ k, D.inner (twoFormHeatKernel3 g o t ht p p (e k)) (e k) ≤ C * t ^ (-(3 : ℝ) / 2) :=
    fun k => hdiag t ht ht1 p (e k) (by rw [he1]; norm_num)
  calc ∑ k, 2 * D.inner (twoFormHeatKernel3 g o t ht p p (e k)) (e k)
      ≤ ∑ _k : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)),
          2 * (C * t ^ (-(3 : ℝ) / 2)) :=
        Finset.sum_le_sum fun k _ => by linarith [hk k]
    _ = 2 * N * C * t ^ (-(3 : ℝ) / 2) := by
        have hN : Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) = N := rfl
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN]
        ring

end Diagonal

end HeatDiag

end IndexTheory

end
