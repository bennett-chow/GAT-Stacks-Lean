/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedStop
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartup
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramStep
import RicciFlow.Bamler.Structure.WeakSplittingSubband

/-! # Transformed prefix lower bounds at a strong normalizer

Bamler III, arXiv:2009.03243v2, proof of `Prop_Slicing`: at the stopping radius the
transformed coordinates `w = A (y - y(q, t))`, `A` lower triangular with positive diagonal,
form a strong splitting map, so every prefix Jacobian `|ω_l(w)|` has half-age mean
`≥ r²/4`; since `|ω_l(w)| = (∏_{i<l} Aᵢᵢ) |ω_l(y)|`, this gives the transformed prefix lower
bounds of the endpoint (dimension four: `half_age_prefix_lower_of_lowerTriangular_strong`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Pointwise floor.** `|ω_l| ≥ 1 - 4 max(c_k, 1) Σ_{i,j} |⟨∇wᵢ, ∇wⱼ⟩ - δᵢⱼ|`. -/
theorem splitPrefixJacobianGen_ge_one_sub_gramError {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (w : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1)) (v : ℝ) (x : X.data.M) :
    1 - 4 * max (detPerturbationConstant k) 1 *
        (∑ i : Fin k, ∑ j : Fin k, |splitStartupGramError X w i j v x|) ≤
      splitPrefixJacobianGen X w l v x := by
  set e := ∑ i : Fin k, ∑ j : Fin k, |splitStartupGramError X w i j v x| with he_def
  set C := max (detPerturbationConstant k) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hcC : detPerturbationConstant k ≤ C := le_max_left _ _
  have hc0 := detPerturbationConstant_nonneg k
  have hω0 := splitPrefixJacobianGen_nonneg X w l v x
  have hω := abs_splitPrefixJacobianGen_sub_one_le X w l v x
  have he0 : 0 ≤ e := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases he : e ≤ 1
  · have hentry (i j : Fin k) : |splitStartupGramError X w i j v x| ≤ e := by
      have h1 : |splitStartupGramError X w i j v x| ≤
          ∑ j' : Fin k, |splitStartupGramError X w i j' v x| :=
        Finset.single_le_sum (f := fun j' => |splitStartupGramError X w i j' v x|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ j' : Fin k, |splitStartupGramError X w i j' v x|) ≤ e :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin k, |splitStartupGramError X w i' j' v x|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      exact h1.trans h2
    have hΞ : splitStartupError X w v x ≤ 2 * e := by
      rw [splitStartupError, he_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hp : |splitStartupGramError X w i j v x| ^ (k + 1) ≤
          |splitStartupGramError X w i j v x| :=
        pow_le_of_le_one (abs_nonneg _) ((hentry i j).trans he) (Nat.succ_ne_zero k)
      linarith only [hp]
    have h1 := (abs_le.mp hω).1
    have h2 : 2 * detPerturbationConstant k * splitStartupError X w v x ≤ 4 * C * e := by
      have := mul_le_mul_of_nonneg_left hΞ (by positivity : 0 ≤ 2 * detPerturbationConstant k)
      have h3 : 2 * detPerturbationConstant k * (2 * e) ≤ 2 * C * (2 * e) :=
        mul_le_mul_of_nonneg_right (by linarith only [hcC]) (by linarith only [he0])
      linarith only [this, h3]
    linarith only [h1, h2]
  · have : 1 < 4 * C * e := by
      have h4 : 4 ≤ 4 * C := by linarith only [hC1]
      nlinarith only [h4, lt_of_not_ge he, he0]
    linarith only [this, hω0]

/-- The product of the diagonal over the first `l` indices, reindexed over `Fin l`. -/
theorem prod_filter_lt_eq_prod_castLE {k : ℕ} (l : Fin (k + 1)) (F : Fin k → ℝ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < l.val), F i) =
      ∏ j : Fin l.val, F (Fin.castLE (Nat.le_of_lt_succ l.isLt) j) := by
  symm
  refine Finset.prod_bij (fun j _ => Fin.castLE (Nat.le_of_lt_succ l.isLt) j) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
    exact j.isLt
  · intro a _ c _ h
    exact Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val h)
  · intro i hi
    exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    rfl

/-- **The prefix Jacobian of a lower triangular action.** For `A` lower triangular with
positive diagonal, `|ω_l(A (y - y(q, T)))| = (∏_{i<l} Aᵢᵢ) |ω_l(y)|`. -/
theorem splitPrefixJacobianGen_linearAction_lowerTriangular {k : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (y : Fin k → ℝ → X.data.M → ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsLowerTriangular) (hd : ∀ i, 0 < A i i)
    (T : ℝ) (q : X.data.M) (l : Fin (k + 1)) (v : ℝ) (x : X.data.M)
    (hy : ∀ j, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (y j v) x) :
    splitPrefixJacobianGen X (splittingLinearAction A (poleShiftedCoordinates y T q)) l v x =
      (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < l.val), A i i) *
        splitPrefixJacobianGen X y l v x := by
  classical
  have hl : l.val ≤ k := Nat.le_of_lt_succ l.isLt
  let B : Matrix (Fin l.val) (Fin l.val) ℝ := A.submatrix (Fin.castLE hl) (Fin.castLE hl)
  have hBlow : B.IsLowerTriangular := by
    intro i j hij
    exact hA hij
  have hBdet : B.det = ∏ i : Fin l.val, A (Fin.castLE hl i) (Fin.castLE hl i) :=
    Matrix.det_of_isLowerTriangular B hBlow
  have hBpos : 0 < B.det := by
    rw [hBdet]
    exact Finset.prod_pos fun i _ => hd _
  have hprod : (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < l.val), A i i) =
      ∏ i : Fin l.val, A (Fin.castLE hl i) (Fin.castLE hl i) :=
    prod_filter_lt_eq_prod_castLE l (fun i => A i i)
  have hfun (i : Fin l.val) :
      splitPrefixCoordinatesGen (splittingLinearAction A (poleShiftedCoordinates y T q)) l i v =
        fun x' => ∑ m : Fin l.val, B i m *
          (y (Fin.castLE hl m) v x' - y (Fin.castLE hl m) T q) := by
    funext x'
    simp only [splitPrefixCoordinatesGen, splittingLinearAction, poleShiftedCoordinates]
    have hz (m : Fin k) : A (Fin.castLE hl i) m * (y m v x' - y m T q) =
        if m.val < l.val then A (Fin.castLE hl i) m * (y m v x' - y m T q) else 0 := by
      split_ifs with hm
      · rfl
      · have hlt : Fin.castLE hl i < m := by
          rw [Fin.lt_def, Fin.val_castLE]
          omega
        rw [show A (Fin.castLE hl i) m = 0 from hA hlt, zero_mul]
    exact (Finset.sum_congr rfl fun m _ => hz m).trans (sum_ite_lt_eq_sum_castLE_gen l _)
  have key := gramStep_sqrt_det_linearAction (X.data.S.base.metric v) B hBpos
    (fun m => y (Fin.castLE hl m) v) (fun m => y (Fin.castLE hl m) T q) x
    (fun m => hy (Fin.castLE hl m))
  unfold splitPrefixJacobianGen
  simp only [hfun]
  rw [hprod, ← hBdet]
  exact key

/-- **Half-age prefix floors of a strong map.** If `w` is a strong `(k, η, r)`-splitting map at
`(q, T)` with `16 max(c_k, 1) k² η ≤ 1`, every prefix Jacobian has
`∫_{T-r²}^{T-r²/2} ∫ |ω_l(w)| dν ≥ r²/4`. -/
theorem splitPrefixJacobianGen_half_age_ge_of_strong {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (w : Fin k → ℝ → X.data.M → ℝ) {a b T η r : ℝ} {q : X.data.M}
    (hK : IsEvolvingHeatKernel X.data.S.base.metric a b X.kernel)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric a b)
    (ha : a ≤ splittingStart T η r) (hTb : T ≤ b) (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hr : 0 < r)
    (hsmall : 16 * max (detPerturbationConstant k) 1 * (k : ℝ) ^ 2 * η ≤ 1)
    (hw : IsStrongSplittingMap X.data.S.base.metric X.kernel T η r q w) (l : Fin (k + 1)) :
    r ^ 2 / 4 ≤ ∫ v in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x, splitPrefixJacobianGen X w l v x
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q v := by
  classical
  let g := X.data.S.base.metric
  let ν := fun v => conjugateKernelMeasure g X.kernel T q v
  let s := splittingStart T η r
  let d := splittingEnd T η r
  let v₀ := T - r ^ 2
  let w₀ := T - r ^ 2 / 2
  let C := max (detPerturbationConstant k) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hη1 : η < 1 := by linarith only [hη.2]
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hη.1 hη1 hr
  change s < d at hsd
  change d < T at hdT
  have hηinv : 1 ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hη.1]
    linarith only [hη.2]
  have hsv : s ≤ v₀ := by
    dsimp only [s, v₀, splittingStart]
    exact sub_le_sub_left (le_mul_of_one_le_left (sq_nonneg r) hηinv) T
  have hwd : w₀ ≤ d := by
    dsimp only [w₀, d, splittingEnd]
    nlinarith only [mul_le_mul_of_nonneg_right hη.2 (sq_nonneg r)]
  have hvw : v₀ < w₀ := by dsimp only [v₀, w₀]; nlinarith only [sq_pos_of_pos hr]
  have htime : Icc s d ⊆ Icc a T := Icc_subset_Icc ha hdT.le
  have hsub : Icc v₀ w₀ ⊆ Icc s d := Icc_subset_Icc hsv hwd
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hpair (i j : Fin k) : ContinuousOn (fun z : ℝ × X.data.M => (g z.1).inner z.2
      (gradientFun (g z.1) (w i z.1) z.2) (gradientFun (g z.1) (w j z.1) z.2))
      (Icc s d ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hmetric (w i) (w j) (hw.smooth i) (hw.smooth j)
  have hDc (i j : Fin k) : ContinuousOn
      (Function.uncurry (fun v x => |splitStartupGramError X w i j v x|)) (Icc s d ×ˢ univ) :=
    ((hpair i j).sub continuousOn_const).abs
  let e := fun v x => ∑ i : Fin k, ∑ j : Fin k, |splitStartupGramError X w i j v x|
  have hEc : ContinuousOn (Function.uncurry e) (Icc s d ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => ∑ i : Fin k, ∑ j : Fin k,
      |splitStartupGramError X w i j z.1 z.2|) (Icc s d ×ˢ univ)
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hDc i j
  have hωc : ContinuousOn (Function.uncurry (splitPrefixJacobianGen X w l))
      (Icc s d ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => Real.sqrt (Matrix.of (fun i j : Fin l.val =>
      (g z.1).inner z.2
        (gradientFun (g z.1) (splitPrefixCoordinatesGen w l i z.1) z.2)
        (gradientFun (g z.1) (splitPrefixCoordinatesGen w l j z.1) z.2))).det)
      (Icc s d ×ˢ univ)
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact (continuousOn_finsetSum _ fun σ' _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => hpair _ _)).sqrt
  have hi (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
      (v : ℝ) (hv : v ∈ Icc s d) : Integrable (F v) (ν v) := by
    let : IsProbabilityMeasure (ν v) := hK.isProbabilityMeasure_conjugate
      (htime hv).1 (htime hv).2 hTb q
    exact (continuousOn_univ.mp (hF.uncurry_left v hv)).integrable_of_hasCompactSupport
      (μ := ν v) (HasCompactSupport.of_compactSpace _)
  have htint (F : ℝ → X.data.M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
      IntervalIntegrable (fun v => ∫ x, F v x ∂ν v) volume v₀ w₀ :=
    ((hK.continuousOn_conjugate_moving_integral hg (ha.trans_lt (hsd.trans hdT))
      hTb q htime F hF).intervalIntegrable_of_Icc hsd.le).mono_set (by
        simpa only [uIcc_of_le hvw.le, uIcc_of_le hsd.le] using hsub)
  -- the pointwise step
  have hstep (v : ℝ) (hv : v ∈ Icc v₀ w₀) :
      1 - 4 * C * (∫ x, e v x ∂ν v) ≤ ∫ x, splitPrefixJacobianGen X w l v x ∂ν v := by
    let : IsProbabilityMeasure (ν v) := hK.isProbabilityMeasure_conjugate
      (htime (hsub hv)).1 (htime (hsub hv)).2 hTb q
    have hm := integral_mono ((integrable_const (1 : ℝ)).sub
      ((hi e hEc v (hsub hv)).const_mul (4 * C))) (hi _ hωc v (hsub hv))
      (fun x => splitPrefixJacobianGen_ge_one_sub_gramError X w l v x)
    change (∫ x, 1 - 4 * C * e v x ∂ν v) ≤ ∫ x, splitPrefixJacobianGen X w l v x ∂ν v at hm
    simpa only [integral_sub (integrable_const (1 : ℝ))
      ((hi e hEc v (hsub hv)).const_mul (4 * C)), integral_const, probReal_univ, one_smul,
        integral_const_mul] using hm
  have he := htint e hEc
  have hm := intervalIntegral.integral_mono_on hvw.le
    (intervalIntegrable_const.sub (he.const_mul (4 * C))) (htint _ hωc) hstep
  rw [intervalIntegral.integral_sub intervalIntegrable_const (he.const_mul (4 * C)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hm
  simp only [smul_eq_mul, mul_one] at hm
  -- the integrated Gram error
  have hij (i j : Fin k) : (∫ v in v₀..w₀, ∫ x, |splitStartupGramError X w i j v x| ∂ν v) ≤
      η * r ^ 2 :=
    (hw.isWeakSplittingMap hη.1 hη1 hr).gram_integral_le_subband hK hg ha hTb hη.1 hη1 hr
      hsv hvw.le hwd i j
  have hswap : (∫ v in v₀..w₀, ∫ x, e v x ∂ν v) =
      ∑ i : Fin k, ∑ j : Fin k, ∫ v in v₀..w₀, ∫ x, |splitStartupGramError X w i j v x| ∂ν v := by
    have hin (v : ℝ) (hv : v ∈ uIcc v₀ w₀) : (∫ x, e v x ∂ν v) =
        ∑ i : Fin k, ∑ j : Fin k, ∫ x, |splitStartupGramError X w i j v x| ∂ν v := by
      rw [uIcc_of_le hvw.le] at hv
      have hv' := hsub hv
      dsimp only [e]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        hi _ (hDc i j) v hv']
      exact Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun j _ => hi _ (hDc i j) v hv'
    have hrowint (i : Fin k) : IntervalIntegrable
        (fun v => ∑ j : Fin k, ∫ x, |splitStartupGramError X w i j v x| ∂ν v) volume v₀ w₀ := by
      have h := IntervalIntegrable.sum (s := Finset.univ) (fun j _ => htint _ (hDc i j))
      convert h using 1
      funext v
      simp only [Finset.sum_apply]
    refine (intervalIntegral.integral_congr hin).trans
      ((intervalIntegral.integral_finsetSum fun i _ => hrowint i).trans ?_)
    exact Finset.sum_congr rfl fun i _ =>
      intervalIntegral.integral_finsetSum fun j _ => htint _ (hDc i j)
  have hEb : (∫ v in v₀..w₀, ∫ x, e v x ∂ν v) ≤ (k : ℝ) ^ 2 * (η * r ^ 2) := by
    rw [hswap]
    calc
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, η * r ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij i j
      _ = (k : ℝ) ^ 2 * (η * r ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hfin : 4 * C * ((k : ℝ) ^ 2 * (η * r ^ 2)) ≤ r ^ 2 / 4 := by
    have h := mul_le_mul_of_nonneg_right hsmall hr2
    nlinarith only [h]
  have hC0 : 0 ≤ 4 * C := by linarith only [hC1]
  have hEb' := mul_le_mul_of_nonneg_left hEb hC0
  dsimp only [v₀, w₀] at hm hEb'
  change r ^ 2 / 4 ≤ ∫ v in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x, splitPrefixJacobianGen X w l v x
    ∂ν v
  nlinarith only [hm, hEb', hfin]

end RicciFlow.Bamler.Structure
