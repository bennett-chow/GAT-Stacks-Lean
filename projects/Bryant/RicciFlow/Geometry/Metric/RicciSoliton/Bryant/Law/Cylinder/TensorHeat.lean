/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Kato
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftMaximum
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr

/-! # Contraction of the damped rough heat equation on a closed manifold

For the translation-invariant cylinder in Law's Proposition 3.4 (Brendle,
Lemma 4.1), apply this result to the one-form mode with damping 2 and to
the trace-free two-tensor mode with damping 6 in logarithmic heat time.
The computation uses the fixed round metric for both tensor norms.
-/

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw

/-- On a compact space a scalar cannot exceed its initial maximum if its
time derivative is nonpositive at each spatial maximum after the initial time. -/
theorem le_initial_of_nonpos_at_max {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {u : ℝ → M → ℝ} {s T B : ℝ} (hsT : s ≤ T)
    (hc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s T ×ˢ univ))
    (h₀ : ∀ x, u s x ≤ B) (hd : ∀ r ∈ Ioc s T, ∀ y, IsMaxOn (u r) univ y →
      ∃ d ≤ 0, HasDerivWithinAt (fun t => u t y) d (Icc s T) r) (x : M) : u T x ≤ B := by
  have hε (ε : ℝ) (hε : 0 < ε) : u T x ≤ B + ε * (T - s) := by
    let F (p : ℝ × M) := u p.1 p.2 - ε * p.1
    let K := Icc s T ×ˢ (univ : Set M)
    have hxK : (T, x) ∈ K := ⟨⟨hsT, le_rfl⟩, mem_univ x⟩
    obtain ⟨⟨r, y⟩, hyK, hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      ⟨(T, x), hxK⟩ (show ContinuousOn F K from
        hc.sub (continuous_const.mul continuous_fst).continuousOn)
    have hstart : r = s := by
      by_contra hne
      have hsr := lt_of_le_of_ne hyK.1.1 (Ne.symm hne)
      have hmax : IsMaxOn (u r) univ y := by
        intro z _
        have hzy : u r z - ε * r ≤ u r y - ε * r := hm (show (r, z) ∈ K from ⟨hyK.1, mem_univ z⟩)
        change u r z ≤ u r y
        linarith only [hzy]
      obtain ⟨d, hdn, hd'⟩ := hd r ⟨hsr, hyK.1.2⟩ y hmax
      have ht : IsMaxOn (fun t => u t y - ε * t) (Icc s T) r :=
        fun t hz => hm (show (t, y) ∈ K from ⟨hz, mem_univ y⟩)
      have hleft : s - r ∈ posTangentConeAt (Icc s T) r :=
        sub_mem_posTangentConeAt_of_segment_subset (by
          rw [segment_symm, segment_eq_Icc hsr.le]
          exact Icc_subset_Icc_right hyK.1.2)
      have hv := ht.isLocalMaxOn.hasFDerivWithinAt_nonpos
        (hd'.sub ((hasDerivAt_id r).const_mul ε).hasDerivWithinAt).hasFDerivWithinAt hleft
      change (s - r) * (d - ε * 1) ≤ 0 at hv
      exact (mul_pos_of_neg_of_neg (sub_neg.mpr hsr) (by linarith : d - ε * 1 < 0)).not_ge hv
    have H : u T x - ε * T ≤ u r y - ε * r := hm hxK
    rw [hstart] at H
    linarith [h₀ y]
  by_contra! hbad
  let ε := (u T x - B) / (T - s + 1)
  have hp : 0 < T - s + 1 := by linarith
  have heq : ε * (T - s + 1) = u T x - B := div_mul_cancel₀ _ hp.ne'
  have hεpos : 0 < ε := div_pos (sub_pos.mpr hbad) hp
  linarith [hε ε hεpos]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "CovField" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞)

omit [I.Boundaryless] [T2Space M] in
/-- Differentiating a tensor norm in a fixed metric, directly from the time
derivatives of its evaluations on fixed tangent vectors. -/
theorem hasDerivWithinAt_tensor_normSq (g : SmoothRiemannianMetric I M) {k : ℕ} (x : M)
    (A : ℝ → Tensor0SSpace k I x) (D : Tensor0SSpace k I x) {J : Set ℝ} {r : ℝ}
    (hd : ∀ v, HasDerivWithinAt (fun t => A t v) (D v) J r) :
    HasDerivWithinAt (fun t => normSq0S g x k (A t)) (2 * inner0S g x k D (A r)) J r := by
  classical
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have hi := metricInverseInBasis_of_orthonormal g e he
  simp_rw [normSq0S_identity_eq_sum_sq g x k e hi, inner0S_identity_eq_sum g x k e hi,
    Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro i _
  convert (hd (fun j => e (i j))).pow 2 using 1
  · rfl
  · dsimp [component0S]; ring

omit [I.Boundaryless] in
/-- At zero drift, the operator in the tensor heat equation is the metric
trace of two ordinary Levi-Civita covariant derivatives. -/
theorem zero_drift_roughLaplacian (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A : CovField k) (x : M) :
    weightedRoughLaplacian0S g 0 A x =
      roughLap0STensor g (covStep g (k + 1) (covStep g k A) x) := by
  have hg : gradFun g ((0 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0 := gradientFun_const g 0 x
  change roughLap0STensor g (covStep g (k + 1) (covStep g k A) x) -
    tensor0SCurry (I := I) k x (covStep g k A x) (gradFun g ((0 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = _
  rw [hg, map_zero, sub_zero]

/-- An actual solution of the damped rough heat equation, tested on every
fixed tuple of vectors at each point. The identically zero drift potential
selects the ordinary rough Laplacian. -/
def SolvesDampedTensorHeat (g : SmoothRiemannianMetric I M) {k : ℕ} (A : ℝ → CovField k)
    (m s T : ℝ) (rate : ℝ → ℝ := fun _ => 1) : Prop :=
  ∀ r ∈ Ioc s T, ∀ (x : M) (v : Fin k → TangentSpace I x),
    HasDerivWithinAt (fun t => A t x v)
      ((rate r • (weightedRoughLaplacian0S g 0 (A r) x - m • A r x)) v) (Icc s T) r

/-- Sharp heat-time contraction for every covariant rank and constant
damping on a fixed closed manifold. -/
theorem damped_tensor_heat_bound_of_clock [CompactSpace M] (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A : ℝ → CovField k) {m s T B : ℝ} (hsT : s ≤ T) (hB : 0 ≤ B)
    (hc : ContinuousOn (fun p : ℝ × M => normSq0S g p.2 k (A p.1 p.2)) (Icc s T ×ˢ univ))
    {θ rate : ℝ → ℝ} (hθ : ContinuousOn θ (Icc s T))
    (hθ' : ∀ r ∈ Ioc s T, HasDerivWithinAt θ (rate r) (Icc s T) r)
    (hrate : ∀ r ∈ Ioc s T, 0 ≤ rate r) (hheat : SolvesDampedTensorHeat g A m s T rate)
    (hinit : ∀ x, Real.sqrt (normSq0S g x k (A s x)) ≤ B) (x : M) :
    Real.sqrt (normSq0S g x k (A T x)) ≤ B * Real.exp (-m * (θ T - θ s)) := by
  let q t := tensorSquare g (A t)
  let u t y := Real.exp (2 * m * (θ t - θ s)) * q t y
  have hcont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s T ×ˢ univ) :=
    ((continuousOn_const.mul ((hθ.comp continuous_fst.continuousOn (fun _ h => h.1)).sub
      continuousOn_const)).rexp).mul hc
  have h₀ y : u s y ≤ B ^ 2 := by
    simpa [u, q, tensorSquare] using (Real.sqrt_le_left hB).mp (hinit y)
  have hub := le_initial_of_nonpos_at_max hsT hcont h₀ (x := x)
  have hfinal := hub (by
    intro r hr y hm
    have hmax : IsLocalMax (q r : M → ℝ) y := by
      apply IsMaxOn.isLocalMax (s := (univ : Set M)) _ (by simp)
      intro z _
      exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp (hm (mem_univ z))
    have hboch := weightedLaplacian_normSq0S g 0 (A r) y
    have hsign := weightedLaplacian_nonpos_of_localMax g 0 (q r) hmax
    let P := inner0S g y k (weightedRoughLaplacian0S g 0 (A r) y) (A r y)
    change weightedLaplacian g 0 (q r) y = 2 * P +
      2 * normSq0S g y (k + 1) (covStep g k (A r) y) at hboch
    have hP : P ≤ 0 := by linarith [normSq0S_nonneg g y (k + 1) (covStep g k (A r) y)]
    have hd := hasDerivWithinAt_tensor_normSq g y (fun t => A t y) _ (hheat r hr y)
    rw [inner0S_smul_left, inner0S_sub_left, inner0S_smul_left] at hd
    change HasDerivWithinAt (fun t => q t y) (2 * (rate r * (P - m * q r y))) (Icc s T) r at hd
    have hE := (((hθ' r hr).sub_const (θ s)).const_mul (2 * m)).exp
    have he := hE.mul hd
    refine ⟨_, ?_, he⟩
    change Real.exp (2 * m * (θ r - θ s)) * (2 * m * rate r) * q r y +
      Real.exp (2 * m * (θ r - θ s)) * (2 * (rate r * (P - m * q r y))) ≤ 0
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2 * m * (θ r - θ s))).le
      (mul_nonpos_of_nonneg_of_nonpos (hrate r hr) hP)])
  apply (Real.sqrt_le_left (mul_nonneg hB (Real.exp_pos _).le)).mpr
  change Real.exp (2 * m * (θ T - θ s)) * normSq0S g x k (A T x) ≤ B ^ 2 at hfinal
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (-m * (θ T - θ s)) = -(2 * m * (θ T - θ s)) by ring,
    Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr ((mul_comm ..).le.trans hfinal)

/-- Sharp exponential contraction in ordinary heat time. -/
theorem damped_tensor_heat_bound [CompactSpace M] (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A : ℝ → CovField k) {m s T B : ℝ} (hsT : s ≤ T) (hB : 0 ≤ B)
    (hc : ContinuousOn (fun p : ℝ × M => normSq0S g p.2 k (A p.1 p.2)) (Icc s T ×ˢ univ))
    (hheat : SolvesDampedTensorHeat g A m s T)
    (hinit : ∀ x, Real.sqrt (normSq0S g x k (A s x)) ≤ B) (x : M) :
    Real.sqrt (normSq0S g x k (A T x)) ≤ B * Real.exp (-m * (T - s)) :=
  damped_tensor_heat_bound_of_clock g A hsT hB hc (θ := id) continuous_id.continuousOn
    (fun r _ => (hasDerivAt_id r).hasDerivWithinAt) (fun _ _ => zero_le_one) hheat hinit x

/-- The unscaled link norm of a cylindrical mode at Ricci-flow time
`t < 1`. The factor `1/(4(1-t))` is the inverse radius squared of
the three-dimensional round cross-section. -/
theorem shrinking_link_tensor_heat_bound [CompactSpace M] (g : SmoothRiemannianMetric I M)
    {k : ℕ} (A : ℝ → CovField k) {m s T B : ℝ} (hsT : s ≤ T) (hT : T < 1) (hB : 0 ≤ B)
    (hc : ContinuousOn (fun p : ℝ × M => normSq0S g p.2 k (A p.1 p.2)) (Icc s T ×ˢ univ))
    (hheat : SolvesDampedTensorHeat g A m s T (fun r => (4 * (1 - r))⁻¹))
    (hinit : ∀ x, Real.sqrt (normSq0S g x k (A s x)) ≤ B) (x : M) :
    Real.sqrt (normSq0S g x k (A T x)) ≤ B * ((1 - T) / (1 - s)) ^ (m / 4) := by
  let θ := fun r : ℝ => -(Real.log (1 - r)) / 4
  have hd (r : ℝ) (hr : r < 1) : HasDerivAt θ ((4 * (1 - r))⁻¹) r := by
    have h := (((hasDerivAt_id r).const_sub 1).log (sub_ne_zero.mpr hr.ne')).neg.div_const 4
    convert h using 1
    · rfl
    · change (4 * (1 - r))⁻¹ = -(-1 / (1 - r)) / 4
      field_simp [sub_ne_zero.mpr hr.ne']
  have h := damped_tensor_heat_bound_of_clock g A hsT hB hc
    (fun r hr => (hd r (hr.2.trans_lt hT)).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (hr.2.trans_lt hT)).hasDerivWithinAt)
    (fun r hr => inv_nonneg.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr (hr.2.trans hT.le))))
    hheat hinit x
  have hp := sub_pos.mpr hT
  have hs := sub_pos.mpr (hsT.trans_lt hT)
  rw [Real.rpow_def_of_pos (div_pos hp hs), Real.log_div hp.ne' hs.ne']
  convert h using 2
  dsimp only [θ]
  congr 1
  ring

end BryantLaw
