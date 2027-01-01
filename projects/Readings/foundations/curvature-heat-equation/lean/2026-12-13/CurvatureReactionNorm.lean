/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.FiniteTime.CurvatureBlowupRateIntrinsic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
import DifferentialGeometry.Geometry.Metric.InverseTimeDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MEvolution

/-! # The full tensor norm of Hamilton's moving-frame curvature reaction

The input entries are indexed by ordered orthonormal frame vectors; the estimates
also hold for arrays without the algebraic curvature symmetries. The geometric
statements then use an actual flow, its intrinsic curvature and scalar Laplacian.
-/

set_option autoImplicit false

namespace RicciFlow.Geometry.Curvature

open DifferentialGeometry.PDE.RicciFlow
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The squared norm of the Gram array of the curvature slices is at most `|Rm|⁴`. -/
theorem bTensorDown_normSq_le (R : ι → ι → ι → ι → ℝ) :
    compNormSq4 (bTensorDown R) ≤ (compNormSq4 R) ^ 2 := by
  classical
  let A (a b : ι) := ∑ e : ι, ∑ f : ι, (R a e b f) ^ 2
  have hB (a b c d : ι) : (bTensorDown R a b c d) ^ 2 ≤ A a b * A c d := by
    simpa [bTensorDown, A, Fintype.sum_prod_type] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × ι => R a p.1 b p.2)
        (fun p : ι × ι => R c p.1 d p.2)
  have hA : (∑ a : ι, ∑ b : ι, A a b) = compNormSq4 R := by
    unfold A compNormSq4
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    compNormSq4 (bTensorDown R) ≤ ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, A a b * A c d := by
      unfold compNormSq4
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
      exact hB a b c d
    _ = (∑ a : ι, ∑ b : ι, A a b) ^ 2 := by simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    _ = (compNormSq4 R) ^ 2 := by rw [hA]
-- End of bTensorDown_normSq_le

private theorem four_terms_sq (u v w z : ℝ) :
    (2 * (-u + v - w + z)) ^ 2 ≤ 16 * (u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (u + v), sq_nonneg (u - w), sq_nonneg (u + z),
    sq_nonneg (v + w), sq_nonneg (v - z), sq_nonneg (w + z)]

/-- Hamilton's moving-frame reaction has squared tensor norm at most `64 |Rm|⁴`. -/
theorem curvatureReaction_normSq_le (R : ι → ι → ι → ι → ℝ) :
    compNormSq4 (hamiltonRmReactionComponent R) ≤ 64 * (compNormSq4 R) ^ 2 := by
  classical
  let B := bTensorDown R
  have permCD : compNormSq4 (fun a b c d => B a b d c) = compNormSq4 B := by
    unfold compNormSq4
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have permBC : compNormSq4 (fun a b c d => B a c b d) = compNormSq4 B := by
    unfold compNormSq4
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have permBCD : compNormSq4 (fun a b c d => B a d b c) = compNormSq4 B := by
    unfold compNormSq4
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      _ = ∑ b : ι, ∑ d : ι, ∑ c : ι, B a d b c ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hentry (a b c d : ι) : (hamiltonRmReactionComponent R a b c d) ^ 2 ≤
      16 * (B a b c d ^ 2 + B a b d c ^ 2 + B a c b d ^ 2 + B a d b c ^ 2) := by
    simpa only [hamiltonRmReactionComponent, hamiltonBComponent, B, bTensorDown,
      sub_eq_add_neg, neg_neg] using four_terms_sq (B a b c d) (B a b d c)
        (B a c b d) (B a d b c)
  calc
    compNormSq4 (hamiltonRmReactionComponent R) ≤
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
          16 * (B a b c d ^ 2 + B a b d c ^ 2 + B a c b d ^ 2 + B a d b c ^ 2) := by
      unfold compNormSq4
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
      exact hentry a b c d
    _ = 16 * (compNormSq4 B + compNormSq4 (fun a b c d => B a b d c) +
          compNormSq4 (fun a b c d => B a c b d) + compNormSq4 (fun a b c d => B a d b c)) := by
      simp only [compNormSq4, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    _ = 64 * compNormSq4 B := by rw [permCD, permBC, permBCD]; ring
    _ ≤ 64 * (compNormSq4 R) ^ 2 := by gcongr; exact bTensorDown_normSq_le R
-- End of curvatureReaction_normSq_le

/-- Twice the inner product with the reaction is at most `16 |Rm|³`. -/
theorem curvatureReaction_inner_le (R : ι → ι → ι → ι → ℝ) :
    2 * (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, R a b c d * hamiltonRmReactionComponent R a b c d) ≤
      16 * (compNormSq4 R) ^ (3 / 2 : ℝ) := by
  let Q := hamiltonRmReactionComponent R
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : (ι × ι) × (ι × ι) => R p.1.1 p.1.2 p.2.1 p.2.2)
    (fun p : (ι × ι) × (ι × ι) => Q p.1.1 p.1.2 p.2.1 p.2.2)
  simp only [Fintype.sum_prod_type] at hCS
  change (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, R a b c d * Q a b c d) ≤
    √(compNormSq4 R) * √(compNormSq4 Q) at hCS
  have hQ : √(compNormSq4 Q) ≤ 8 * compNormSq4 R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) (compNormSq4_nonneg R), ?_⟩
    have h := curvatureReaction_normSq_le R
    calc
      compNormSq4 Q ≤ 64 * (compNormSq4 R) ^ 2 := h
      _ = _ := by ring
  rw [rpow_three_halves_eq_mul_sqrt (compNormSq4_nonneg R)]
  calc
    _ ≤ 2 * (√(compNormSq4 R) * √(compNormSq4 Q)) := by gcongr
    _ ≤ 2 * (√(compNormSq4 R) * (8 * compNormSq4 R)) := by gcongr
    _ = _ := by ring
-- End of curvatureReaction_inner_le

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

private theorem fixedReaction_add_slotDerivatives {ι : Type*} [Fintype ι]
    (R : ι → ι → ι → ι → ℝ) (P : ι → ι → ℝ)
    (htrace : ∀ i j, (∑ e : ι, R i e j e) = -P i j)
    (m : Fin 4 → ι) :
    combinedStarArray P (fun k : Fin 4 → ι => R (k 0) (k 1) (k 2) (k 3))
      (DifferentialGeometry.Geometry.Connection.hamiltonRmReact
        (fun k : Fin 4 → ι => R (k 0) (k 1) (k 2) (k 3))) m =
      hamiltonRmReactionComponent R (m 0) (m 1) (m 2) (m 3) := by
  classical
  have slot (i : ι) (F : ι → ℝ) :
      (∑ e : ι, ∑ f : ι, R i e f e * F f) = -(∑ f : ι, P i f * F f) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, htrace, neg_mul, Finset.sum_neg_distrib]
  simp only [combinedStarArray,
    DifferentialGeometry.Tensor0SBundle.covariantEndomorphismActionArray,
    Fin.sum_univ_four, DifferentialGeometry.Geometry.Connection.hamiltonRmReact,
    hamiltonRmReactionComponent, hamiltonBComponent, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp only [Fin.isValue, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
    Function.update_of_ne, Fin.reduceEq, zero_ne_one, neg_mul, sub_neg_eq_add]
  rw [slot (m 0) (fun f => R f (m 1) (m 2) (m 3)),
    slot (m 1) (fun f => R (m 0) f (m 2) (m 3)),
    slot (m 2) (fun f => R (m 0) (m 1) f (m 3)),
    slot (m 3) (fun f => R (m 0) (m 1) (m 2) f)]
  ring

private def orderedIndices (ι : Type*) : (Fin 4 → ι) ≃ (ι × ι) × (ι × ι) where
  toFun m := ((m 0, m 1), (m 2, m 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv m := by ext i; fin_cases i <;> rfl
  right_inv p := by rfl

private theorem sum_four_slots {ι : Type*} [Fintype ι] (F : (Fin 4 → ι) → ℝ) :
    (∑ m : Fin 4 → ι, F m) = ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, F ![a, b, c, d] := by
  classical
  rw [← (orderedIndices ι).symm.sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

set_option maxHeartbeats 600000 in
-- The trace identity elaborates two descriptions of the tensor in a nonstationary metric.
/-- The squared norm of the actual Riemann tensor on a smooth Ricci flow obeys the
dimension-independent heat inequality, with the full negative gradient term. -/
theorem curvatureNorm_heat_inequality {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (t : RealTimeInterval.RegularTime D) (x : M) :
    deriv (fun r => nablaKRm04NormSqIntrinsic (I := I) S 0 r x) (t : ℝ) +
        2 * nablaKRm04NormSqIntrinsic (I := I) S 1 (t : ℝ) x ≤
      laplacianAt (I := I) (flowG (I := I) S) (t : ℝ)
        (nablaKRm04NormSqIntrinsic (I := I) S 0 (t : ℝ)) x +
        16 * (nablaKRm04NormSqIntrinsic (I := I) S 0 (t : ℝ) x) ^ (3 / 2 : ℝ) := by
  classical
  let ι := Fin (Module.finrank ℝ E)
  obtain ⟨T, _, point⟩ := rmResidual_cost (I := I) S hS 0 t
  obtain ⟨basis, orth, dt⟩ := point x
  let g := fun r => S.base.metric r
  let inv := fun r => basisInvMetric (g r) x basis
  let ric := fun i j => ricciTensor (g t) x (basis i) (basis j)
  let X := S.base.rm04 (t : ℝ) x
  let R := fun i j k l : ι => X (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))
  let C (m : Fin 4 → ι) := X (fun q => basis (m q))
  let L := metricTrace0S2TensorInBasis (I := I) basis identityInvMetric
    (nablaKRm04Field (I := I) S (t : ℝ) 2 x)
  have hC (m : Fin 4 → ι) : C m = R (m 0) (m 1) (m 2) (m 3) := by
    apply congrArg X
    funext q
    fin_cases q <;> rfl
  have hinv (r : ℝ) : MetricInverseInBasis (g r) x basis (inv r) :=
    basisInvMetric_isInverse (g r) x basis
  have hinvId : inv t = identityInvMetric :=
    MetricInverseInBasis.unique (g t) x basis _ _ (hinv t)
      (metricInverseInBasis_identity_of_orthonormal (g t) basis orth)
  have derivInv (i j : ι) : HasDerivWithinAt (fun r => inv r i j)
      (2 * ∑ a : ι, ∑ b : ι, inv t i a * inv t j b * ric a b) D.carrier (t : ℝ) := by
    apply DifferentialGeometry.Geometry.Metric.basisInvMetric_hasDerivWithinAt_ricciFlow
    intro v w
    have h := (metricDerivAt (I := I) S hS t x v w).hasDerivWithinAt (s := D.carrier)
    change HasDerivWithinAt (fun r => (g r).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 (I := I) v w)) D.carrier (t : ℝ) at h
    simpa only [metricRicciAt_apply_eq_ricciTensor] using h
  have heat := nablaKNormHeatAt (I := I) S 0 t x basis inv ric (L + T x) hinv dt derivInv
  have interior := D.regular_mem_nhds t.property
  have htrace (i j : ι) : (∑ e : ι, R i e j e) = -ric i j := by
    have skew := rm04InputSkew_regular (I := I) S S.base.rm13 S.base.rm04
      (fun τ => rm13OfSolution (I := I) S (τ : ℝ))
      (fun τ y => solution_rm04LowersRm13At (I := I) S (τ : ℝ) y) t x
    have contract := ricci_diag_eq_sum_rm04_diag_of_orthonormal (I := I) (g t) basis
      (S.ricci (t : ℝ)) (S.base.rm13 (t : ℝ)) (S.base.rm04 (t : ℝ))
      (ricciTraceOfSolution (I := I) S (t : ℝ)) (solution_rm04LowersRm13At (I := I) S t x)
      orth i j
    calc
      _ = ∑ e : ι, -R e i j e := Finset.sum_congr rfl fun e _ =>
        skew (basis e) (basis i) (basis j) (basis e)
      _ = -ric i j := by
        rw [Finset.sum_neg_distrib, neg_inj]
        simpa only [ric, R, X, g, SolutionOn.ricci, SolutionFamily.ricci_apply,
          SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using contract.symm
  have residual (m : Fin 4 → ι) :
      tensor0SComponent (I := I) (T x) (fun i => basis i) m =
        DifferentialGeometry.Geometry.Connection.hamiltonRmReact C m := by
    have actual := (rm04Base_of_solution_any (I := I) S hS t x basis orth m).hasDerivAt interior
    have provided := (dt m).hasDerivAt interior
    have eq := provided.unique actual
    change (L + T x) (fun q => basis (m q)) =
      L (fun q => basis (m q)) + DifferentialGeometry.Geometry.Connection.hamiltonRmReact C m at eq
    simpa only [Tensor0SSpace.add_apply, tensor0SComponent_apply, add_right_inj] using eq
  have reaction : nablaKReactionAt (I := I) S 0 (t : ℝ) x basis (inv t) ric (L + T x) =
      2 * ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        R a b c d * hamiltonRmReactionComponent R a b c d := by
    rw [nablaKReactionAt_eq (I := I) S 0 (t : ℝ) x basis (inv t) ric (L + T x) orth hinvId]
    rw [hinvId]
    change 2 * (∑ m : Fin 4 → ι, C m * combinedStarArray ric C
      (fun m => tensor0SComponent (I := I) (L + T x - L) (fun i => basis i) m) m) = _
    simp only [add_sub_cancel_left, residual]
    have cf : C = fun m => R (m 0) (m 1) (m 2) (m 3) := funext hC
    rw [cf]
    simp_rw [fixedReaction_add_slotDerivatives R ric htrace]
    rw [sum_four_slots]
    rfl
  have norm : compNormSq4 R = nablaKRm04NormSqIntrinsic (I := I) S 0 (t : ℝ) x := by
    rw [← compNormSqMulti_eq_compNormSq4_basis (I := I) X basis]
    exact compNormSqMulti_orthoBasis_eq_normSq0S (I := I) (g t) basis orth X
  have cubic := curvatureReaction_inner_le R
  rw [norm] at cubic
  rw [(heat.hasDerivAt interior).deriv, reaction, nablaKNormLap_eq_laplacianAt]
  linarith
-- End of curvatureNorm_heat_inequality

open Filter DifferentialGeometry.Analysis.Parabolic
open scoped Topology

/-- Restrict the order-zero inequality to a closed-open slab, retaining joint
continuity at its initial time. The differential inequality is used in its interior. -/
private theorem curvatureNorm_subsolution {a b s : ℝ} {hab : a < b}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab)}
    (hS : IsSolutionOn (I := I) S) (has : a ≤ s) (hsb : s < b) :
    IsHeatPotSubsolutionOn (RealTimeInterval.closedOpen s b hsb) (flowG (I := I) S)
      (fun t x => 16 * √(nablaKRm04NormSqIntrinsic (I := I) S 0 t x))
      (nablaKRm04NormSqIntrinsic (I := I) S 0) := by
  let J := RealTimeInterval.closedOpen a b hab
  let K := RealTimeInterval.closedOpen s b hsb
  have hreg : K.regular ⊆ J.regular := fun t ht => ⟨has.trans_lt ht.1, ht.2⟩
  have hcar : K.carrier ⊆ J.carrier := fun t ht => ⟨has.trans ht.1, ht.2⟩
  refine
    { jointSmooth := (towerNorm_joint (I := I) hS 0).mono (Set.prod_mono_left hreg)
      jointCont := hS.continuousOn_rmNormSq.mono (Set.prod_mono_left hcar)
      sliceSmooth := fun t _ => nablaKNorm_smooth (I := I) S t 0
      timeDiff := ?_
      equation_le := ?_ }
  · intro t ht x
    obtain ⟨_, hd, _⟩ := towerHeatBoundOn_of_solution (I := I) S hS 0 ⟨t, hreg ht⟩ x
    exact (hd.hasDerivAt (J.regular_mem_nhds (hreg ht))).differentiableAt
  intro t ht x
  have reg := hreg ht
  have h := curvatureNorm_heat_inequality S hS ⟨t, reg⟩ x
  have h1 := nablaKRm04NormSqIntrinsic_nonneg (I := I) S 1 t x
  have h0 := nablaKRm04NormSqIntrinsic_nonneg (I := I) S 0 t x
  simp only [rpow_three_halves_eq_mul_sqrt h0] at h
  linarith

/-- A late unbounded full curvature norm forces the reciprocal lower bound from
any earlier positive upper bound. The statement uses the initial time of a
closed-open slab and does not assume a maximizing point varies continuously. -/
theorem curvatureNorm_remaining_time_of_unbounded [CompactSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    {a b : ℝ} {hab : a < b} (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab))
    (hS : IsSolutionOn (I := I) S)
    (unbounded : ∀ s : ℝ, a ≤ s → s < b → ∀ K : ℝ, ∃ t ∈ Set.Ico s b,
      ∃ x : M, K < nablaKRm04NormSqIntrinsic (I := I) S 0 t x)
    {s q : ℝ} (has : a ≤ s) (hsb : s < b) (hq : 0 < q)
    (initial : ∀ x, nablaKRm04NormSqIntrinsic (I := I) S 0 s x ≤ q ^ 2) :
    1 / (8 * q) ≤ b - s := by
  classical
  let U := nablaKRm04NormSqIntrinsic (I := I) S 0
  -- At each stage late unboundedness leaves more than a full doubling span.
  have cap {v w t : ℝ} (hav : a ≤ v) (hvb : v < b) (hw : 0 < w) (hvt : v ≤ t)
      (htb : t < b) (htw : t - v ≤ 1 / (16 * w)) (hv : ∀ x, U v x ≤ w ^ 2) :
      ∀ x, U t x ≤ (2 * w) ^ 2 := by
    have hsub := curvatureNorm_subsolution (I := I) hS hav hvb
    have len : 0 ≤ t - v := sub_nonneg.mpr hvt
    let J := RealTimeInterval.closed v (v + (t - v)) (le_add_of_nonneg_right len)
    have hc : J.carrier ⊆ (RealTimeInterval.closedOpen v b hvb).carrier := by
      intro r hr
      change r ∈ Set.Icc v (v + (t - v)) at hr
      exact ⟨hr.1, by linarith [hr.2]⟩
    have hr : J.regular ⊆ (RealTimeInterval.closedOpen v b hvb).regular := by
      intro r h
      change r ∈ Set.Ioo v (v + (t - v)) at h
      exact ⟨h.1, by linarith [h.2]⟩
    have hlat := curvature_norm_sq_doubling (I := I) S (c0 := 16) (by norm_num)
      hw len htw (hsub.mono hc hr) hv t ⟨hvt, by linarith⟩
    intro x
    simpa only [mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using hlat x
  have room {v w : ℝ} (hav : a ≤ v) (hvb : v < b) (hw : 0 < w)
      (hv : ∀ x, U v x ≤ w ^ 2) : 1 / (16 * w) < b - v := by
    by_contra! h
    obtain ⟨t, ht, x, hx⟩ := unbounded v hav hvb ((2 * w) ^ 2)
    exact (not_lt_of_ge (cap hav hvb hw ht.1 ht.2 (by linarith [ht.2]) hv x)) hx
  have iterate (n : ℕ) : ∀ {v w : ℝ}, a ≤ v → v < b → 0 < w → (∀ x, U v x ≤ w ^ 2) →
      (1 - (1 / 2 : ℝ) ^ n) / (8 * w) ≤ b - v := by
    induction n with
    | zero => intro v w _ hvb _ _; simpa using sub_nonneg.mpr hvb.le
    | succ n ih =>
      intro v w hav hvb hw hv
      let v' := v + 1 / (16 * w)
      have htpos : 0 < 1 / (16 * w) := by positivity
      have hvv' : v < v' := lt_add_of_pos_right _ htpos
      have hv'b : v' < b := by dsimp [v']; linarith [room hav hvb hw hv]
      have hnext := cap hav hvb hw hvv'.le hv'b (by dsimp [v']; linarith) hv
      have step := ih (hav.trans hvv'.le) hv'b (show 0 < 2 * w by positivity) hnext
      calc
        _ = 1 / (16 * w) + (1 - (1 / 2 : ℝ) ^ n) / (8 * (2 * w)) := by
          rw [pow_succ]; field_simp; ring
        _ ≤ _ := by dsimp [v'] at step; linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hlimit : Tendsto (fun n : ℕ => (1 - (1 / 2 : ℝ) ^ n) / (8 * q))
      atTop (𝓝 (1 / (8 * q))) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (8 * q)
  exact le_of_tendsto hlimit (Eventually.of_forall fun n => iterate n has hsb hq initial)
-- End of curvatureNorm_remaining_time_of_unbounded

section MaximalThree

variable {F K N : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)] [CompleteSpace F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J 1 N] [IsManifold J 2 N] [IsManifold J ∞ N] [T2Space N]
  [CompactSpace N] [BoundarylessManifold J N] [VectorBundle ℝ F (TangentSpace J : N → Type _)]

/-- On a closed three-manifold, a finite maximal flow has at least the remaining
time `1/(8q)` whenever its full curvature norm is at most `q` at an earlier time,
including the initial time. -/
theorem curvatureNorm_remaining_time_of_maximal_three {a b : ℝ} {hab : a < b}
    (S : SolutionOn (I := J) (M := N) (RealTimeInterval.closedOpen a b hab))
    (hdim : Module.finrank ℝ F = 3) (hS : IsSolutionOn (I := J) S)
    (hmax : IsMaximalAtEndpoint (I := J) hab S)
    {s q : ℝ} (has : a ≤ s) (hsb : s < b) (hq : 0 < q)
    (initial : ∀ x, nablaKRm04NormSqIntrinsic (I := J) S 0 s x ≤ q ^ 2) :
    1 / (8 * q) ≤ b - s := by
  have unbounded := (rm04NormSqUnboundedAt_iff_rm04NormSqUnboundedOn (I := J) S
    (rm04Realizes_metric (I := J) S)).mp
    (rmUnbounded_of_maximal (I := J) hdim hS hmax (rm04Realizes_metric (I := J) S))
  apply curvatureNorm_remaining_time_of_unbounded S hS _ has hsb hq initial
  intro v _ hvb A
  obtain ⟨B, early⟩ := exists_bound_nablaKRm04NormSqIntrinsic_zero_on_initial_Icc (I := J) hS hvb
  obtain ⟨t, x, ht, large⟩ := unbounded (max A B)
  change t ∈ Set.Ico a b at ht
  have late : v < t := by
    by_contra! h
    exact (not_lt_of_ge (early t x ht.1 h)) ((le_max_right A B).trans_lt large)
  exact ⟨t, ⟨late.le, ht.2⟩, x, (le_max_left A B).trans_lt large⟩
-- End of curvatureNorm_remaining_time_of_maximal_three

end MaximalThree

end RicciFlow.Geometry.Curvature
