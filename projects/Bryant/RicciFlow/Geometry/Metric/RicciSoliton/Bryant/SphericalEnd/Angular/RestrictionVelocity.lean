/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionStep
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionPrincipal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.LevelVelocity

/-! # All positive-order intrinsic derivatives of the normalized level velocity

These estimates use the ambient curvature derivative bounds in the normal chart,
Hamilton's identity and scalar decay. The constants and the starting level may
depend on the order. The construction does not require a new marking on any level.
-/

noncomputable section
open Bundle Function Filter Manifold Set Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "V₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, V₄)
local notation "S" => sphere (0 : V₄) 1
local notation "J" => 𝓡 3
local notation "L∞" => comap (norm : V₄ → ℝ) atTop
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Field" => Tensor0SField (I := I₄) (M := M) (n := ∞)

private def weightedVelocity (s : ℝ) :=
  s • C.levelMetricVelocity s + metricTensorField (C.normalizedLevelMetric s)

private def velocityNumerator (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) :
    (j : ℕ) → Field (2+j)
  | 0 => (1/2 : ℝ) • metricRicci g
  | j+1 => levelNumeratorStep g f (j+1) (velocityNumerator g f j)

private theorem numerator_bound (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    (j : ℕ) : EndScaleJets g f (velocityNumerator g f j) (2+j) := by
  have hr := endScaleJets_of_normSq C (hc.ricci_covariant_decay C)
  induction j with
  | zero => exact hr.smul _
  | succ j ih =>
    exact levelNumeratorStep_scaleJets hs hr
      (endScaleJets_of_normSq C (hc.scalar_covariant_decay C)) _ ih

private theorem numerator_identity (hs : PositiveSolitonChart g f)
    (s : Ioi C.start) (hR : ∀ q : S, metricScalarAt g (C.levelSphereMap s q) < 1) (j : ℕ)
    (q : S) (v : Fin (2+j) → TangentSpace J q) :
    let F := C.levelSphereMap s
    (1 - metricScalarAt g (F q)) ^ (j+1) *
      iterCov (C.normalizedLevelMetric s) 2 (C.weightedVelocity s) j q v =
      velocityNumerator g f j (F q) (fun i => mfderiv J I₄ F q (v i)) := by
  induction j generalizing q with
  | zero =>
    let D := mfderiv J I₄ (C.levelSphereMap s) q
    let p := C.levelSphereMap s q
    let H := C.normalizedLevelMetric s
    have hsmall : 0 < 1 - metricScalarAt g p := sub_pos.mpr (hR q)
    have he : v = vec2 (I := J) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
    have hd : (fun i => D (v i)) = vec2 (I := I₄) (D (v 0)) (D (v 1)) := by
      funext i
      fin_cases i <;> rfl
    change (1 - metricScalarAt g p)^1 *
      ((s : ℝ) * C.levelMetricVelocity s q v + metricTensorField H q v) =
      (1/2 : ℝ) * metricRicci g p (fun i => D (v i))
    have hric : metricRicci g p (vec2 (D (v 0)) (D (v 1))) =
        ricciTensor g p (D (v 0)) (D (v 1)) := metricRicciAt_apply_eq_ricciTensor ..
    have hv := (congrArg (C.levelMetricVelocity s q) he).trans
      (C.levelMetricVelocity_apply s.prop hR q (v 0) (v 1))
    have hm := (congrArg (metricTensorField H q) he).trans
      (metricTensorField_apply H q _)
    rw [pow_one,hd,hric,hv,hm]
    change (1 - metricScalarAt g p) *
      ((s : ℝ) * ((2 * (s : ℝ) * (1 - metricScalarAt g p))⁻¹ *
        ricciTensor g p (D (v 0)) (D (v 1)) - (s : ℝ)⁻¹ * H.inner q (v 0) (v 1)) +
        H.inner q (v 0) (v 1)) = _
    field_simp [(C.start_pos.trans s.prop).ne',hsmall.ne']
    ring
  | succ j ih =>
    have ht := C.covStep_weighted_level_restriction hs s hR j (velocityNumerator g f j)
      (iterCov (C.normalizedLevelMetric s) 2 (C.weightedVelocity s) j) ih q (v 0) (Fin.tail v)
    have hslots : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    have hi : Fin.cons (mfderiv J I₄ (C.levelSphereMap s) q (v 0))
        (fun i => mfderiv J I₄ (C.levelSphereMap s) q (Fin.tail v i)) =
        (fun i => mfderiv J I₄ (C.levelSphereMap s) q (v i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    dsimp only at ht
    rw [hslots] at ht
    exact ht.trans (congrArg (levelNumeratorStep g f (j+1) (velocityNumerator g f j)
      (C.levelSphereMap s q)) hi)

/-- Under all-orders ambient curvature control, the intrinsic positive-order
jets of `s ∂ₛHₛ` are uniformly bounded in the actual metric `Hₛ`. -/
theorem levelMetricVelocity_higher_bounded (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0)) (j : ℕ) (hj : 0 < j) :
    ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ q : S, s * tensor02CovDerivNormWith j (C.levelMetricVelocity s)
      (C.normalizedLevelMetric s) (C.normalizedLevelMetric s) q ≤ B := by
  obtain ⟨K,hK,hbound⟩ := (C.numerator_bound hs hc j).restricted_components C
  let L := (2:ℝ)^(j+1) * K
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨√((3:ℝ)^(2+j) * L^2),Real.sqrt_nonneg _,?_⟩
  filter_upwards [hbound,eventually_comap.mp (hR.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop C.start] with s hb hsmall hst q
  have hs₀ := C.start_pos.trans hst
  have hr (q : S) : metricScalarAt g (C.levelSphereMap s q) < 1/2 := hsmall _
    (by simp [norm_smul,norm_eq_of_mem_sphere q,abs_of_pos hs₀])
  let H := C.normalizedLevelMetric s
  let T := C.weightedVelocity s
  let U := iterCov H 2 T j q
  obtain ⟨b,he⟩ := exists_orthonormal_basis H q
  have hinv := metricInverseInBasis_of_orthonormal H b he
  have hcmp (idx : Fin (2+j) → Fin (Module.finrank ℝ (TangentSpace J q))) :
      |component0S b U idx| ≤ L := by
    let v := fun i => b (idx i)
    let u := 1 - metricScalarAt g (C.levelSphereMap s q)
    have hu : 1/2 ≤ u := by dsimp [u]; linarith only [hr q]
    have hu₀ : 0 ≤ u := by linarith
    have h₁ := C.numerator_identity hs ⟨s,hst⟩ (fun z => (hr z).trans (by norm_num)) j q v
    have h₂ := hb q v fun i => by simp [H,v,he]
    change |U v| ≤ L
    change u^(j+1) * U v = _ at h₁
    rw [← h₁,abs_mul,abs_of_nonneg (pow_nonneg hu₀ _)] at h₂
    have h₃ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hu (j+1)) (abs_nonneg (U v))
    apply (le_div_iff₀' (by positivity : 0 < (1/2:ℝ)^(j+1))).mpr (h₃.trans h₂)
      |>.trans_eq
    dsimp only [L]
    simp [div_eq_mul_inv,mul_comm]
  have hN := normSq0S_le_card_of_component_bound H q (2+j) b hinv U L hL hcmp
  have hdim : Module.finrank ℝ (TangentSpace J q) = 3 := finrank_euclideanSpace_fin
  simp only [hdim, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hN
  have heq : iterCov H 2 T j = s • iterCov H 2 (C.levelMetricVelocity s) j := by
    unfold T weightedVelocity
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    rw [iterCov_add,Geometry.Tensor.iterCov_smul,iterCov_metric_zero,add_zero]
  have hval : U = s • iterCov H 2 (C.levelMetricVelocity s) j q :=
    congrArg (fun F : Tensor0SField (I := J) (M := S) ∞ (2+j) => F q) heq
  rw [tensor02CovDerivNormWith_eq_iterCov _ H j b hinv]
  have h := Real.sqrt_le_sqrt hN
  rw [hval,sqrt_normSq0S_smul,abs_of_pos hs₀] at h
  exact h

end BryantBlueprint.NormalEndChart
