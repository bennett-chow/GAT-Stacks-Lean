/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Spectral.FiniteDimensional.LowSpectralCluster
import DifferentialGeometry.Geometry.Curvature.ConformalRoundCylinderComparison
import DifferentialGeometry.Geometry.Curvature.ConformalOperatorIncrement
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.ScalarRounding

/-!
# A lower bound for every plane in the rounding collar

The normalized cylinder operator is a projection of rank one.
Only the incoming operator is compared to this projection.
We combine two lower bounds before taking the infimum.
The pointwise results allow a general smooth function of height.
The last theorem uses the cap profile of DifferentialGeometry.

The normalization follows Kleiner and Lott, Lemma 72.1.
The height and frame calculations use Ziyang Qin’s cylinder and
conformal curvature lemmas in DifferentialGeometry.
-/

open scoped InnerProductSpace
open DifferentialGeometry.Analysis

noncomputable section

namespace RicciFlow.Poincare.CollarGain

-- BEGIN READER mix
theorem mix {a b μ q t α δ η : ℝ}
    (hmin : μ ≤ a) (hproj : q - δ ≤ a) (hm : |μ| ≤ δ)
    (ht : 1 ≤ t) (hα : 0 ≤ α) (hαt : α ≤ t)
    (hinc : α * (1 - q) - η ≤ b - t * a) :
    μ + α * (1 - 2 * δ) - η - (t - 1) * δ ≤ b := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hm
  have h₁ := mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr hαt)
  have h₂ := mul_le_mul_of_nonneg_left hproj hα
  have h₃ := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr ht)
  have h₄ := mul_le_mul_of_nonneg_left hhi hα
  linarith
-- END READER mix

abbrev E := EuclideanSpace ℝ (Fin 3)

def least (A : E →L[ℝ] E) : ℝ := ⨅ x : {x : E // x ≠ 0}, A.rayleighQuotient x

-- BEGIN READER every_plane
theorem every_plane (A B : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    {v : E} (hv : ‖v‖ = 1) {δ t α η : ℝ}
    (hclose : ∀ x : E, ‖(A - InnerProductSpace.rankOne ℝ v v) x‖ ≤ δ * ‖x‖)
    (ht : 1 ≤ t) (hα : 0 ≤ α) (hαt : α ≤ t)
    (hinc : ∀ x : E, ‖x‖ = 1 →
      α * (1 - ⟪v, x⟫_ℝ ^ 2) - η ≤ ⟪(B - t • A) x, x⟫_ℝ)
    (w : E) (hw : ‖w‖ = 1) :
    least A + α * (1 - 2 * δ) - η - (t - 1) * δ ≤ ⟪B w, w⟫_ℝ := by
  obtain ⟨_, _, _, hμ, _, _⟩ :=
    exists_unit_least_eigenvector_low_cluster A hA hv hclose
  obtain ⟨_, _, _, hmin⟩ := exists_unit_eigenvector_iInf_rayleigh A hA
  have herr : |⟪A w, w⟫_ℝ - ⟪v, w⟫_ℝ ^ 2| ≤ δ := by
    have h := (abs_real_inner_le_norm ((A - InnerProductSpace.rankOne ℝ v v) w) w).trans
      (mul_le_mul_of_nonneg_right (hclose w) (norm_nonneg w))
    simpa only [sub_apply, InnerProductSpace.rankOne_apply,
      inner_sub_left, real_inner_smul_left, pow_two, hw, mul_one] using h
  have hi := hinc w hw
  simp only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left] at hi
  have hp : ⟪v, w⟫_ℝ ^ 2 - δ ≤ ⟪A w, w⟫_ℝ := by linarith [(abs_le.mp herr).1]
  exact mix (hmin w hw) hp hμ ht hα hαt hi
-- END READER every_plane

-- BEGIN READER least_gain
theorem least_gain (A B : E →L[ℝ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {v : E} (hv : ‖v‖ = 1) {δ t α η : ℝ}
    (hclose : ∀ x : E, ‖(A - InnerProductSpace.rankOne ℝ v v) x‖ ≤ δ * ‖x‖)
    (ht : 1 ≤ t) (hα : 0 ≤ α) (hαt : α ≤ t)
    (hinc : ∀ x : E, ‖x‖ = 1 →
      α * (1 - ⟪v, x⟫_ℝ ^ 2) - η ≤ ⟪(B - t • A) x, x⟫_ℝ) :
    least A + α * (1 - 2 * δ) - η - (t - 1) * δ ≤ least B := by
  obtain ⟨w, hw, heig, _⟩ := exists_unit_eigenvector_iInf_rayleigh B hB
  have h := every_plane A B hA hv hclose ht hα hαt hinc w hw
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at h
  exact h
-- END READER least_gain

-- BEGIN READER budget
theorem budget {F p D ε : ℝ}
    (hF : F ≤ 0) (hf : |F| ≤ D / 10000) (hp : 0 ≤ p) (hr : p ≤ D / 10000)
    (hsmall : D ≤ 1 / 10000)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 100000000) :
    let t := Real.exp (-2 * F)
    1 ≤ t ∧ t - 1 ≤ D / 100 ∧
      2 * t * (96 * ε * p + 2 * p ^ 2) ≤ D / 100 := by
  have h := Real.abs_exp_sub_one_le (show |-2 * F| ≤ 1 by
    rw [abs_mul]
    norm_num
    linarith)
  have ht : 1 ≤ Real.exp (-2 * F) := Real.one_le_exp_iff.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr ht), abs_mul] at h
  norm_num at h
  have ht' : Real.exp (-2 * F) - 1 ≤ D / 100 := by
    simp only [neg_mul]
    linarith
  have hpp : p ^ 2 ≤ p := by nlinarith
  have hep : 96 * ε * p ≤ p := by
    exact mul_le_of_le_one_left hp (by linarith)
  have hu : Real.exp (-2 * F) ≤ 2 := by linarith
  refine ⟨ht, ht', ?_⟩
  have hw := mul_le_mul_of_nonneg_right hu (show 0 ≤ 96 * ε * p + 2 * p ^ 2 by positivity)
  linarith
-- END READER budget

-- BEGIN READER four_thirds
theorem four_thirds {t δ D η : ℝ}
    (ht : 1 ≤ t) (hgap : t - 1 ≤ D / 100) (hD : 0 ≤ D)
    (hδ : δ ≤ 1 / 100) (hη : η ≤ D / 100) :
    4 * D / 3 ≤ (3 * D / 2) * (1 - 2 * δ) - η - (t - 1) * δ := by
  have ha := mul_le_mul_of_nonneg_left hδ hD
  have hb := mul_le_mul_of_nonneg_left hδ (sub_nonneg.mpr ht)
  linarith
-- END READER four_thirds

-- BEGIN READER example_profile
theorem example_profile {u : ℝ} (hu : 128 ≤ u) :
    let b := Real.exp (-u)
    let D := u ^ 3 * (u - 2) * b
    0 < D ∧ D ≤ 1 / 10000 ∧ max |-b| |u ^ 2 * b| ≤ D / 10000 := by
  have hu0 : 0 < u := by linarith
  have h₁ : 1 ≤ u ^ 2 := by nlinarith
  have h₂ : 10000 ≤ u * (u - 2) := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg u)
  have h₄ : 10000 * u ^ 2 ≤ u ^ 3 * (u - 2) := by linarith
  have h₅ : (128 : ℝ) ^ 5 ≤ u ^ 5 := by gcongr
  have he := Real.pow_div_factorial_le_exp u hu0.le 9
  norm_num [Nat.factorial] at he
  have hbig := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ u ^ 4 by positivity)
  have hc : 10000 * (u ^ 3 * (u - 2)) ≤ Real.exp u := by
    linarith only [he, hbig, show 0 ≤ u ^ 3 by positivity, show 0 ≤ u ^ 4 by positivity]
  dsimp only
  refine ⟨by have : 0 < u - 2 := by linarith
             positivity, ?_, ?_⟩
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (by norm_num)]
    linarith
  · have hb := Real.exp_pos (-u)
    rw [abs_neg, abs_of_pos hb, abs_of_pos (show 0 < u ^ 2 * Real.exp (-u) by positivity),
      max_eq_right (le_mul_of_one_le_left hb.le h₁)]
    linarith [mul_le_mul_of_nonneg_right h₄ hb.le]
-- END READER example_profile

-- BEGIN READER round_pair
theorem round_pair {F p D : ℝ} (hF : F ≤ 0) (hd : 0 < D) (hs : D ≤ 1 / 10000)
    (hr : max |F| |p| ≤ D / 10000) :
    let t := Real.exp (-2 * F)
    2 * D ≤ 2 * t * D ∧ 2 * t * D < 1 / 2 ∧
      |t * (1 - 2 * p ^ 2) - 1| ≤ D / 100 := by
  obtain ⟨ht, ht', he⟩ := budget hF ((le_max_left _ _).trans hr) (abs_nonneg _)
    ((le_max_right _ _).trans hr) hs (le_refl 0) (by norm_num)
  simp only [mul_zero, zero_mul, zero_add, sq_abs] at he
  have hb : Real.exp (-2 * F) ≤ 2 := by linarith
  have hlo := mul_le_mul_of_nonneg_right ht hd.le
  have hhi := mul_le_mul_of_nonneg_right hb hd.le
  have hp : 0 ≤ Real.exp (-2 * F) * p ^ 2 := by positivity
  dsimp only
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
-- END READER round_pair

-- BEGIN READER round_min
theorem round_min {r c : ℝ} (h : r ≤ c) :
    IsLeast (Set.range (fun a : Set.Icc (0 : ℝ) 1 =>
      (1 - a.val) * c + a.val * r)) r := by
  constructor
  · exact ⟨⟨1, by norm_num⟩, by simp⟩
  · rintro _ ⟨a, rfl⟩
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr a.property.2)]
-- END READER round_min

-- BEGIN READER operator_gain
theorem operator_gain (A B : E →L[ℝ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {v : E} (hv : ‖v‖ = 1) {F p D ε s : ℝ}
    (hF : F ≤ 0) (hf : |F| ≤ D / 10000) (hp : 0 ≤ p) (hr : p ≤ D / 10000)
    (hD : 0 ≤ D) (hsmall : D ≤ 1 / 10000)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 100000000) (hs : 3 / 4 ≤ s)
    (hclose : ∀ x : E, ‖(A - InnerProductSpace.rankOne ℝ v v) x‖ ≤ 7207 * ε * ‖x‖)
    (hinc : ∀ x : E,
      let t := Real.exp (-2 * F)
      2 * t * D * s * (‖x‖ ^ 2 - ⟪v, x⟫_ℝ ^ 2) -
        2 * t * (96 * ε * p + 2 * p ^ 2) * ‖x‖ ^ 2 ≤ ⟪(B - t • A) x, x⟫_ℝ) :
    least A + 4 * D / 3 ≤ least B := by
  let t := Real.exp (-2 * F)
  let η := 2 * t * (96 * ε * p + 2 * p ^ 2)
  obtain ⟨ht, hgap, hη⟩ := budget hF hf hp hr hsmall he he'
  have hs' : 3 * D / 2 ≤ 2 * t * D * s := by
    have ht' : 3 / 4 ≤ t * s := by
      change 1 ≤ t at ht
      nlinarith
    linarith [mul_le_mul_of_nonneg_right ht' hD]
  have hunit (x : E) (hx : ‖x‖ = 1) :
      (3 * D / 2) * (1 - ⟪v, x⟫_ℝ ^ 2) - η ≤ ⟪(B - t • A) x, x⟫_ℝ := by
    have hc := abs_real_inner_le_norm v x
    rw [hv, hx, one_mul] at hc
    have hq : 0 ≤ 1 - ⟪v, x⟫_ℝ ^ 2 := by nlinarith [(abs_le.mp hc).1, (abs_le.mp hc).2]
    have hi := hinc x
    simp only [hx, one_pow, mul_one] at hi
    exact (sub_le_sub (mul_le_mul_of_nonneg_right hs' hq) (le_refl η)).trans hi
  have hlow := least_gain A B hA hB hv hclose ht (by positivity) (by linarith) hunit
  have hc := four_thirds ht hgap hD (show 7207 * ε ≤ 1 / 100 by linarith) hη
  linarith
-- END READER operator_gain

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.PDE.RicciFlow.StandardCap
open scoped Manifold ContDiff

abbrev Cyl := Metric.sphere (0 : E) 1 × ℝ
abbrev I := (𝓡 2).prod 𝓘(ℝ)
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
abbrev product := roundCylinderMetric (E := E) (n := 2)
variable {U : TopologicalSpace.Opens Cyl}
abbrev z (x : U) := (x : Cyl).2

-- BEGIN READER smooth_z
theorem smooth_z (U : TopologicalSpace.Opens Cyl) : ContMDiff I 𝓘(ℝ) ∞ (@z U) := by
  exact contMDiff_snd.comp (contMDiff_subtype_val (I := I) (U := U))
-- END READER smooth_z

abbrev refMetric (U : TopologicalSpace.Opens Cyl) := product.restrictOpen U

-- BEGIN READER axis
theorem axis (x : U) :
    (refMetric U).inner x (gradFun (refMetric U) z x) (gradFun (refMetric U) z x) = 1 ∧
      ∀ v w : TangentSpace I x, hessFun (refMetric U) z x v w = 0 := by
  let sphere := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  constructor
  · have pull := gradFun_restrictOpen product U Prod.snd x mdifferentiableAt_snd
    rw [mfderiv_subtype_val_apply] at pull
    have hz : gradFun (refMetric U) z x = cylinderAxis (I := 𝓡 2) (x : Cyl) :=
      pull.trans (gradFun_height_eq_cylinderAxis sphere (x : Cyl))
    change product.inner (x : Cyl) _ _ = 1
    erw [hz]
    exact cylinderMetric_axis_unit sphere (x : Cyl)
  · intro v w
    apply (hessFun_restrictOpen_of_contMDiff product U Prod.snd contMDiff_snd x v w).trans
    exact DifferentialGeometry.Geometry.Connection.hessFun_height_cylinderMetric sphere
      (x : Cyl) _ _
-- END READER axis

-- BEGIN READER height_bound
theorem height_bound (g : SmoothRiemannianMetric I U) (x : U)
    (h : metricDerivNorm 0 g (refMetric U) (refMetric U) x ≤ 1 / 4) :
    3 / 4 ≤ g.inner x (gradFun g z x) (gradFun g z x) := by
  have he : MetricUniformEquivalentOn {x} (refMetric U) g (1 - (1 / 4 : ℝ))⁻¹ := by
    apply metricUniformEquivalentOn_of_quadFormDiff (by norm_num) (by norm_num)
    intro y hy v
    obtain rfl : y = x := hy
    have hn := metric_inner_self_nonneg (refMetric U) y v
    have hc := metricDifference_abs_le g (refMetric U) (refMetric U) y v v
    rw [mul_assoc, Real.mul_self_sqrt hn] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right h hn)
  have hi := inner_gradFun_le_of_metricUniformEquivalentOn g (refMetric U)
    (metricUniformEquivalentOn_symm he) z (Set.mem_singleton x)
  rw [(axis x).1] at hi
  norm_num only at hi
  linarith
-- END READER height_bound

abbrev rounded (g : SmoothRiemannianMetric I U) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :=
  conformalMetricOfContDiff g (fun y => f (z y)) (hf.contMDiff.comp (smooth_z U))

abbrev nu (g : SmoothRiemannianMetric I U) (x : U) :=
  2 * leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x)

def near (g : SmoothRiemannianMetric I U) (x : U) : Prop :=
  ∀ k : ℕ, k ≤ 2 → metricDerivNorm k g (refMetric U) (refMetric U) x ≤ 1 / 100000000

-- BEGIN READER plane_min
theorem plane_min (g : SmoothRiemannianMetric I U) (x : U) (hg : near g x)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hF : f (z x) ≤ 0) (hd : 0 ≤ -deriv (deriv f) (z x))
    (hd' : -deriv (deriv f) (z x) ≤ 1 / 10000)
    (hr : max |f (z x)| |deriv f (z x)| ≤ -deriv (deriv f) (z x) / 10000) :
    nu g x + 4 * (-deriv (deriv f) (z x)) / 3 ≤ nu (rounded g hf) x := by
  let B : Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
    (DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x).choose.reindex
      (finCongr (by change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3; simp))
  have hb : OrthonormalBasisAt g x B := by
    intro i j
    unfold B
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply,
      (DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x).choose_spec]
    simp only [Equiv.apply_eq_iff_eq, delta3]
  let B' := conformalBasisAt (fun y : U => f (z y)) x B
  have hb' : OrthonormalBasisAt (rounded g hf) x B' :=
    conformalBasisAt_orthonormal g _ (hf.contMDiff.comp (smooth_z U)) x B hb
  let P := traceNormalizedCurvatureOperatorAt g x B
  let Q := traceNormalizedCurvatureOperatorAt (rounded g hf) x B'
  let w := bivectorDifferentialAt z x B
  let v := NormedSpace.normalize w
  let ε : ℝ := 1 / 100000000
  obtain ⟨hv, hc⟩ := normalized_height_rankOne_approx_of_roundCylinder_metric_jets
    U g x ε (by norm_num [ε]) hg B hb
  change ‖P - InnerProductSpace.rankOne ℝ v v‖ ≤ 7207 * ε at hc
  have hclose (y : E) : ‖(P - InnerProductSpace.rankOne ℝ v v) y‖ ≤ 7207 * ε * ‖y‖ :=
    ((P - InnerProductSpace.rankOne ℝ v v).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg y))
  have hs : 3 / 4 ≤ ‖w‖ ^ 2 := by
    rw [show ‖w‖ ^ 2 = _ from norm_sq_bivectorDifferentialAt g z x B hb]
    exact height_bound g x ((hg 0 (by decide)).trans (by norm_num))
  have hP : IsSelfAdjoint P := traceNormalizedCurvatureOperatorAt_isSelfAdjoint g x B
  have hQ : IsSelfAdjoint Q := traceNormalizedCurvatureOperatorAt_isSelfAdjoint (rounded g hf) x B'
  have h := operator_gain P Q hP hQ hv hF ((le_max_left _ _).trans hr)
    (abs_nonneg _) ((le_max_right _ _).trans hr) hd hd'
    (by norm_num [ε] : 0 ≤ ε) le_rfl hs hclose (by
      intro y
      have hi := traceNormalizedCurvatureOperatorAt_comp_increment_lower
        (refMetric U) g z (smooth_z U) f hf x ε (by norm_num [ε])
        (fun k hk => hg k (hk.trans (by decide))) (axis x).1 (axis x).2 B hb y
      simpa only [P, Q, B', v, w, rounded, sub_apply, smul_apply, inner_sub_left,
        real_inner_smul_left, sq_abs, neg_mul] using hi)
  unfold least P Q at h
  rw [iInf_rayleigh_traceNormalizedCurvatureOperatorAt g x B hb,
      iInf_rayleigh_traceNormalizedCurvatureOperatorAt (rounded g hf) x B' hb'] at h
  exact h
-- END READER plane_min

-- BEGIN READER scalar
theorem scalar (g : SmoothRiemannianMetric I U) (x : U) (hg : near g x)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hF : f (z x) ≤ 0) (hd : 0 ≤ -deriv (deriv f) (z x))
    (hd' : -deriv (deriv f) (z x) ≤ 1 / 10000)
    (hr : max |f (z x)| |deriv f (z x)| ≤ -deriv (deriv f) (z x) / 10000) :
    metricScalarAt g x + 2 * (-deriv (deriv f) (z x)) ≤ metricScalarAt (rounded g hf) x := by
  have hj (k : ℕ) (hk : k ≤ 2) :
      metricDerivNorm k g (refMetric U) (refMetric U) x ≤ 1 / 10000 :=
    (hg k hk).trans (by norm_num)
  have hc := abs_scalar_curvature_restricted_roundCylinder_sub_one_le
    U g x (1 / 10000) (by norm_num) hj
  have hR : 0 ≤ metricScalarAt g x := by linarith [(abs_le.mp hc).1]
  have hp := (le_max_right _ _).trans hr
  have hp' : (deriv f (z x)) ^ 2 ≤ -deriv (deriv f) (z x) / 100 := by
    nlinarith [sq_abs (deriv f (z x)), abs_nonneg (deriv f (z x))]
  exact scalar_conformal_improvement_of_parallel_unit_gradient
    (refMetric U) g z (smooth_z U) f hf (by simp) x (1 / 10000) (by norm_num)
    (fun k hk => hj k (hk.trans (by decide))) (axis x).1 (axis x).2 hR hF (by linarith) hp'
-- END READER scalar


-- BEGIN READER strict
theorem strict (g : SmoothRiemannianMetric I U) (x : U) (hg : near g x)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hF : f (z x) ≤ 0) (hd : 0 < -deriv (deriv f) (z x))
    (hd' : -deriv (deriv f) (z x) ≤ 1 / 10000)
    (hr : max |f (z x)| |deriv f (z x)| ≤ -deriv (deriv f) (z x) / 10000) :
    let D := -deriv (deriv f) (z x)
    metricScalarAt g x + D < metricScalarAt (rounded g hf) x ∧
      nu g x + D < nu (rounded g hf) x := by
  dsimp only
  constructor
  · linarith only [hd, scalar g x hg f hf hF hd.le hd' hr]
  · linarith only [hd, plane_min g x hg f hf hF hd.le hd' hr]
-- END READER strict

-- BEGIN READER fixed_collar
theorem fixed_collar :
    ∃ A : ℝ, 0 < A ∧ 2 * A < 1 / 2 ∧
      ∀ g : SmoothRiemannianMetric I (roundingCollar A),
        metricDerivENormSupOn Set.univ 2 g (roundingReference A) (roundingReference A) <
          ENNReal.ofReal (1 / 100000000 : ℝ) →
        ∀ x : roundingCollar A,
          let D := -deriv (deriv conformalFactor) (z x)
          0 < D ∧ metricScalarAt g x + D < metricScalarAt (roundingMetric A g) x ∧
            nu g x + D < nu (roundingMetric A g) x := by
  obtain ⟨A, hA, ha, _, hprofile, hn⟩ :=
    exists_conformal_collar (ε := 1 / 10000) (by norm_num)
  refine ⟨A, hA, ha, ?_⟩
  intro g hclose x
  have hg : near g x := fun _ hk =>
    (metricDerivNorm_lt_of_sup_lt Set.univ 2 g (roundingReference A) (roundingReference A)
      hclose hk (Set.mem_univ x)).le
  obtain ⟨hF, _, hneg, hr⟩ := hprofile (z x) x.property
  have hd := neg_pos.mpr hneg
  have hbound := norm_iteratedDeriv_le_intervalDerivativeNorm contDiff_conformalFactor
    (m := 2) (j := 2) le_rfl
    (show z x ∈ Set.Icc (-A) 0 from ⟨x.property.1.le, x.property.2.le⟩)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    Real.norm_eq_abs, abs_of_neg hneg] at hbound
  refine ⟨hd, strict g x hg conformalFactor contDiff_conformalFactor hF.le hd
    (hbound.trans hn.le) ?_⟩
  linarith only [hr]
-- END READER fixed_collar


end RicciFlow.Poincare.CollarGain
