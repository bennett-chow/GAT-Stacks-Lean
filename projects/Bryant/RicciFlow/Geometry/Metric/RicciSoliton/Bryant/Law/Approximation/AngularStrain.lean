/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.NormalRotation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.AngularJets

/-! # Angular Lie derivatives of the normalized level metric

The radial extension used in the given angular derivative estimates provides
coordinates on the sphere. Differentiating its projection along a rotation yields
the commutator between the rotation and projection onto the tangent hyperplane.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantBlueprint.NormalEndChart

local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : E → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; E, (TangentSpace I₄ : M → Type _)⟯

/-- The normalized induced metric on radially extended, projected constant fields. -/
def normalizedAngularPair (s : ℝ) (v w y : E) := (s / 4) * C.polarGram v w (s, y)

private theorem normalizedAngularPair_differentiable {s : ℝ} (hs : C.start < s)
    (v w : E) {θ : E} (hθ : θ ≠ 0) : DifferentiableAt ℝ (C.normalizedAngularPair s v w) θ := by
  let h := (C.polarGram_smoothAt v w (p := (s, θ)) hs hθ).differentiableAt (by simp)
  exact (h.comp θ ((differentiableAt_const s).prodMk differentiableAt_id)).const_mul _

/-- First variations of the angular projections under a skew linear action. -/
theorem rotation_angular_curve (A : E →L[ℝ] E)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) {θ : E} (hθ : ‖θ‖ = 1) :
    let Y (t : ℝ) := θ + t • A θ
    let N (t : ℝ) := radialDirection (Y t)
    Y 0 = θ ∧ HasDerivAt Y (A θ) 0 ∧ N 0 = θ ∧ HasDerivAt N (A θ) 0 ∧
      ∀ u : E, HasDerivAt (fun t => polarTangent (Y t) u)
        (A (angularPart θ u) - angularPart θ (A u)) 0 := by
  let Y (t : ℝ) := θ + t • A θ
  have hY : HasDerivAt Y (A θ) 0 := by
    have h : HasDerivAt Y (0 + (1 : ℝ) • A θ) 0 :=
      (hasDerivAt_const 0 θ).add ((hasDerivAt_id (0 : ℝ)).smul_const (A θ))
    simpa only [zero_add, one_smul] using h
  have hY₀ : Y 0 = θ := by simp [Y]
  have hθ₀ : 0 < ‖θ‖ := by rw [hθ]; norm_num
  have hrad : radialDirection θ = θ := by simp [radialDirection, hθ]
  have horth : ⟪θ, A θ⟫_ℝ = 0 := by
    have h := hA θ θ
    linarith only [h, real_inner_comm (A θ) θ]
  have hrad' : BryantBlueprint.radialDirection θ = θ := hrad
  let N (t : ℝ) := radialDirection (Y t)
  have hN₀ : N 0 = θ := by rw [show N 0 = radialDirection (Y 0) from rfl, hY₀, hrad]
  have hN : HasDerivAt N (A θ) 0 := by
    have hd := (differentiableAt_radialDirection (x := Y 0)
      (by rwa [hY₀])).hasFDerivAt.comp_hasDerivAt 0 hY
    change HasDerivAt (BryantBlueprint.radialDirection ∘ Y) (A θ) 0
    simpa only [Function.comp_def, hY₀, fderiv_radialDirection_apply hθ₀, hθ, hrad', horth,
      zero_smul, sub_zero, inv_one, one_smul] using! hd
  have hP (u : E) : HasDerivAt (fun t => polarTangent (Y t) u)
      (A (angularPart θ u) - angularPart θ (A u)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) u).sub
      ((hN.inner ℝ (hasDerivAt_const 0 u)).smul hN)
    simp only [hN₀, inner_zero_right, zero_add, zero_sub] at h
    have hp : ⟪A θ, u⟫_ℝ = -⟪θ, A u⟫_ℝ := eq_neg_of_add_eq_zero_left (hA θ u)
    have hcoef : A (angularPart θ u) - angularPart θ (A u) =
        -(⟪θ, u⟫_ℝ • A θ + ⟪A θ, u⟫_ℝ • θ) := by
      simp only [angularPart, map_sub, map_smul, hp, neg_smul]
      abel
    rw [hcoef]
    exact h
  exact ⟨hY₀,hY,hN₀,hN,hP⟩

/-- The exact relation between the rotation strain and the angular derivatives specified
in the end input. The two test vectors can be chosen independently of the point. -/
theorem rotationStrainForm_normalized_tangential (A : E →L[ℝ] E)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) {s : ℝ} (hs : C.start < s)
    {θ : E} (hθ : ‖θ‖ = 1) (v w : E) :
    s / 4 * rotationStrainForm C.gram (s • θ) A (angularPart θ v) (angularPart θ w) =
      fderiv ℝ (C.normalizedAngularPair s v w) θ (A θ) +
      C.normalizedAngularPair s (A v) w θ + C.normalizedAngularPair s v (A w) θ := by
  let Y (t : ℝ) := θ + t • A θ
  let N (t : ℝ) := radialDirection (Y t)
  obtain ⟨hY₀,hY,hN₀,hN,hP⟩ := rotation_angular_curve A hA hθ
  change Y 0 = θ at hY₀
  change HasDerivAt Y (A θ) 0 at hY
  change N 0 = θ at hN₀
  change HasDerivAt N (A θ) 0 at hN
  change ∀ u : E, HasDerivAt (fun t => polarTangent (Y t) u)
    (A (angularPart θ u) - angularPart θ (A u)) 0 at hP
  have hθ₀ : 0 < ‖θ‖ := by rw [hθ]; norm_num
  have hrad : radialDirection θ = θ := by simp [radialDirection,hθ]
  have hS₀ : s • N 0 = s • θ := congrArg (s • ·) hN₀
  have hXS : s • θ ∈ C.chart.source := (C.source_iff _).mpr
    (by simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (C.start_pos.trans hs), hθ, mul_one])
  have hGd := (C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hXS)).differentiableAt
    (by simp)
  have hG : HasDerivAt (fun t => C.gram (s • N t)) (fderiv ℝ C.gram (s • θ) (A (s • θ))) 0 := by
    rw [← hS₀] at hGd
    rw [A.map_smul]
    have hh : HasDerivAt (C.gram ∘ (s • N)) (fderiv ℝ C.gram (s • N 0) (s • A θ)) 0 :=
      hGd.hasFDerivAt.comp_hasDerivAt 0 (hN.const_smul s)
    rw [hS₀] at hh
    exact hh
  have he := (((hG.clm_apply (hP v)).clm_apply (hP w)).const_mul (s / 4))
  have hg := (C.normalizedAngularPair_differentiable hs v w
    (θ := Y 0) (by rw [hY₀]; exact norm_pos_iff.mp hθ₀)).hasFDerivAt.comp_hasDerivAt 0 hY
  have hp := hg.unique he
  simp only [hY₀, hS₀, add_apply, sub_apply, map_sub] at hp
  rw [rotationStrainForm_apply, hp]
  simp only [normalizedAngularPair, polarGram, polarPoint, polarTangent, hrad]
  ring


/-- The bounded zeroth and first angular jets imply bounded normalized tangential
strain, uniformly on high levels, for each fixed pair of test fields. -/
theorem BoundedAngularMetricJets.rotation_strain_pair {C : NormalEndChart g f}
    (hj : C.BoundedAngularMetricJets) (A : E →L[ℝ] E)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) (v w : E) :
    ∃ B ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ θ : E, ‖θ‖ = 1 →
      ‖s / 4 * rotationStrainForm C.gram (s • θ) A (angularPart θ v) (angularPart θ w)‖ ≤ B := by
  obtain ⟨D, hD, hd⟩ := hj v w 1
  obtain ⟨K, hK, hk⟩ := hj (A v) w 0
  obtain ⟨J, hJ, hJ'⟩ := hj v (A w) 0
  refine ⟨D * ‖A‖ + K + J, by positivity, ?_⟩
  filter_upwards [hd, hk, hJ', eventually_gt_atTop C.start] with s hd hk hJ' hs
  intro θ hθ
  have h₁ : ‖fderiv ℝ (C.normalizedAngularPair s v w) θ‖ ≤ D := by
    change ‖fderiv ℝ (fun y => (s / 4) * C.polarGram v w (s, y)) θ‖ ≤ D
    simpa only [norm_iteratedFDeriv_one] using hd θ hθ
  have h₂ : ‖C.normalizedAngularPair s (A v) w θ‖ ≤ K := by
    simpa only [normalizedAngularPair, norm_iteratedFDeriv_zero] using hk θ hθ
  have h₃ : ‖C.normalizedAngularPair s v (A w) θ‖ ≤ J := by
    simpa only [normalizedAngularPair, norm_iteratedFDeriv_zero] using hJ' θ hθ
  have hθA : ‖A θ‖ ≤ ‖A‖ := by simpa only [hθ, mul_one] using A.le_opNorm θ
  rw [C.rotationStrainForm_normalized_tangential A hA hs hθ]
  apply (norm_add_le ..).trans (add_le_add _ h₃)
  apply (norm_add_le ..).trans (add_le_add _ h₂)
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₁ hθA (norm_nonneg _) hD)

/-- The orthogonal projection onto the complement of a unit direction as a continuous
linear map, allowing the finite-basis estimate to be used uniformly for all slots. -/
private def angularProjection (θ : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ θ).smulRight θ

private theorem angularProjection_apply (θ v : E) : angularProjection θ v = angularPart θ v := rfl

/-- Uniform normalized angular Lie-strain estimate on a whole level, with its
dependence on both test vectors displayed explicitly. -/
theorem BoundedAngularMetricJets.rotation_tangential_bound {C : NormalEndChart g f}
    (hj : C.BoundedAngularMetricJets) (A : E →L[ℝ] E)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) :
    ∃ B ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ θ : E, ‖θ‖ = 1 → ∀ v w : E,
      ‖s / 4 * rotationStrainForm C.gram (s • θ) A (angularPart θ v) (angularPart θ w)‖ ≤
        B * ‖v‖ * ‖w‖ := by
  classical
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  choose K hK h using fun i j : Fin 4 => hj.rotation_strain_pair A hA (e i) (e j)
  let B := ∑ i, ∑ j, K i j
  have hKi (i j : Fin 4) : K i j ≤ B :=
    (Finset.single_le_sum (f := K i) (fun a _ => hK i a) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, K i j)
        (fun a _ => Finset.sum_nonneg (fun b _ => hK a b)) (Finset.mem_univ i))
  refine ⟨16 * B, mul_nonneg (by norm_num) ((hK 0 0).trans (hKi 0 0)), ?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (h i))]
    with s hs
  intro θ hθ v w
  let P := angularProjection θ
  let T := (s / 4) • (rotationStrainForm C.gram (s • θ) A).bilinearComp P P
  have hT (a b : E) :
      T a b = s / 4 * rotationStrainForm C.gram (s • θ) A (angularPart θ a) (angularPart θ b) := rfl
  have hunit (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖T a b‖ ≤ 16 * B := by
    have hcomp (i j : Fin 4) : ‖T (e i) (e j)‖ ≤ B := (hs i j θ hθ).trans (hKi i j)
    exact (norm_form_unit_le_of_basis e T hcomp a b ha hb).trans_eq (by norm_num)
  rw [← hT]
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  have hu (z : E) (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have ht := hunit (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) (hu v hv) (hu w hw)
  simp only [map_smul, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
    (norm_nonneg _))] at ht
  field_simp [norm_pos_iff.mpr hv, norm_pos_iff.mpr hw] at ht
  rw [Real.norm_eq_abs]
  linarith only [ht]

end BryantBlueprint.NormalEndChart
