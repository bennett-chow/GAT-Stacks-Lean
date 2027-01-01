/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CorrectedNormLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingLevels

/-! # Return from normalized cylinder limits to intrinsic level suprema -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- The strict gap between the cylindrical loss exponent and the improvement
exponent permits one fixed choice of interior time before choosing the bad radii. -/
theorem exists_comparison_ratio (K : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1/2 ∧ τ ^ (3 / 8 : ℝ) * (K * τ ^ (-1 / 4 : ℝ) + 1) < 1 := by
  let J := 𝓝[>] (0 : ℝ)
  have hz (p : ℝ) (hp : 0 < p) : Tendsto (fun τ : ℝ => τ ^ p) J (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow hp.ne'] using h
  have h := (tendsto_const_nhds (x := K)).mul (hz (1/8) (by norm_num)) |>.add
    (hz (3/8) (by norm_num))
  rw [mul_zero,zero_add] at h
  have hpos : ∀ᶠ τ in J, 0 < τ := self_mem_nhdsWithin
  have hhlf : ∀ᶠ τ in J, τ < (1/2 : ℝ) :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ,hp,hhalf,ht⟩ := (hpos.and (hhlf.and (h.eventually (gt_mem_nhds zero_lt_one)))).exists
  refine ⟨τ,hp,hhalf,?_⟩
  calc τ ^ (3/8 : ℝ) * (K * τ ^ (-1/4 : ℝ) + 1) =
      K * (τ ^ (3/8 : ℝ) * τ ^ (-1/4 : ℝ)) + τ ^ (3/8 : ℝ) := by ring
       _ = K * τ ^ (1/8 : ℝ) + τ ^ (3/8 : ℝ) := by rw [← Real.rpow_add hp]; norm_num
       _ < 1 := ht

/-- Uniform return from the cylinder at one positive relative height. Joint bounds
near each direction of the compact link control the actual optimizing level norm. -/
theorem level_comparison_of_directional_limits (C : NormalEndChart g f) (H : Two)
    {R c d : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hd : ∀ i, 0 < d i)
    {τ D b₀ : ℝ} (hτ : 0 < τ)
    (hlim : ∀ θ : RoundLink, ∃ u : ℝ, u < D ∧
      Tendsto (fun q : ℕ × RoundLink =>
        let t := 1-τ
        let y : Cart := q.2
        let F := normalMovingForm C (R q.1) (R q.1*d q.1)⁻¹ t (correctedStrain g H (c q.1)) y
        let V := normalMovingForm C (R q.1) 1 t (metricRicci g) y
        √(matrixTensorNormSq (formMatrix (polarGramModel C (R q.1) t y)) (formMatrix (F-b₀ • V))))
        (atTop ×ˢ 𝓝 θ) (𝓝 u)) :
    ∀ᶠ i in atTop, modeError (onLevel C H (τ*R i)) (onLevel C (metricRicci g) (τ*R i)) ≤ D*d i := by
  let F i (y : RoundLink) := √(matrixTensorNormSq (formMatrix (polarGramModel C (R i) (1-τ) y))
    (formMatrix (normalMovingForm C (R i) (R i*d i)⁻¹ (1-τ) (correctedStrain g H (c i)) y -
      b₀ • normalMovingForm C (R i) 1 (1-τ) (metricRicci g) y)))
  have hloc (y : RoundLink) : ∀ᶠ q : ℕ × RoundLink in atTop ×ˢ 𝓝 y, F q.1 q.2 ≤ D := by
    obtain ⟨u,hu,hv⟩ := hlim y
    exact (hv.eventually (gt_mem_nhds hu)).mono fun _ h => h.le
  have hq : ∀ᶠ q : ℕ × RoundLink in atTop ×ˢ 𝓝ˢ (univ : Set RoundLink), F q.1 q.2 ≤ D :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun y _ => hloc y
  have hlevel := (hR.const_mul_atTop hτ).eventually_gt_atTop C.start
  filter_upwards [hq.curry,hlevel,hR.eventually_gt_atTop 0] with i hi hlev hr
  let a := c i + R i * d i * b₀
  let Z := correctedStrain g H a
  obtain ⟨θ,hθ⟩ := exists_norm_maximizing_direction C Z hlev
  have hθ' : ‖(θ : Cart)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hV := hi.self_of_nhdsSet θ (mem_univ θ)
  have he := corrected_level_matrix_norm C H hr (hd i) hlev (c i) b₀ hθ'
  change F i θ = _ at he
  rw [he] at hV
  have hnorm := (div_le_iff₀ (hd i)).mp hV
  apply (modeError_le _ _ a).trans
  rw [← onLevel_corrected]
  exact hθ.trans_le hnorm

end BryantLaw
