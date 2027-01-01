import RicciFlow.CheegerNaber2015.FourManifold.Attaching.RadialPerturbation
import Mathlib.Analysis.Normed.Affine.Convex

/-! The unit-sphere first-jet norm controls global homogeneous displacement. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Topology.Manifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The first-jet error against the identity on the unit sphere, using the canonical
degree-one homogeneous extension in the ambient Euclidean coordinates. -/
def RoundLiftFirstJetBound (L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S) (c : ℝ) : Prop :=
  ∀ z : S, ‖(L z : V) - z‖ ≤ c ∧
    ‖fderiv ℝ (fun x : V => sphereRadialExtension L x - x) (z : V)‖ ≤ c

theorem RoundLiftFirstJetBound.lipschitz {L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S} {c : ℝ≥0}
    (hb : RoundLiftFirstJetBound L c) :
    LipschitzWith c (fun x : V => sphereRadialExtension L x - x) := by
  let b (x : V) := sphereRadialExtension L x - x
  have hb₀ : b 0 = 0 := by simp [b,sphereRadialExtension]
  have hrad (r : ℝ) (hr : 0 < r) (z : S) : b (r • (z : V)) = r • ((L z : V) - z) := by
    dsimp only [b]
    rw [sphereRadialExtension_pos_smul _ _ hr,smul_sub]
  have hz (z : S) : b z = (L z : V) - z := by simp [b,sphereRadialExtension_apply_sphere]
  let a : S := Classical.choice (NormedSpace.sphere_nonempty_rclike ℝ (r := (1 : ℝ)) zero_le_one)
  have hh (r : ℝ) (hr : 0 < r) (x : V) : b (r • x) = r • b x := by
    by_cases hx : x = 0
    · simp [hx,hb₀]
    let z := sphereDirection a x
    have he : ‖x‖ • (z : V) = x := norm_smul_sphereDirection a hx
    conv_lhs => rw [← he,smul_smul]
    conv_rhs => arg 2; rw [← he]
    rw [hrad _ (mul_pos hr (norm_pos_iff.mpr hx)),hrad _ (norm_pos_iff.mpr hx),smul_smul]
  have hmul (r : ℝ) (hr : 0 < r) (x : V) : fderiv ℝ b (r • x) = fderiv ℝ b x := by
    apply smul_right_injective _ hr.ne'
    change r • fderiv ℝ b (r • x) = r • fderiv ℝ b x
    rw [← fderiv_comp_smul]
    change fderiv ℝ (fun y => b (r • y)) x = _
    simp_rw [hh _ hr]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := b) r) x
  have hnorm (x : V) : ‖b x‖ ≤ c * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx,hb₀]
    let z := sphereDirection a x
    have he : ‖x‖ • (z : V) = x := norm_smul_sphereDirection a hx
    conv_lhs => rw [← he,hh _ (norm_pos_iff.mpr hx),norm_smul,Real.norm_of_nonneg (norm_nonneg x)]
    rw [hz,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb z).1 (norm_nonneg _)
  have hder (x : V) (hx : x ≠ 0) : ‖fderiv ℝ b x‖ ≤ c := by
    let z := sphereDirection a x
    have he : ‖x‖ • (z : V) = x := norm_smul_sphereDirection a hx
    rw [← he,hmul _ (norm_pos_iff.mpr hx)]
    exact (hb z).2
  have hs : ContDiffOn ℝ ∞ b ({0}ᶜ : Set V) :=
    (contDiffOn_sphereRadialExtension L L.contMDiff).sub contDiffOn_id
  change LipschitzWith c b
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hxy : 0 ∈ segment ℝ x y
  · have he := dist_add_dist_of_mem_segment hxy
    rw [dist_zero_right,dist_zero_left] at he
    rw [dist_eq_norm,← he,mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hnorm x) (hnorm y))
  · have hn (z : V) (hz : z ∈ segment ℝ x y) : z ≠ 0 := fun he => hxy (he ▸ hz)
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hs.contDiffAt (isOpen_compl_singleton.mem_nhds (hn z hz))).differentiableAt
        (by simp)) (fun z hz => hder z (hn z hz)) (right_mem_segment ..) (left_mem_segment ..)

end DifferentialGeometry.FourManifold
