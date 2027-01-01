import RicciFlow.CheegerNaber2015.FourManifold.Attaching.Isotopy
import DifferentialGeometry.Topology.Manifold.SphereDirection
import DifferentialGeometry.Topology.Manifold.SphereRadialSuspension
import DifferentialGeometry.Topology.Diffeomorph.Perturbation

/-! Small homogeneous perturbations of the identity induce sphere diffeomorphisms. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Topology.Manifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

set_option synthInstance.maxHeartbeats 160000 in
-- Resolving geometric series in the four-dimensional operator algebra uses the Banach instance.
private theorem perturb_homeomorph (b : V → V) {c : ℝ≥0} (hc : c < 1) (hb : LipschitzWith c b)
    (hb₀ : b 0 = 0) (hs : ContDiffOn ℝ ∞ b ({0}ᶜ : Set V)) :
    ∃ h : V ≃ₜ V, (∀ x, h x = x + b x) ∧ h 0 = 0 ∧
      ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ h.symm x := by
  have ha : ApproximatesLinearOn (fun x => x + b x)
      (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) univ c := by
    intro x _ y _
    convert hb.norm_sub_le x y using 1
    congr 1
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    abel
  let h := ha.toHomeomorph (f' := ContinuousLinearEquiv.refl ℝ V) (fun x => x + b x)
    (Or.inr (by simpa using hc))
  have h₀ : h 0 = 0 := by change 0 + b 0 = 0; simp [hb₀]
  refine ⟨h,fun _ => rfl,h₀,fun x hx => ?_⟩
  have hh : h.symm x ≠ 0 := fun he => hx (by rw [← h.apply_symm_apply x,he,h₀])
  have hd := hs.contDiffAt (isOpen_compl_singleton.mem_nhds hh)
  have hu : IsUnit (1 + fderiv ℝ b (h.symm x)) := by
    have hnorm : ‖-fderiv ℝ b (h.symm x)‖ < 1 := by
      rw [norm_neg]
      exact (norm_fderiv_le_of_lipschitz ℝ hb).trans_lt (by exact_mod_cast hc)
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hnorm
  apply h.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := ContinuousLinearEquiv.ofUnit hu.unit)
    (mem_univ x) _ (contDiffAt_id.add hd)
  change HasFDerivAt (fun y => y + b y) (hu.unit : V →L[ℝ] V) (h.symm x)
  rw [hu.unit_spec]
  exact (hasFDerivAt_id _).add (hd.differentiableAt (by simp)).hasFDerivAt

/-- Radial normalization of a positive-homogeneous homeomorphism which is a smooth
diffeomorphism off the origin. -/
theorem exists_sphere_diffeomorph_of_homogeneous (h : V ≃ₜ V) (h₀ : h 0 = 0)
    (hh : ∀ (z : S) (r : ℝ), 0 < r → h (r • (z : V)) = r • h z)
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ h x)
    (hi : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ h.symm x) (a : S) :
    ∃ F : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S, ∀ x : S, F x = sphereDirection a (h x) := by
  have hn (x : V) (hx : x ≠ 0) : h x ≠ 0 := fun he => hx (h.injective (he.trans h₀.symm))
  have hin (x : V) (hx : x ≠ 0) : h.symm x ≠ 0 :=
    fun he => hx (by rw [← h.apply_symm_apply x,he,h₀])
  let f (x : S) := sphereDirection a (h x)
  let q (x : S) := sphereDirection a (h.symm x)
  have hdir (x : V) (hx : x ≠ 0) :
      h x = ‖x‖ • h (sphereDirection a x) := by
    conv_lhs => rw [← norm_smul_sphereDirection a hx]
    exact hh _ _ (norm_pos_iff.mpr hx)
  have hdir' (x : S) : h (q x : V) = ‖h.symm x‖⁻¹ • (x : V) := by
    have he := hdir (h.symm x) (hin _ (ne_zero_of_mem_unit_sphere x))
    rw [h.apply_symm_apply] at he
    calc
      _ = ‖h.symm x‖⁻¹ • (‖h.symm x‖ • h (q x : V)) := by
        simp [smul_smul,norm_ne_zero_iff.mpr (hin _ (ne_zero_of_mem_unit_sphere x))]
      _ = _ := congrArg (‖h.symm x‖⁻¹ • ·) he.symm
  have hqf (x : S) : q (f x) = x := by
    have he : h.symm (f x : V) = ‖h x‖⁻¹ • (x : V) := by
      apply h.injective
      rw [h.apply_symm_apply,hh _ _
        (inv_pos.mpr (norm_pos_iff.mpr (hn _ (ne_zero_of_mem_unit_sphere x))))]
      exact coe_sphereDirection a (hn _ (ne_zero_of_mem_unit_sphere x))
    exact (congrArg (sphereDirection a) he).trans
      (sphereDirection_pos_smul a x
        (inv_pos.mpr (norm_pos_iff.mpr (hn _ (ne_zero_of_mem_unit_sphere x)))))
  have hfq (x : S) : f (q x) = x :=
    (congrArg (sphereDirection a) (hdir' x)).trans
      (sphereDirection_pos_smul a x
        (inv_pos.mpr (norm_pos_iff.mpr (hin _ (ne_zero_of_mem_unit_sphere x)))))
  refine ⟨⟨⟨f,q,hqf,hfq⟩,?_,?_⟩,fun _ => rfl⟩
  · intro x
    change ContMDiffAt (𝓡 3) (𝓡 3) ∞ (sphereDirection a ∘ h ∘ Subtype.val) x
    exact ((contMDiffOn_sphereDirection (n := 3) a).contMDiffAt
      (isOpen_compl_singleton.mem_nhds (hn _ (ne_zero_of_mem_unit_sphere x)))).comp x
      ((hs _ (ne_zero_of_mem_unit_sphere x)).contMDiffAt.comp x (contMDiff_coe_sphere x))
  · intro x
    change ContMDiffAt (𝓡 3) (𝓡 3) ∞ (sphereDirection a ∘ h.symm ∘ Subtype.val) x
    exact ((contMDiffOn_sphereDirection (n := 3) a).contMDiffAt
      (isOpen_compl_singleton.mem_nhds (hin _ (ne_zero_of_mem_unit_sphere x)))).comp x
      ((hi _ (ne_zero_of_mem_unit_sphere x)).contMDiffAt.comp x (contMDiff_coe_sphere x))

/-- An explicit smooth sphere diffeomorphism at every straight-line interpolation weight. -/
theorem exists_sphere_perturbation (L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S) (a : S)
    {c : ℝ≥0} (hc : c < 1) (hl : LipschitzWith c (fun x => sphereRadialExtension L x - x))
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ F : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S, ∀ z : S,
      F z = sphereDirection a ((z : V) + u • ((L z : V) - z)) := by
  let b (x : V) := u • (sphereRadialExtension L x - x)
  have hb : LipschitzWith c b := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,show b x - b y = u • ((sphereRadialExtension L x - x) -
      (sphereRadialExtension L y - y)) by simp [b,smul_sub],norm_smul]
    calc
      _ ≤ 1 * ‖(sphereRadialExtension L x - x) - (sphereRadialExtension L y - y)‖ :=
        mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs,abs_of_nonneg hu.1] using hu.2) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul,dist_eq_norm] using hl.norm_sub_le x y
  have hs : ContDiffOn ℝ ∞ b ({0}ᶜ : Set V) := by
    exact (contDiffOn_const (c := u)).smul
      ((contDiffOn_sphereRadialExtension L L.contMDiff).sub contDiffOn_id)
  obtain ⟨h,he,h₀,hi⟩ := perturb_homeomorph b hc hb (by simp [b,sphereRadialExtension]) hs
  have hnorm (z : S) : h z = (z : V) + u • ((L z : V) - z) := by
    rw [he]
    simp [b,sphereRadialExtension_apply_sphere]
  apply (exists_sphere_diffeomorph_of_homogeneous h h₀ ?_ ?_ hi a).imp
  · intro F hF z
    rw [hF,hnorm]
  · intro z r hr
    rw [he,hnorm]
    simp only [b,sphereRadialExtension_pos_smul _ _ hr,smul_add,smul_sub]
    module
  · intro x hx
    have hh := contDiffAt_id.add (hs.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
    change ContDiffAt ℝ ∞ (h : V → V) x
    rw [funext he]
    exact hh

end DifferentialGeometry.FourManifold
