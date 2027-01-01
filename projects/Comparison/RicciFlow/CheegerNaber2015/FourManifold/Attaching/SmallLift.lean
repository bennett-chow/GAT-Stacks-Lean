import RicciFlow.CheegerNaber2015.FourManifold.Attaching.Descent
import RicciFlow.CheegerNaber2015.FourManifold.Attaching.RadialPerturbation

/-! A quantitative smooth isotopy on genuine spherical quotients. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.Topology.Manifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private theorem residual_norm_le (L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S) {c : ℝ≥0}
    (hl : LipschitzWith c (fun x => sphereRadialExtension L x - x)) (z : S) :
    ‖(L z : V) - z‖ ≤ c := by
  have h := hl.norm_sub_le (z : V) 0
  simpa [sphereRadialExtension_apply_sphere,show sphereRadialExtension L (0 : V) = 0 by
    simp [sphereRadialExtension],norm_eq_of_mem_sphere] using h

/-- Smooth isotopy to the identity for a small deck-centralizing perturbation.
The seminorm is the Euclidean Lipschitz seminorm of the homogeneous displacement. -/
theorem smoothlyIsotopic_of_small_centralizing_lift (D : RoundSphereQuotient V 3)
    (f : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q) (L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S)
    (hp : ∀ z, f (D.proj z) = D.proj (L z))
    (he : ∀ γ z, L (sphereDiffeo (n := 3) (D.ρ γ) z) = sphereDiffeo (n := 3) (D.ρ γ) (L z))
    {c : ℝ≥0} (hc : c < 1) (hl : LipschitzWith c (fun x => sphereRadialExtension L x - x)) :
    SmoothlyIsotopic (Diffeomorph.refl (𝓡 3) D.Q ∞) f := by
  let a : S := Classical.choice (NormedSpace.sphere_nonempty_rclike ℝ (r := (1 : ℝ)) zero_le_one)
  let u := Real.smoothTransition
  have hu (t : ℝ) : u t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  let v (t : ℝ) (z : S) := (z : V) + u t • ((L z : V) - z)
  have hn (t : ℝ) (z : S) : v t z ≠ 0 := by
    intro hz
    have heq : u t • ((L z : V) - z) = -(z : V) := by
      change (z : V) + _ = 0 at hz
      exact eq_neg_of_add_eq_zero_right hz
    have hh := congrArg norm heq
    rw [norm_smul,norm_neg,norm_eq_of_mem_sphere,Real.norm_eq_abs,abs_of_nonneg (hu t).1] at hh
    have hle := mul_le_mul (hu t).2 (residual_norm_le L hl z) (norm_nonneg _) zero_le_one
    have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
    linarith
  choose P hP using fun t => exists_sphere_perturbation L a hc hl (u t) (hu t)
  apply smoothlyIsotopic_of_round_family D _ _ P
  · intro t γ z
    let A := D.ρ γ
    have hv : v t (sphereDiffeo (n := 3) A z) = A (v t z) := by
      have hh := congrArg Subtype.val (he γ z)
      change (L (sphereDiffeo (n := 3) A z) : V) = A (L z) at hh
      simp only [v,map_add,map_sub,map_smul,hh]
      rfl
    apply Subtype.ext
    change (P t (sphereDiffeo (n := 3) A z) : V) = A (P t z)
    rw [hP,hP]
    change (sphereDirection a (v t _) : V) = A (sphereDirection a (v t z))
    rw [coe_sphereDirection a (hn t _),coe_sphereDirection a (hn t z),hv,A.norm_map,map_smul]
  · intro x
    rw [hP]
    change D.proj x = D.proj (sphereDirection a ((x : V) + Real.smoothTransition 0 • _))
    simp only [Real.smoothTransition.zero,zero_smul,add_zero]
    exact congrArg D.proj (by simpa using (sphereDirection_pos_smul a x zero_lt_one).symm)
  · intro x
    rw [hp,hP]
    change D.proj (L x) = D.proj (sphereDirection a ((x : V) + Real.smoothTransition 1 • _))
    simp only [Real.smoothTransition.one,one_smul,add_sub_cancel]
    congr 1
    simpa using (sphereDirection_pos_smul a (L x) zero_lt_one).symm
  · have hval : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ,V) ∞
        (fun p : ℝ × S => v p.1 p.2) :=
      (contMDiff_coe_sphere.comp contMDiff_snd).add
        ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).smul
          ((contMDiff_coe_sphere.comp (L.contMDiff.comp contMDiff_snd)).sub
            (contMDiff_coe_sphere.comp contMDiff_snd)))
    intro p
    change ContMDiffAt _ _ ∞ (fun q : ℝ × S => P q.1 q.2) p
    rw [show (fun q : ℝ × S => P q.1 q.2) = sphereDirection a ∘ (fun q : ℝ × S => v q.1 q.2)
      from funext (fun q => hP _ _)]
    exact ((contMDiffOn_sphereDirection (n := 3) a).contMDiffAt
      (isOpen_compl_singleton.mem_nhds (hn _ _))).comp p (hval p)

end DifferentialGeometry.FourManifold
