/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Dilation

/-! Affine reparameterization of the two ends of a positive quotient radius interval. -/
noncomputable section
open Set Manifold Metric Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

private def positiveValue (s : ℝ) : positiveRadius :=
  if h : 0 < s then ⟨s,h⟩ else ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩

private theorem positiveValue_val {s : ℝ} (hs : 0 < s) : (positiveValue s).val = s := by
  simp [positiveValue,hs]

private theorem positiveValue_smooth {f : positiveRadius → ℝ} {x : positiveRadius}
    (hf : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ f x) (hx : 0 < f x) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (positiveValue ∘ f) x := by
  apply (ContMDiffAt.subtypeVal_comp_iff positiveRadius _ _).mp
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx)] with y hy
  exact positiveValue_val hy

private theorem exists_affine_radius_map {a b u v l c : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hl : 0 < l) (hlo : l * a + c = u) (hhi : l * b + c = v) :
    ∃ f : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) positiveRadius positiveRadius ∞,
      f.source = Subtype.val ⁻¹' Ioo a b ∧ f.target = Subtype.val ⁻¹' Ioo u v ∧
      ∀ x ∈ f.source, (f x).val = l*x.val+c := by
  let F (x : positiveRadius) := positiveValue (l*x.val+c)
  let G (y : positiveRadius) := positiveValue ((y.val-c)/l)
  have h₁ (x : positiveRadius) (hx : x.val ∈ Ioo a b) : l*x.val+c ∈ Ioo u v := by
    rw [← hlo,← hhi]
    exact ⟨add_lt_add_left (mul_lt_mul_of_pos_left hx.1 hl) _,
      add_lt_add_left (mul_lt_mul_of_pos_left hx.2 hl) _⟩
  have h₂ (y : positiveRadius) (hy : y.val ∈ Ioo u v) : (y.val-c)/l ∈ Ioo a b := by
    refine ⟨(lt_div_iff₀ hl).mpr ?_,(div_lt_iff₀ hl).mpr ?_⟩ <;> nlinarith [hy.1,hy.2]
  have he₁ (x : positiveRadius) (hx : x.val ∈ Ioo a b) : (F x).val = l*x.val+c :=
    positiveValue_val (hu.trans (h₁ x hx).1)
  have he₂ (y : positiveRadius) (hy : y.val ∈ Ioo u v) : (G y).val = (y.val-c)/l :=
    positiveValue_val (ha.trans (h₂ y hy).1)
  have hm₁ (x : positiveRadius) (hx : x.val ∈ Ioo a b) : (F x).val ∈ Ioo u v := he₁ x hx ▸ h₁ x hx
  have hm₂ (y : positiveRadius) (hy : y.val ∈ Ioo u v) : (G y).val ∈ Ioo a b := he₂ y hy ▸ h₂ y hy
  refine ⟨{ toFun := F, invFun := G, source := Subtype.val ⁻¹' Ioo a b,
            target := Subtype.val ⁻¹' Ioo u v, map_source' := hm₁, map_target' := hm₂,
            left_inv' := ?_, right_inv' := ?_,
            open_source := isOpen_Ioo.preimage continuous_subtype_val,
            open_target := isOpen_Ioo.preimage continuous_subtype_val,
            contMDiffOn_toFun := ?_, contMDiffOn_invFun := ?_ },rfl,rfl,he₁⟩
  · intro x hx
    apply Subtype.ext
    rw [he₂ _ (hm₁ x hx),he₁ x hx]
    field_simp
    ring
  · intro y hy
    apply Subtype.ext
    rw [he₁ _ (hm₂ y hy),he₂ y hy]
    field_simp
    ring
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply positiveValue_smooth _ (hu.trans (h₁ x hx).1)
    exact (contMDiffAt_const.mul contMDiff_subtype_val.contMDiffAt).add contMDiffAt_const
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply positiveValue_smooth _ (ha.trans (h₂ y hy).1)
    simp only [div_eq_mul_inv]
    exact (contMDiff_subtype_val.contMDiffAt.sub contMDiffAt_const).mul contMDiffAt_const

/-- Exactly map one open model quotient annulus onto another, preserving angular coordinates. -/
theorem exists_affine_round_shell_map (Q : RoundSphereQuotient V 3) {a b u v l c : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hl : 0 < l) (hlo : l * a + c = u) (hhi : l * b + c = v) :
    ∃ A : PartialDiffeomorph J J (positiveRadius × Q.Q) (positiveRadius × Q.Q) ∞,
      A.source = (fun z => z.1.val) ⁻¹' Ioo a b ∧ A.target = (fun z => z.1.val) ⁻¹' Ioo u v ∧
      ∀ z ∈ A.source, (A z).1.val = l*z.1.val+c ∧ (A z).2 = z.2 := by
  obtain ⟨f,hs,ht,hf⟩ := exists_affine_radius_map ha hu hl hlo hhi
  let A := DifferentialGeometry.Topology.PartialDiffeomorph.prod f
    (Diffeomorph.refl (𝓡 3) Q.Q ∞).toPartialDiffeomorph
  have hS : A.source = (fun z : positiveRadius × Q.Q => z.1.val) ⁻¹' Ioo a b := by
    ext z
    change z.1 ∈ f.source ∧ z.2 ∈ univ ↔ _
    rw [hs]; simp
  have hT : A.target = (fun z : positiveRadius × Q.Q => z.1.val) ⁻¹' Ioo u v := by
    ext z
    change z.1 ∈ f.target ∧ z.2 ∈ univ ↔ _
    rw [ht]; simp
  exact ⟨A,hS,hT,fun z hz => ⟨hf z.1 hz.1,rfl⟩⟩

end DifferentialGeometry.FourManifold
