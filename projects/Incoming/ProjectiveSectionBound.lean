/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import LocalGenerators
import LocalSectionEstimate
import SectionComparison
import SectionContinuity
import AnticanonicalTransfer

/-! # The lower ratio from one incoming generator near each center

Extend algebraically before taking an ordinary neighborhood of the pair.
Read the actual density formulas only on the smooth comparison labels.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]

private theorem read_near {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]
    {x : OverPoint s} {v : X → ℤ} {m : ℕ} (F : CanonicalPatch x v m)
    (p : X ⟶ Y) (e : Y.functionField ≃+* X.functionField) (w : Y.functionField)
    (hv : nativeDiscLocalValues (fun y : OverPoint s => y.val pt)
      (fun y => nativeDiscPointEvaluation y.val))
    (A : X.presheaf.stalk (x.val pt)) (ha : algebraMap _ X.functionField A = e w / F.d ^ F.k) :
    ∃ u : OverPoint s → ℝ, ContinuousAt u x ∧ (IsUnit A → 0 < u x) ∧
      ∀ᶠ y in 𝓝 x, ∀ Δ J ρ R, F.density p e y Δ J ρ R →
        SectionReading p e y.val w Δ m J ρ R (u y) := by
  obtain ⟨u, cu, hu, he⟩ := continuous_section_norm Subtype.val hv x (e w) F.d m F.k
    F.C F.scale F.H F.cont F.weight A ha
  refine ⟨u, cu, hu, ?_⟩
  filter_upwards [he, F.cont.tendsto.eventually (lt_mem_nhds F.weight)] with y hy hp
  obtain ⟨a, ha, hu⟩ := hy
  rintro Δ J ρ R ⟨hs, b, hb, hb', hR⟩
  exact ⟨F.ℓ, F.k, F.d, a, b, F.C, F.H y, F.pos, F.degree, F.scale, hp, hb, hb',
    ha, hu, hR, hs⟩

set_option maxHeartbeats 1200000 in
-- Both model stalks and the point maps depend on the chosen structure morphisms.
/-- Transfer an actual incoming section and obtain the bound on all labels.
There is no requirement of generation on the outgoing model. -/
theorem projective_section_bound : ProjectiveSectionBound := by
  intro X Z Y _ _ _ _ _ _ _ p r s t u hp hr i j l iX iZ iY _ _ _ hi hj hl
    e f he hf onto small hy hz
  let := ordinaryTopology s
  let := ordinaryTopology t
  let := ordinaryTopology u
  let : CompactSpace (OverPoint s) := (ordinary_compact_embedding s i iX hi).1
  let : CompactSpace (OverPoint t) := (ordinary_compact_embedding t j iZ hj).1
  let : T2Space (OverPoint u) := ordinary_projective_hausdorff u iY hl
  intro n Q N a b R S label hR hS inputs
  have cp := ordinary_projective_morphism s u p hp iX iY hi hl
  have cr := ordinary_projective_morphism t u r hr iZ iY hj hl
  apply local_section_bound _ _ a b R S cp cr (fun i => Subtype.ext (label i)) hR hS
  intro x z hx
  obtain ⟨m, U, w, F, G, hm, hU, hA, hB, hw, ⟨A, hunit, ha⟩, hcomp⟩ :=
    inputs x z (congrArg Subtype.val hx)
  have ext := anticanonical_transfer p r e f he hf onto small hy hz Q m U hA hB w hw
  have hreg := (ext (z.val pt) hU).1
  have hloc := inverse_equation (v := frameOrder f Q) G.equation G.k G.degree
  obtain ⟨B, hb⟩ := hreg _ hloc
  rw [← div_eq_mul_inv] at hb
  obtain ⟨M, cm, pos, nearM⟩ := read_near F p e w (ordinary_section_values s iX hi) A ha
  obtain ⟨P, cq, _, nearP⟩ := read_near G r f w (ordinary_section_values t iZ hj) B hb
  refine ⟨m, M, P, hm, cm, cq, pos hunit, ?_⟩
  filter_upwards [hcomp, (continuous_fst.tendsto (x, z)).eventually nearM,
    (continuous_snd.tendsto (x, z)).eventually nearP] with pair hpair hm' hp'
  rintro k rfl
  obtain ⟨Δ, J, ρ, hΔ, hJ, hρ, hr₁, hr₂⟩ := hpair k rfl
  exact section_comparison p r e f he hf (a k).val (b k).val (label k) w Δ m J ρ
    (R k) (S k) (M (a k)) (P (b k)) hΔ hJ hρ (hm' _ _ _ _ hr₁) (hp' _ _ _ _ hr₂)

end MMPCheck.Projective
end
