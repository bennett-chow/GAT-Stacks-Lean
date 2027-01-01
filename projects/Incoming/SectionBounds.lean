/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SectionRegularization

/-! # The section law off the zeros controls the whole resolution -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G


open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci

open private diff_eval from HeightSlot
open private form_pos from PhysicalHeight

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ G] in
private theorem smooth_weight_log (t : C^∞⟮I, G; ℝ⟯) (ht : ∀ x, 0 ≤ t x)
    {a : ℝ} (ha : 0 < a) : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (a + t x)) := by
  have ca : ContMDiff I 𝓘(ℝ) ∞ (fun x => a + t x) := contMDiff_const.add t.contMDiff
  exact fun x => (Real.contDiffAt_log.mpr
    (add_pos_of_pos_of_nonneg ha (ht x)).ne').contMDiffAt.comp x (ca x)

omit [T2Space G] [CompactSpace G] in
private theorem invariant_ddc {u : G → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (x : G) (v w : TangentSpace I x) :
    manifoldDdc J u hu x ![J x v, J x w] = manifoldDdc J u hu x ![v,w] := by
  rw [manifoldDdc_eq_localDdc, manifoldDdc_eq_localDdc]
  exact localDdc_canonicalJ isOpen_univ hu.contMDiffOn (mem_univ x) v w

omit [T2Space G] in
/-- Compactness bounds the two fixed forms. The local curvature law
enters only through the weighted lower estimate. -/
theorem section_bounds (h : SmoothRiemannianMetric I G)
    (t : C^∞⟮I, G; ℝ⟯) (χ : Form E G 2) : SectionBounds h t χ := by
  intro kh law H
  obtain ⟨hh, hp⟩ := form_pos h kh
  obtain ⟨A, ha, lo, hi⟩ :=
    CompactFormDomination.exists_uniform_real11_domination h kh.1 χ law.1.2
  have sr := smooth_weight_log t law.2.1 one_pos
  obtain ⟨B, hb, -, ref⟩ := CompactFormDomination.exists_uniform_real11_domination
    h kh.1 _ (invariant_ddc sr)
  refine ⟨2 * A + B, by positivity, fun δ hd => ?_⟩
  have nonneg (x : G) (v : TangentSpace I x) : 0 ≤ H x ![v,J x v] := by
    by_cases hv : v = 0
    · subst v
      exact le_of_eq ((H x).map_coord_zero 0 rfl).symm
    exact (hp x v hv).le
  have bound (x : G) (v : TangentSpace I x) :
      -(A * (δ / (δ + t x)) * H x ![v,J x v]) ≤
      χ x ![v,J x v] + localDdc (fun y => Real.log (δ + t y)) x v (J x v) := by
    have h₁ := lo.2 x v
    change 0 ≤ A * H x ![v,J x v] + χ x ![v,J x v] at h₁
    refine le_trans ?_ (section_regularization t χ law δ hd x v)
    have h₂ := mul_nonneg (div_nonneg hd.le (add_nonneg hd.le (law.2.1 x))) h₁
    linarith only [h₂]
  constructor
  · intro x v
    refine le_trans (neg_le_neg ?_) (bound x v)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : A ≤ 2 * A + B) (div_nonneg hd.le
        (add_nonneg hd.le (law.2.1 x)))) (nonneg x v)
  intro ψ hψ
  constructor
  · intro x v w
    simp only [diff_eval]
    change (2 * A + B) * H x ![J x v, J x w] - _ = (2 * A + B) * H x ![v,w] - _
    rw [show H x ![J x v, J x w] = H x ![v,w] from hh.2 x v w, invariant_ddc]
  · intro x v
    have h₁ := ref.2 x v
    have h₂ := hi.2 x v
    rw [diff_eval, manifoldDdc_eq_localDdc] at h₁
    rw [diff_eval] at h₂
    change 0 ≤ B * H x ![v,J x v] - localDdc _ _ _ _ at h₁
    change 0 ≤ A * H x ![v,J x v] - χ x ![v,J x v] at h₂
    have rel : (ψ : G → ℝ) =
        fun y => (Real.log (1 + t y) - Real.log (δ + t y)) + 1 :=
      funext fun y => (hψ y).trans (add_comm _ _)
    rw [diff_eval, manifoldDdc_eq_localDdc, rel, localDdc_add_const,
      localDdc_sub isOpen_univ sr.contMDiffOn
        (smooth_weight_log t law.2.1 hd).contMDiffOn (mem_univ x)]
    change 0 ≤ (2 * A + B) * H x ![v,J x v] - _
    have sm : δ / (δ + t x) ≤ 1 :=
      (div_le_one (add_pos_of_pos_of_nonneg hd (law.2.1 x))).mpr
        (le_add_of_nonneg_right (law.2.1 x))
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sm ha.le) (nonneg x v)
    linarith only [h₁, h₂, h₃, bound x v]

end MMPCheck.Projective
end
