/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import HeightSlotInputs

/-! # Bounding a weighted mixed power directly by a fixed background -/

noncomputable section

open Set Filter ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)

open private integralLeft from RicciFlow.Analysis.Complex.AffineBackgroundMass
omit [FiniteDimensional ℂ E] [T2Space G] [CompactSpace G] in
private theorem diff_eval (A B : Form E G 2) (x : G) (v : Fin 2 → TangentSpace I x) :
    (A - B) x v = A x v - B x v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  change A x v + (-1 : ℝ) * B x v = _
  ring

omit [FiniteDimensional ℂ E] [T2Space G] [CompactSpace G] in
private theorem height_positive (H A D : Form E G 2) (u ψ : C^∞⟮I, G; ℝ⟯)
    (B K M : ℝ) (hk : 0 ≤ K) (hm : 0 ≤ M) (hu : ∀ x, |u x| ≤ M) (hw : ∀ x, 1 ≤ ψ x)
    (hh : IsSemipositive11 H) (ha : IsSemipositive11 (B • H - A))
    (hd : IsSemipositive11 (K • H - D)) :
    IsSemipositive11 ((B + 2 * M * K) • (ψ • H) -
      (ψ • A + u • D + M • D)) := by
  constructor
  · intro x v w
    have a := ha.1 x v w
    have d := hd.1 x v w
    simp only [diff_eval] at a d ⊢
    change B * H x ![J x v, J x w] - A x ![J x v, J x w] =
      B * H x ![v,w] - A x ![v,w] at a
    change K * H x ![J x v, J x w] - D x ![J x v, J x w] =
      K * H x ![v,w] - D x ![v,w] at d
    rw [hh.1] at a d
    have ap := sub_right_inj.mp a
    have dp := sub_right_inj.mp d
    change (B + 2 * M * K) * (ψ x * H x ![J x v, J x w]) -
        (ψ x * A x ![J x v, J x w] + u x * D x ![J x v, J x w] +
          M * D x ![J x v, J x w]) =
      (B + 2 * M * K) * (ψ x * H x ![v,w]) -
        (ψ x * A x ![v,w] + u x * D x ![v,w] + M * D x ![v,w])
    rw [hh.1, ap, dp]
  · intro x v
    have a := ha.2 x v
    have d := hd.2 x v
    simp only [diff_eval] at a d ⊢
    change 0 ≤ B * H x ![v,J x v] - A x ![v,J x v] at a
    change 0 ≤ K * H x ![v,J x v] - D x ![v,J x v] at d
    obtain ⟨hl, hr⟩ := abs_le.mp (hu x)
    have h₁ := mul_nonneg (zero_le_one.trans (hw x)) a
    have h₂ := mul_nonneg (show 0 ≤ u x + M by linarith) d
    have h₃ := mul_nonneg (show 0 ≤ 2 * M * ψ x - (u x + M) by
      nlinarith [hw x]) (mul_nonneg hk (hh.2 x v))
    change 0 ≤ (B + 2 * M * K) * (ψ x * H x ![v,J x v]) -
      (ψ x * A x ![v,J x v] + u x * D x ![v,J x v] + M * D x ![v,J x v])
    linarith only [h₁, h₂, h₃]

/-- Test once with the height, using compact Stokes to move its Hessian
onto the shifted nonnegative potential. -/
theorem height_slot {n d : ℕ} (h : 2 + 2 * d = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (H S : Form E G 2) :
    HeightSlot h b H S := by
  have hn : n = d + 1 := by omega
  subst n
  intro hb hh u ψ B K M _ hk hm hu hw ha hd T closed real pos
  let : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  let U := manifoldDdc J u u.contMDiff
  let D := manifoldDdc J ψ ψ.contMDiff
  let F := integralLeft h b T
  have pw (f : C^∞⟮I, G; ℝ⟯) (A : Form E G 2) :
      F (f • A) = topIntegral b (f • castForm h (wedge A T)) := by
    change topIntegral b (castForm h (wedge (f • A) T)) = _
    have fw : wedge (f • A) T = f • wedge A T := by
      apply ContMDiffSection.ext
      intro x
      exact ContinuousAlternatingMap.smul_wedge (f x) (A x) (T x) (ContinuousLinearMap.mul ℝ ℝ)
    rw [fw, castForm_fun_smul]
  have eq : F (ψ • U) = F (u • D) := by
    rw [pw, pw]
    exact mixed_stokes_scalar h b u ψ (HasCompactSupport.of_compactSpace _) T closed real
  have hz : F D = 0 := mixed_stokes_total h b ψ T closed
  have a := height_positive H (S - U) D u ψ B K M hk hm hu hw hh ha hd
  have hp : 0 ≤ F ((B + 2 * M * K) • (ψ • H) -
        (ψ • (S - U) + u • D + M • D)) :=
    PositiveIntegral.topIntegral_wedge_nonneg_of_isSemipositive11
      (by omega : 2 * d + 2 = (d + 1) * 2) b hb a (by omega)
      (by simpa only [castForm_rfl] using pos)
  rw [smul_sub, map_sub, map_smul, map_add, map_add, map_sub, eq, map_smul F M D, hz,
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero, sub_add_cancel] at hp
  rw [← pw, ← pw]
  exact sub_nonneg.mp hp

end MMPCheck.Projective
end
