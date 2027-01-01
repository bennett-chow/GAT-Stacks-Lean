/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import PhysicalHeightInputs

/-! # Physical mass of the regularized divisor weights -/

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


private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [FiniteDimensional ℂ E] [T2Space G] [CompactSpace G] in
private theorem reorder {m N r : ℕ} (h : m = N)
    (b : Module.Basis (Fin m) ℝ E) (hr : r = m) (η : Form E G r) :
    topIntegral (b.reindex (finCongr h)) (castForm (hr.trans h) η) =
      topIntegral b (castForm hr η) := by
  subst N
  simp only [finCongr_refl, Module.Basis.reindex_refl]

omit [FiniteDimensional ℂ E] [T2Space G] [CompactSpace G] in
private theorem form_pos (g : SmoothRiemannianMetric I G)
    (kg : CanonicalKahlerPotential.IsKahler g) :
    IsClosedReal11 (canonicalFundamentalForm g) ∧
    ∀ x v, v ≠ 0 → 0 < canonicalFundamentalForm g x ![v,J x v] := by
  refine ⟨⟨kg.2, ?_⟩, ?_⟩
  · intro x v w
    rw [canonicalFundamentalForm_apply g kg.1, canonicalFundamentalForm_apply g kg.1]
    exact kg.1 x (J x v) w
  · intro x v hv
    rw [canonicalFundamentalForm_apply g kg.1, kg.1]
    exact g.pos x v hv

/-- Compare real trace integrals in their own volumes. The common
factor 1/d! cancels before evaluating the reference trace. -/
theorem physical_height {d : ℕ} (hd : Module.finrank ℂ E = d + 1)
    (h g : SmoothRiemannianMetric I G) : PhysicalHeight hd h g := by
  intro kh kg H u ψ B K M hb hk hm hu hw ha hs
  let : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  let U : Module.Basis (Fin (d+1)) ℂ E := Module.finBasisOfFinrankEq ℂ E hd
  let b := complexRealBasis U
  let e : (d + 1) * 2 = 2 * (d + 1) := by omega
  have pair : IsComplexPairedBasis (b.reindex (finCongr e)) := by
    intro i
    change (complexRealBasis U).reindex (finCongr e)
        ⟨2 * i.val + 1, by omega⟩ =
      Complex.I • (complexRealBasis U).reindex (finCongr e)
        ⟨2 * i.val, by omega⟩
    rw [PositiveCone.reindex_complexRealBasis_apply_val U e _ i 1
      (by change 2 * i.val + 1 = 1 + 2 * i.val; omega),
      PositiveCone.reindex_complexRealBasis_apply_val U e _ i 0
      (by change 2 * i.val = 0 + 2 * i.val; omega)]
    simp
  obtain ⟨hh, hp⟩ := form_pos h kh
  obtain ⟨gs, gp⟩ := form_pos g kg
  have bound := height_power b H _ (isComplexOriented_complexRealBasis U)
    hh gs hp gp u ψ B K M hb hk hm hu hw ha hs
  have conv (q : SmoothRiemannianMetric I G) (kq : CanonicalKahlerPotential.IsKahler q) :
      (∫ x, ψ x * realTrace q H x ∂vol q) =
        2 * (d.factorial : ℝ)⁻¹ * topIntegral b (ψ • castForm (by omega)
          (wedge H (formWedgePow (canonicalFundamentalForm q) d))) := by
    have a := (NativePhysicalEnergyIntegral.integral_mul_complexTrace hd q H kq.1 hh.2
      _ pair ψ (HasCompactSupport.of_compactSpace _)).2
    rw [← castForm_fun_smul, reorder e b (by omega), castForm_fun_smul] at a
    have eq (x : G) : ψ x * realTrace q H x = 2 * (ψ x * complexTrace q H x) := by
      rw [realTrace_eq_two_mul]; ring
    simp only [eq]
    rw [integral_const_mul, a, mul_assoc]
  have ref := conv h kh
  have id (x : G) : ψ x * realTrace h H x = 2 * ((d : ℝ) + 1) * ψ x := by
    unfold H
    rw [realTrace_eq_two_mul, complexTrace_fundamentalForm hd h kh.1]
    ring
  simp only [id, integral_const_mul] at ref
  rw [conv g kg, ref, mul_left_comm ((B + 2 * M * K) ^ d)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

end MMPCheck.Projective
end
