/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.UniformMixedTailMass
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSignedSquare

/-! # Mixed mass on the original open locus -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open ComplexManifold.MixedPowerTranspose
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
variable [MeasurableSpace E] [BorelSpace E]
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
variable [T2Space M] [SecondCountableTopology M]

/-- All mixed monomials share the same reference ceiling.
The potential range is independent of the compact test. -/
def nativeDiscMixedCeilingContract (B : Form E M 2) : Prop :=
  IsClosedReal11 B → (∀ x v, v ≠ 0 → 0 < B x ![v, J x v]) →
  nativeSmallLeviCutoffs B →
  ∀ (k : ℕ) (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E), IsComplexOriented b →
    ∀ (H V : ℝ), 0 ≤ H →
      nativeMassCeiling b (castForm (by omega) (formWedgePow B (k + 2))) V →
    ∀ S W : Form E M 2, IsClosedReal11 S → IsClosedReal11 W →
      (∀ x v, v ≠ 0 → 0 < S x ![v, J x v]) →
      (∀ x v, v ≠ 0 → 0 < W x ![v, J x v]) →
      IsSemipositive11 (H • B - W) →
      ∀ (u : Sc) (U : ℝ), 0 ≤ U → (∀ x, u x ∈ Icc 0 U) →
      S - W = manifoldDdc J u u.contMDiff →
      nativeMassCeiling b (castForm (by omega)
        (wedge B (wedge B (mixedPowerSum S W k)))) (((k : ℝ) + 1) * H ^ k * V)

open private rotate join_powers even_comm cast_assoc
  from RicciFlow.Analysis.Complex.UniformMixedTailMass
open private power_tail from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass
open ComplexManifold.NativeMixedPowerExpansion ComplexManifold.UniformMixedTailMass

private lemma moving_power {n l p : ℕ} (hn : l + p = n)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (B S W : Form E M 2) (hc : IsClosedReal11 B) (hB : ∀ x v, v ≠ 0 → 0 < B x ![v, J x v])
    (cut : nativeSmallLeviCutoffs B) (hs : IsClosedReal11 S)
    (hsp : ∀ x v, v ≠ 0 → 0 < S x ![v, J x v])
    (H V U : ℝ) (u : Sc) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hu : ∀ x, u x ∈ Icc 0 U) (hv : S - W = manifoldDdc J u u.contMDiff)
    (hw : IsSemipositive11 (H • B - W))
    (hV : nativeMassCeiling b (castForm (by omega) (formWedgePow B n)) V) :
    nativeMassCeiling b (castForm (by omega)
      (wedge (formWedgePow B p) (formWedgePow S l))) (H ^ l * V) := by
  subst n
  let w : Sc := u + ⟨fun _ => -U, contMDiff_const⟩
  have hr (x) : w x ∈ Icc (-U) 0 := by
    change u x + -U ∈ Icc (-U) 0
    exact ⟨le_add_of_nonneg_left (hu x).1, by linarith [(hu x).2]⟩
  have he : H • B + manifoldDdc J w w.contMDiff - S = H • B - W := by
    have h := manifoldDdc_add J u.contMDiff (contMDiff_const (c := -U)) w.contMDiff
    rw [manifoldDdc_const, add_zero] at h
    have h' : manifoldDdc J w w.contMDiff = manifoldDdc J u u.contMDiff := h
    rw [h', ← hv]
    abel
  rw [even_comm, castForm_castForm]
  apply native_open_mass S B hs hsp hc hB cut H U w hH hU hr (he.symm ▸ hw)
    (l + p) l p _ b hb _ (exteriorDerivative_formWedgePow hc.1 _)
    (jPullback_formWedgePow jPullbackSmooth hc.2 _)
    (PositiveCone.isStronglyPositive_formWedgePow B hc.2 hB _) V
  rw [← formWedgePow_add B l p, castForm_castForm] at hV
  exact hV

private lemma mixed_monomial {k l q : ℕ} (hk : l + q = k)
    (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E) (hb : IsComplexOriented b)
    (B S W : Form E M 2) (hc : IsClosedReal11 B) (hB : ∀ x v, v ≠ 0 → 0 < B x ![v, J x v])
    (cut : nativeSmallLeviCutoffs B) (hs : IsClosedReal11 S) (hw : IsClosedReal11 W)
    (hsp : ∀ x v, v ≠ 0 → 0 < S x ![v, J x v])
    (hwp : ∀ x v, v ≠ 0 → 0 < W x ![v, J x v])
    (H V U : ℝ) (u : Sc) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hu : ∀ x, u x ∈ Icc 0 U) (hv : S - W = manifoldDdc J u u.contMDiff)
    (hd : IsSemipositive11 (H • B - W))
    (hV : nativeMassCeiling b (castForm (by omega) (formWedgePow B (k + 2))) V) :
    nativeMassCeiling b (castForm (by omega)
      (wedge (formWedgePow B 2) (wedge (formWedgePow S l) (formWedgePow W q)))) (H ^ k * V) := by
  let z : Sc := ⟨fun _ => 0, contMDiff_const⟩
  have hz : manifoldDdc J z z.contMDiff = 0 := manifoldDdc_const J 0 z.contMDiff
  have ht := power_tail B hc hB (formWedgePow S l)
    (exteriorDerivative_formWedgePow hs.1 _) (jPullback_formWedgePow jPullbackSmooth hs.2 _)
    (PositiveCone.isStronglyPositive_formWedgePow S hs.2 hsp l) 2
  rw [rotate (p := 2) (l := l) (q := q),
    show H ^ k * V = H ^ q * (H ^ l * V) by rw [← mul_assoc, ← pow_add, add_comm q, hk]]
  apply native_open_mass W B hw hwp hc hB cut H 0 z hH le_rfl
    (fun _ => ⟨neg_zero.le, le_rfl⟩) (by rw [hz, add_zero]; exact hd)
    (k + 2) q (2 + l) _ b hb _ ht.1 ht.2.1 ht.2.2 (H ^ l * V)
  rw [join_powers]
  exact moving_power (l := l) (p := q + 2) (by omega) b hb B S W hc hB cut hs hsp H V U u
    hH hU hu hv hd hV

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private lemma square_rewrite {k N : ℕ} (d : 2 + (2 + 2 * k) = N)
    (B : Form E M 2) (T : Form E M (2 * k)) :
    castForm d (wedge B (wedge B T)) =
      castForm (by omega) (wedge (formWedgePow B 2) T) := by
  simp only [formWedgePow, castForm_wedge_left, castForm_wedge_right, castForm_castForm,
    wedge_oneForm, cast_assoc]

/-- Compare first the affine factors, then the moving factors.
Only the compact tests are integrated at each stage. -/
theorem native_disc_mixed_ceiling (B : Form E M 2) : nativeDiscMixedCeilingContract B := by
  intro hc hB cut k b hb H V hH hV S W hs hw hsp hwp hd u U hU hu hv χ hχ hr
  rw [square_rewrite, ← castForm_fun_smul, topIntegral_weighted_mixed_sum (p := 2) _ b _ _ _ χ hχ]
  calc
    _ ≤ ∑ _ : Fin (k + 1), H ^ k * V := by
      apply Finset.sum_le_sum
      intro l _
      have hl := l.isLt
      rw [castForm_fun_smul]
      exact mixed_monomial (l := l.val) (q := k - l.val) (by omega) b hb B S W
        hc hB cut hs hw hsp hwp H V U u hH hU hu hv hd hV χ hχ hr
    _ = _ := by simp [mul_assoc]

end DifferentialGeometry.PDE.RicciFlow
end
