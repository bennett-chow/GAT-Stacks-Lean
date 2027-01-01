/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointradii

/-! # Bott–Chern change of the actual canonical density -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- Exact form of a smooth change of representative restricted to the given open. -/
def nativeDiscPointShift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (Ω : TopologicalSpace.Opens Y)
    (a : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) : Form F Ω 2 :=
  manifoldDdc J (fun x : Ω => a x.val) (a.contMDiff.comp contMDiff_subtype_val)

/-- Change the smooth factor of the adapted density without changing the Cartier
data. The curvature changes by the full exact form in real Ricci time. -/
def nativeDiscMarkingPointshiftContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) (χ : Form F Ω 2)
    {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X) (a : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
    nativeDiscPointCanonical p F h m ε n D₀ α Ω W χ ↔
      nativeDiscPointCanonical p F h m ε n D₀ α Ω
        (fun x => Real.exp (a x.val / 2) * W x) (χ + nativeDiscPointShift Ω a)

open private levi_slots from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature

private lemma half_shift_slots {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (G S L : F → ℝ) (x : F) (hG : ContDiffAt ℝ 2 G x) (hS : ContDiffAt ℝ 2 S x)
    (he : ∀ᶠ z in 𝓝 x, L z = G z + S z / 2) (u w : F) :
    2 * modelDdc L x u w = 2 * modelDdc G x u w + modelDdc S x u w := by
  let P := fun y => G y + (1 / 2) * S y + 0
  have hl : L =ᶠ[𝓝 x] P := by
    filter_upwards [he] with z hz
    dsimp [P]
    rw [hz]
    ring
  have hm : modelDdc L x u w = modelDdc P x u w := by
    unfold modelDdc
    have hd : fderiv ℝ L =ᶠ[𝓝 x] fderiv ℝ P := hl.fderiv
    rw [hd.fderiv_eq]
  obtain ⟨hp, hh⟩ := native_disc_affine_levi G S x (1 / 2) 0 hG hS
  rw [hm, levi_slots P x hp, levi_slots G x hG]
  dsimp [P]
  rw [hh, hh, hh]
  linarith only [levi_slots S x hS u w]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private lemma shift_curvature (Ω : TopologicalSpace.Opens Y) (x : Ω)
    (a : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) (q : ℝ) (A C : Y → ℝ)
    (ha : ∀ᶠ y in 𝓝 x.val, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y) :
    let R := fun z => ((extChartAt 𝓘(ℝ, F) x).symm z).val
    let G := fun z => Real.log (A (R z)) - q * Real.log (C (R z))
    let L := fun z => Real.log (Real.exp (a (R z) / 2) * A (R z)) - q * Real.log (C (R z))
    ∀ u w : TangentSpace 𝓘(ℝ, F) x,
      2 * modelDdc G (extChartAt 𝓘(ℝ, F) x x) u w + nativeDiscPointShift Ω a x ![u, w] =
        2 * modelDdc L (extChartAt 𝓘(ℝ, F) x x) u w := by
  intro R G L u w
  let c := chartAt F x
  let z := c x
  have hx : x ∈ c.source := mem_chart_source F x
  have he : R z = x.val := congrArg Subtype.val (c.left_inv hx)
  have hr : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ R z :=
    (contMDiff_subtype_val (U := Ω) (c.symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) (n := ∞) x) (c.map_source hx))
  have ht : Tendsto R (𝓝 z) (𝓝 x.val) := he ▸ hr.continuousAt.tendsto
  have hb := (ht.eventually ha).self_of_nhds
  have hG : ContDiffAt ℝ 2 G z := by
    exact (((hb.1.comp z hr).contDiffAt.log hb.2.1.ne').sub
      (contDiffAt_const.mul ((hb.2.2.1.comp z hr).contDiffAt.log hb.2.2.2.ne'))).of_le
        (by simp)
  unfold nativeDiscPointShift
  rw [manifoldDdc_eq_modelDdc]
  symm
  apply half_shift_slots G (a ∘ R) L z hG
    (((a.contMDiff _).comp z hr).contDiffAt.of_le (by simp))
  filter_upwards [ht.eventually ha] with y hy
  dsimp [L, G]
  rw [Real.log_mul (Real.exp_pos _).ne' hy.2.1.ne', Real.log_exp]
  ring

private lemma shift_canonical {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) (χ : Form F Ω 2)
    {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X) (a : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯)
    (hc : nativeDiscPointCanonical p F h m ε n D₀ α Ω W χ) :
    nativeDiscPointCanonical p F h m ε n D₀ α Ω
      (fun x => Real.exp (a x.val / 2) * W x) (χ + nativeDiscPointShift Ω a) := by
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, H⟩ := hc
  refine ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, ?_⟩
  intro e he
  refine ⟨(H e he).1, ?_⟩
  intro x
  obtain ⟨t, k, hm, hi, hs, L, f, j, A, C, b, hl, hj, hn, ho, hr, hw⟩ := (H e he).2 x
  let R := fun y => Real.exp (a y / 2)
  have hR : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ R := by
    apply Real.contDiff_exp.contMDiff.comp
    exact a.contMDiff.div_const _
  refine ⟨t, k, hm, hi, hs, L, f, j, fun y => R y * A y, C, b, hl, hj, hn, ho, ?_, ?_⟩
  · intro hx y r G u w
    have hh := shift_curvature Ω y a (1 / (ℓ : ℝ)) A C
      (hw.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) u w
    exact (congrArg (· + nativeDiscPointShift Ω a y ![u, w]) (hr hx u w)).trans hh
  · filter_upwards [hw] with y hy
    obtain ⟨ha, hap, hC, hCp, hb, hb', hv⟩ := hy
    refine ⟨(hR y).mul ha, mul_pos (Real.exp_pos _) hap, hC, hCp, hb, hb', ?_⟩
    intro hy' t ht'
    rw [mul_assoc, hv hy' t ht', ← mul_assoc]

/-- A global smooth factor with half the exponent changes both curvature slots
by exactly the same restricted Bott–Chern form. The inverse change uses its negative. -/
theorem native_disc_marking_pointshift : nativeDiscMarkingPointshiftContract := by
  intro M _ _ F _ _ _ Y _ _ _ h m ε n δ _ D₀ α Ω W χ X _ p a
  refine ⟨shift_canonical h m ε n D₀ α Ω W χ p a, ?_⟩
  intro H
  have hn := shift_canonical h m ε n D₀ α Ω _ _ p (-a) H
  have hr : nativeDiscPointShift Ω (-a) = -nativeDiscPointShift Ω a := by
    have h₀ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun x : Ω => a x.val) :=
      a.contMDiff.comp contMDiff_subtype_val
    have hh := manifoldDdc_smul J (-1 : ℝ) h₀ (contMDiff_const.mul h₀)
    simp only [neg_one_smul] at hh
    exact hh
  have he : (fun x : Ω => Real.exp ((-a) x.val / 2) * (Real.exp (a x.val / 2) * W x)) =
      W := by
    funext x
    change Real.exp (-a x.val / 2) * (Real.exp (a x.val / 2) * W x) = _
    rw [← mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hr, add_neg_cancel_right, he] at hn
  exact hn

end DifferentialGeometry.PDE.RicciFlow
end
