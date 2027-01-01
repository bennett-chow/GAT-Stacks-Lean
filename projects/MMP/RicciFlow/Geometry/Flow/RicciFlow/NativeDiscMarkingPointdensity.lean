/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointnormal

/-! # Recovering the smooth positive factor of the adapted density -/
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

/-- Local positive frame weights and squared sizes of local equations.
The singular powers occur only on the isomorphism locus. -/
def nativeDiscPointDensity (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] {δ : Type*} [Fintype δ]
    (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) : Prop :=
  ∀ p : Y, ∃ (ℓ : ℕ) (A B : Y → ℝ) (H s : δ → Y → ℝ), 0 < ℓ ∧
    (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ B y ∧ 0 < B y ∧
      ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y) ∧
    ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ Ω, (∀ i, 0 < s i y ∧ r y i = H i y * s i y) ∧
      W ⟨y, hy⟩ = A y * (B y * ∏ i, (s i y) ^ ((ℓ : ℝ) * α i)) ^ (1 / (ℓ : ℝ))

/-- The factor is unique even among continuous extensions and is smooth on the full model. -/
def nativeDiscMarkingPointdensityContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] {δ : Type*} [Fintype δ]
    (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ),
    Dense (Ω : Set Y) → (∀ x : Ω, ∀ i, 0 < r x i) → nativeDiscPointDensity F r α Ω W →
    ∃ W₀ : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ W₀ ∧ (∀ y, 0 < W₀ y) ∧
      (∀ x : Ω, W x = W₀ x * ∏ i, r x i ^ (α i)) ∧
      ∀ G : Y → ℝ, Continuous G → (∀ x : Ω, W x = G x * ∏ i, r x i ^ (α i)) → G = W₀

variable {δ : Type*} [Fintype δ]

private lemma frames_cancel (ℓ : ℕ) (hℓ : 0 < ℓ) (A B : ℝ) (hb : 0 < B)
    (H s r α : δ → ℝ) (hh : ∀ i, 0 < H i) (hs : ∀ i, 0 < s i ∧ r i = H i * s i) :
    A * (B * ∏ i, (s i) ^ ((ℓ : ℝ) * α i)) ^ (1 / (ℓ : ℝ)) =
      A * B ^ (1 / (ℓ : ℝ)) * (∏ i, H i ^ (-α i)) * ∏ i, r i ^ (α i) := by
  have hl : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hn (i) := (Real.rpow_pos_of_pos (hs i).1 ((ℓ : ℝ) * α i)).le
  rw [Real.mul_rpow hb.le (Finset.prod_nonneg fun i _ => hn i),
    ← Real.finsetProd_rpow _ _ (fun i _ => hn i), ← mul_assoc,
    mul_assoc (A * _), ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul (hs i).1.le, show ℓ * α i * (1 / (ℓ : ℝ)) = α i by field_simp,
    (hs i).2, Real.mul_rpow (hh i).le (hs i).1.le, Real.rpow_neg (hh i).le,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (hh i) _).ne']

variable {Y : Type*} [TopologicalSpace Y]

private lemma unique_at_dense (Ω : TopologicalSpace.Opens Y) (hΩ : Dense (Ω : Set Y))
    (R W : Ω → ℝ) (hr : ∀ x, 0 < R x) (y : Y) (f g : Y → ℝ)
    (hf : ContinuousAt f y) (hg : ContinuousAt g y)
    (ef : ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ Ω, W ⟨z, hz⟩ = f z * R ⟨z, hz⟩)
    (eg : ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ Ω, W ⟨z, hz⟩ = g z * R ⟨z, hz⟩) :
    f y = g y := by
  have : NeBot (𝓝[(Ω : Set Y)] y) := mem_closure_iff_nhdsWithin_neBot.mp (hΩ y)
  refine tendsto_nhds_unique_of_eventuallyEq (hf.continuousWithinAt (s := (Ω : Set Y)))
    hg.continuousWithinAt ?_
  filter_upwards [ef.filter_mono nhdsWithin_le_nhds, eg.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h₁ h₂ hz
  exact mul_right_cancel₀ (hr ⟨z, hz⟩).ne' ((h₁ hz).symm.trans (h₂ hz))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]

private lemma power_smooth (f : Y → ℝ) (p : Y) (α : ℝ)
    (hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ f p) (hp : 0 < f p) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun x => f x ^ α) p := by
  have h : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ α) (f p) :=
    contDiffAt_id.rpow_const_of_ne hp.ne'
  exact h.contMDiffAt.comp p hf

/-- Remove the divisor powers only on the dense open. The smooth positive expressions
in the local weights agree throughout their overlaps, including all crossings. -/
theorem native_disc_marking_pointdensity : nativeDiscMarkingPointdensityContract := by
  intro F _ _ Y _ _ δ _ r α Ω W hΩ hr h
  let R : Ω → ℝ := fun x => ∏ i, r x i ^ (α i)
  have hp (x : Ω) : 0 < R x :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hr x i) _
  have ht (p : Y) : ∃ b : Y → ℝ,
      (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ b y ∧ 0 < b y) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ Ω, W ⟨y, hy⟩ = b y * R ⟨y, hy⟩ := by
    obtain ⟨ℓ, A, B, H, s, hℓ, he, hw⟩ := h p
    refine ⟨fun y => A y * B y ^ (1 / (ℓ : ℝ)) * ∏ i, H i y ^ (-α i), ?_, ?_⟩
    · filter_upwards [he] with y hy
      obtain ⟨ha, ha', hb, hb', hH⟩ := hy
      have hh := ContMDiffAt.prod (t := Finset.univ)
        (f := fun i z => H i z ^ (-α i))
        (fun i _ => power_smooth _ _ _ (hH i).1 (hH i).2)
      exact ⟨(ha.mul (power_smooth _ _ _ hb hb')).mul hh,
        mul_pos (mul_pos ha' (Real.rpow_pos_of_pos hb' _))
          (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hH i).2 _)⟩
    · filter_upwards [he, hw] with y hy hy' hmem
      exact (hy' hmem).2.trans (frames_cancel ℓ hℓ _ _ hy.2.2.2.1 (fun i => H i y)
        (fun i => s i y) (r y) α (fun i => (hy.2.2.2.2 i).2) (hy' hmem).1)
  choose b hsm he using ht
  let W₀ := fun y => b y y
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ W₀ := by
    intro p
    apply (hsm p).self_of_nhds.1.congr_of_eventuallyEq
    filter_upwards [hsm p, (he p).eventually_nhds] with y hy hy'
    exact unique_at_dense Ω hΩ R W hp y (b y) (b p)
      (hsm y).self_of_nhds.1.continuousAt hy.1.continuousAt (he y) hy'
  have eq (x : Ω) : W x = W₀ x * R x := (he x).self_of_nhds x.property
  refine ⟨W₀, hs, fun y => (hsm y).self_of_nhds.2, eq, ?_⟩
  intro G hG eG
  funext y
  exact unique_at_dense Ω hΩ R W hp y G W₀ hG.continuousAt (hs y).continuousAt
    (Eventually.of_forall fun z hz => eG ⟨z, hz⟩) (Eventually.of_forall fun z hz => eq ⟨z, hz⟩)

end DifferentialGeometry.PDE.RicciFlow
end
