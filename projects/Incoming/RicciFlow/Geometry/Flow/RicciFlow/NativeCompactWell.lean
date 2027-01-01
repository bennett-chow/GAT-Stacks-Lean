/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNormalParameters

/-! # Localize the quadratic entropy test -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Tensor.Coordinates

/-- Fix the tests before the Laplacian neighborhood. Localize the low sublevel
inside any such neighborhood, with a separate inner chart for the integral. -/
def nativeCompactWellContract (p : M) (κ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) : Prop :=
  0 ∈ κ.source → κ 0 = p →
  ∀ W ∈ 𝓝 p, ∃ (f : Fin (Module.finrank ℝ E) → Sc) (v : Sc),
    (∀ i, HasCompactSupport (f i) ∧ tsupport (f i) ⊆ W) ∧
    (∀ i, ∀ᶠ x in 𝓝 p, f i x = toEuclidean (κ.symm x) i) ∧
    (∀ᶠ x in 𝓝 p, v x = ∑ i, (f i x) ^ 2) ∧
    (∀ x, 0 ≤ v x) ∧ v p = 0 ∧
    ∀ U ∈ 𝓝 p, ∀ O ∈ 𝓝 (0 : E), ∃ (b δ : ℝ) (Ω : Set E),
      0 < b ∧ IsCompact {x | v x ≤ 2 * b} ∧ {x | v x ≤ 2 * b} ⊆ U ∧
      0 < δ ∧ IsOpen Ω ∧ 0 ∈ Ω ∧ Ω ⊆ O ∧ Ω ⊆ κ.source ∧ IsOpen (κ '' Ω) ∧
      (∀ u ∈ Ω, v (κ u) = ‖toEuclidean u‖ ^ 2 ∧ ‖toEuclidean u‖ ^ 2 ≤ b) ∧
      ∀ x ∉ κ '' Ω, δ ≤ v x

local notation "R₀" => 𝓘(ℝ, E)

omit [T2Space M] in
private lemma outside_gap (p : M) (v : M → ℝ) (hv : Continuous v)
    (hz : ∀ x, x ≠ p → 0 < v x) (hc : IsCompact {x | v x ≤ 1 / 2})
    (U : Set M) (hu : U ∈ 𝓝 p) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∉ U, δ ≤ v x := by
  let K := {x | v x ≤ 1 / 2} ∩ (interior U)ᶜ
  have hK : IsCompact K := hc.inter_right isOpen_interior.isClosed_compl
  have h (x) (hx : x ∉ U) (hl : v x ≤ 1 / 2) : x ∈ K :=
    ⟨hl, fun h' => hx (interior_subset h')⟩
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hv.continuousOn
    have hxp : x ≠ p := fun he => hx.2 (he.symm ▸ mem_interior_iff_mem_nhds.mpr hu)
    refine ⟨v x, hz x hxp, fun y hy => ?_⟩
    rcases le_total (v y) (1 / 2) with hl | hl
    · exact hmin (h y hy hl)
    · exact le_trans hx.1 hl
  · refine ⟨1 / 2, by norm_num, fun y hy => le_of_not_gt fun hl => ?_⟩
    exact hne ⟨y, h y hy hl.le⟩

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma well_levels (p : M) (κ : PartialDiffeomorph R₀ I E M ∞)
    (hκ : 0 ∈ κ.source) (hp : κ 0 = p) (v : Sc) (hz : ∀ x, x ≠ p → 0 < v x)
    (hc : IsCompact {x | v x ≤ 1 / 2}) (he : ∀ᶠ u in 𝓝 (0 : E), v (κ u) = ‖toEuclidean u‖ ^ 2)
    (U : Set M) (hu : U ∈ 𝓝 p) (O : Set E) (ho : O ∈ 𝓝 (0 : E)) :
    ∃ (b δ : ℝ) (Ω : Set E),
      0 < b ∧ IsCompact {x | v x ≤ 2 * b} ∧ {x | v x ≤ 2 * b} ⊆ U ∧
      0 < δ ∧ IsOpen Ω ∧ 0 ∈ Ω ∧ Ω ⊆ O ∧ Ω ⊆ κ.source ∧ IsOpen (κ '' Ω) ∧
      (∀ u ∈ Ω, v (κ u) = ‖toEuclidean u‖ ^ 2 ∧ ‖toEuclidean u‖ ^ 2 ≤ b) ∧
      ∀ x ∉ κ '' Ω, δ ≤ v x := by
  have hv := v.contMDiff.continuous
  obtain ⟨d, hd, hout⟩ := outside_gap p v hv hz hc U hu
  let b := min d 1 / 4
  have hb : 0 < b := by unfold b; positivity
  have hd' : 2 * b < d := by unfold b; linarith [min_le_left d 1]
  have hl : 2 * b ≤ 1 / 2 := by unfold b; linarith [min_le_right d 1]
  have h₁ := hc.of_isClosed_subset (isClosed_le hv (continuous_const (y := 2 * b)))
    (fun _ h => le_trans h hl)
  have h₂ : {x | v x ≤ 2 * b} ⊆ U := by
    intro x hx
    by_contra hx'
    exact hd'.not_ge ((hout x hx').trans hx)
  have hs : ∀ᶠ u in 𝓝 (0 : E), ‖toEuclidean u‖ ^ 2 < b :=
    (toEuclidean.continuous.norm.pow 2).continuousAt.eventually (gt_mem_nhds (by simpa using hb))
  obtain ⟨Ω, hΩ, hopen, hzero⟩ := mem_nhds_iff.mp
    (inter_mem ho (inter_mem (κ.open_source.mem_nhds hκ) (he.and hs)))
  have hsrc : Ω ⊆ κ.source := fun _ hx => (hΩ hx).2.1
  have him : IsOpen (κ '' Ω) :=
    κ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hopen hsrc
  obtain ⟨δ, hδ, hgap⟩ := outside_gap p v hv hz hc _ (him.mem_nhds ⟨0, hzero, hp⟩)
  exact ⟨b, δ, Ω, hb, h₁, h₂, hδ, hopen, hzero, fun _ hx => (hΩ hx).1, hsrc, him,
    fun _ hx => ⟨(hΩ hx).2.2.1, (hΩ hx).2.2.2.le⟩, hgap⟩

omit [I.Boundaryless] in
private lemma cut_coordinates (p : M) (κ : PartialDiffeomorph R₀ I E M ∞)
    (χ : SmoothBumpFunction I p) (hχ : tsupport χ ⊆ κ.target) :
    ∃ f : Fin (Module.finrank ℝ E) → Sc, ∀ i,
      tsupport (f i) ⊆ tsupport χ ∧ ∀ x, f i x = χ x * toEuclidean (κ.symm x) i := by
  let L := fun i : Fin (Module.finrank ℝ E) =>
    (EuclideanSpace.proj i).comp (toEuclidean (E := E)).toContinuousLinearMap
  let F := fun i x => χ x * L i (κ.symm x)
  have ht (i) : tsupport (F i) ⊆ tsupport χ := tsupport_mul_subset_left
  have hf (i) : ContMDiff I 𝓘(ℝ) ∞ (F i) := by
    refine contMDiff_of_tsupport fun x hx => ?_
    have hk := κ.symm.contMDiffOn.contMDiffAt (κ.open_target.mem_nhds (hχ (ht i hx)))
    exact (χ.contMDiff x).mul ((L i).contDiff.contMDiff.contMDiffAt.comp x hk)
  exact ⟨fun i => ⟨F i, hf i⟩, fun i => ⟨ht i, fun _ => rfl⟩⟩

omit [I.Boundaryless] in
private lemma make_well (p : M) (χ : SmoothBumpFunction I p)
    (f : Fin (Module.finrank ℝ E) → Sc) :
    ∃ v : Sc, ∀ x, v x = (1 - χ x) ^ 2 + ∑ i, (f i x) ^ 2 := by
  let V := fun x => (1 - χ x) ^ 2 + ∑ i, (f i x) ^ 2
  have hv : ContMDiff I 𝓘(ℝ) ∞ V := by
    intro x
    simp only [V, sq]
    have h := (contMDiffAt_const (c := (1 : ℝ))).sub (χ.contMDiff x)
    exact (h.mul h).add (ContMDiffAt.sum fun i _ =>
      ((f i).contMDiff x).mul ((f i).contMDiff x))
  exact ⟨⟨V, hv⟩, fun _ => rfl⟩

omit [I.Boundaryless] in
/-- A single cutoff prevents extraneous zeros away from its plateau. -/
theorem native_compact_well (p : M) (κ : PartialDiffeomorph R₀ I E M ∞) :
    nativeCompactWellContract p κ := by
  intro hκ hp W hw
  have htar : p ∈ κ.target := hp ▸ κ.map_source hκ
  obtain ⟨χ, _, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp
    (inter_mem hw (κ.open_target.mem_nhds htar))
  obtain ⟨f, hf⟩ := cut_coordinates p κ χ (hχ.trans inter_subset_right)
  obtain ⟨v, hv⟩ := make_well p χ f
  have htest (i) : HasCompactSupport (f i) ∧ tsupport (f i) ⊆ W :=
    ⟨χ.hasCompactSupport.of_isClosed_subset isClosed_closure (hf i).1,
      (hf i).1.trans (hχ.trans inter_subset_left)⟩
  have hlocal (x) (hx : χ x = 1) : v x = ‖toEuclidean (κ.symm x)‖ ^ 2 := by
    rw [hv, hx, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
      EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [(hf i).2, hx, one_mul]
  have he : ∀ᶠ u in 𝓝 (0 : E), v (κ u) = ‖toEuclidean u‖ ^ 2 := by
    have hplate : ∀ᶠ x in 𝓝 (κ 0), χ x = 1 := by rw [hp]; exact χ.eventuallyEq_one
    filter_upwards [κ.open_source.mem_nhds hκ,
      (κ.mdifferentiableAt (by simp) hκ).continuousAt.eventually hplate] with u hu hx
    rw [hlocal _ hx, show κ.symm (κ u) = u from κ.left_inv hu]
  have h₀ : v p = 0 := by
    rw [← hp, he.self_of_nhds, map_zero, norm_zero]
    norm_num
  have hl (x) : (1 - χ x) ^ 2 ≤ v x := by
    rw [hv]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hn (x) : 0 ≤ v x := (sq_nonneg _).trans (hl x)
  have hz (x) (hx : x ≠ p) : 0 < v x := by
    by_contra! h
    have h1 : χ x = 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm ((hl x).trans h) (sq_nonneg _)))).symm
    have ht : x ∈ κ.target := (hχ (subset_tsupport χ
      (show x ∈ Function.support χ from ne_of_eq_of_ne h1 one_ne_zero))).2
    have hnorm := le_antisymm h (hn x)
    rw [hlocal x h1, sq_eq_zero_iff, norm_eq_zero, map_eq_zero_iff _ toEuclidean.injective]
      at hnorm
    exact hx ((κ.right_inv ht).symm.trans ((congrArg κ hnorm).trans hp))
  have hc : IsCompact {x | v x ≤ 1 / 2} := by
    apply χ.hasCompactSupport.of_isClosed_subset
      (isClosed_le v.contMDiff.continuous continuous_const)
    intro x hx
    apply subset_tsupport
    intro hzero
    have hb := hl x
    rw [hzero] at hb
    change v x ≤ 1 / 2 at hx
    linarith
  refine ⟨f, v, htest, ?_, ?_, hn, h₀, well_levels p κ hκ hp v hz hc he⟩
  · intro i
    filter_upwards [χ.eventuallyEq_one] with x hx
    rw [(hf i).2, show χ x = 1 from hx, one_mul]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    rw [hv, show χ x = 1 from hx, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]

end DifferentialGeometry.PDE.RicciFlow
end
