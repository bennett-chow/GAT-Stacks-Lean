/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSheetlift

/-! # Smooth structure on a regular piece from ambient graph germs -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- The included points use ambient graph germs of one fixed dimension.
Missing points use the partition and the same boundary polynomial. -/
def nativeDiscChartPiece {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    (S : Set X) (ι : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F) (n : ℕ) : Prop :=
  (∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0)) ∧
  (∀ x ∈ S, let y := ι x
    nativeDiscMarkingPatch (U y ∩ (c y).symm ⁻¹' (ι '' S)) (c y y) (n + 1)) ∧
  ∀ x ∈ closure S, x ∉ S →
    let y := ι x
    nativeDiscMarkingPartition (U y ∩ (c y).symm ⁻¹' (ι '' S)) (U y) (c y y)

/-- Obtain the manifold structure and local splittings on the given subtype. -/
def nativeDiscMarkingChartpieceContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    {X : Type*} [TopologicalSpace X] {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F),
    (∀ y, c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y) →
    (∀ y, y ∈ (c y).source ∧ IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y) →
    ∀ (S : Set X) (ι : X → Y) (n : ℕ), Topology.IsEmbedding ι →
      nativeDiscChartPiece (F := F) S ι V c U n → nativeDiscPartitionPiece (F := F) S ι V c U n

open private lift_smooth from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSheetlift

private lemma piece_upgrade {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : D → F} {x : D} (h : ContDiffAt ℂ 2 f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℂ ∞ f y := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (h.eventually (by decide))
  exact (ho.eventually_mem hx).mono (lift_smooth f U ho (fun _ hy => hu hy))

section Piece

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] [ChartedSpace F Y]
local notation "I₀" => 𝓘(ℂ, D)
local notation "I₁" => 𝓘(ℂ, F)

private lemma piece_open (J : S → Y) (hj : Topology.IsEmbedding J) (a : S)
    (f : Y → D) (g : D → S)
    (hs : ∀ᶠ x in 𝓝 a, g (f (J x)) = x ∧ ContMDiffAt I₁ I₀ ∞ f (J x))
    (ht : ∀ᶠ z in 𝓝 (f (J a)), f (J (g z)) = z ∧ ContMDiffAt I₀ I₁ ∞ (J ∘ g) z) :
    ∃ e : OpenPartialHomeomorph S D, a ∈ e.source ∧
      (∀ x ∈ e.source, e x = f (J x) ∧ ContMDiffAt I₁ I₀ ∞ f (J x)) ∧
      ∀ z ∈ e.target, ContMDiffAt I₀ I₁ ∞ (J ∘ e.symm) z := by
  obtain ⟨A, ha, hoa, hx⟩ := mem_nhds_iff.mp hs
  obtain ⟨B, hb, hob, hz⟩ := mem_nhds_iff.mp ht
  have h₁ : ContinuousOn (f ∘ J) A :=
    fun x h => ((ha h).2.continuousAt.comp (hj.continuous.continuousAt
      (x := x))).continuousWithinAt
  have h₂ : ContinuousOn g B :=
    fun _ h => (hj.isInducing.continuousAt_iff.mpr (hb h).2.continuousAt).continuousWithinAt
  let e : OpenPartialHomeomorph S D := {
    toFun := f ∘ J
    invFun := g
    source := A ∩ (f ∘ J) ⁻¹' B
    target := B ∩ g ⁻¹' A
    map_source' := fun x h => ⟨h.2, show g (f (J x)) ∈ A by rw [(ha h.1).1]; exact h.1⟩
    map_target' := fun z h => ⟨h.2, show f (J (g z)) ∈ B by rw [(hb h.1).1]; exact h.1⟩
    left_inv' := fun _ h => (ha h.1).1
    right_inv' := fun _ h => (hb h.1).1
    continuousOn_toFun := h₁.mono inter_subset_left
    continuousOn_invFun := h₂.mono inter_subset_left
    open_source := h₁.isOpen_inter_preimage hoa hob
    open_target := h₂.isOpen_inter_preimage hob hoa }
  exact ⟨e, ⟨hx, hz⟩, fun _ h => ⟨rfl, (ha h.1).2⟩, fun _ h => (hb h.1).2⟩

private lemma piece_chart [FiniteDimensional ℂ F] {n : ℕ}
    (J : S → Y) (hj : Topology.IsEmbedding J) (a : S)
    (c : OpenPartialHomeomorph Y F) (hc : c ∈ IsManifold.maximalAtlas I₁ ∞ Y)
    (U : Set F) (hc' : J a ∈ c.source) (hu : IsOpen U) (ht : U ⊆ c.target)
    (hy : c (J a) ∈ U)
    (hp : nativeDiscMarkingPatch (U ∩ c.symm ⁻¹' range J) (c (J a)) (n + 1)) :
    let N := EuclideanSpace ℂ (Fin (n + 1))
    ∃ (e : OpenPartialHomeomorph S N) (f : Y → N), a ∈ e.source ∧
      (∀ x ∈ e.source, e x = f (J x) ∧ ContMDiffAt I₁ 𝓘(ℂ, N) ∞ f (J x)) ∧
      ∀ z ∈ e.target, ContMDiffAt 𝓘(ℂ, N) I₁ ∞ (J ∘ e.symm) z := by
  intro N
  obtain ⟨G, L, _hG, hL, hg, hl, h₁, h₂⟩ := hp
  let : Nonempty S := ⟨a⟩
  let f := L ∘ c
  let g := Function.invFun J ∘ c.symm ∘ G
  have hγ : J ∘ g =ᶠ[𝓝 (0 : N)] c.symm ∘ G :=
    h₁.mono fun _ h => Function.invFun_eq h.1.2
  have ha : Tendsto (c ∘ J) (𝓝 a) (𝓝 (c (J a))) :=
    (c.continuousAt hc').comp hj.continuous.continuousAt
  have hnear := hj.continuous.continuousAt.eventually (c.open_source.eventually_mem hc')
  have hσ : Tendsto (c ∘ J) (𝓝 a) (𝓝[U ∩ c.symm ⁻¹' range J] c (J a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ha, ?_⟩
    filter_upwards [hnear, ha (hu.mem_nhds hy)] with x hx hx'
    exact ⟨hx', x, (c.left_inv hx).symm⟩
  have hs : ∀ᶠ x in 𝓝 a, g (f (J x)) = x ∧ ContMDiffAt I₁ 𝓘(ℂ, N) ∞ f (J x) := by
    filter_upwards [hnear, hσ.eventually h₂, ha.eventually (piece_upgrade hl)] with x hx he hf
    change ContDiffAt ℂ ∞ L (c (J x)) at hf
    refine ⟨?_, hf.contMDiffAt.comp (J x) (contMDiffAt_of_mem_maximalAtlas hc hx)⟩
    change Function.invFun J (c.symm (G (L ((c ∘ J) x)))) = x
    rw [he, Function.comp_apply, c.left_inv hx, Function.leftInverse_invFun hj.injective x]
  have ht' : ∀ᶠ z in 𝓝 (f (J a)), f (J (g z)) = z ∧
      ContMDiffAt 𝓘(ℂ, N) I₁ ∞ (J ∘ g) z := by
    rw [show f (J a) = 0 from hL]
    filter_upwards [h₁, hγ.eventuallyEq_nhds, piece_upgrade hg] with z hz he hg'
    have htarget := ht hz.1.1
    constructor
    · change L (c ((J ∘ g) z)) = z
      rw [he.eq_of_nhds, Function.comp_apply, c.right_inv htarget, hz.2]
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hc htarget).comp z
      hg'.contMDiffAt).congr_of_eventuallyEq he
  obtain ⟨e, he⟩ := piece_open J hj a f g hs ht'
  exact ⟨e, f, he⟩

private lemma piece_manifold [FiniteDimensional ℂ D] [SecondCountableTopology S]
    (J : S → Y) (e : S → OpenPartialHomeomorph S D) (f : S → Y → D)
    (h₀ : ∀ a, a ∈ (e a).source)
    (h₁ : ∀ a, ∀ x ∈ (e a).source, e a x = f a (J x) ∧ ContMDiffAt I₁ I₀ ∞ (f a) (J x))
    (h₂ : ∀ a, ∀ z ∈ (e a).target, ContMDiffAt I₀ I₁ ∞ (J ∘ (e a).symm) z) :
    ∃ C : ChartedSpace D S, letI : ChartedSpace D S := C
    ∃ H : IsManifold I₀ ∞ S, letI : IsManifold I₀ ∞ S := H
    ∃ _ : SigmaCompactSpace S, ContMDiff I₀ I₁ ∞ J ∧
      ∀ a : S, ∃ r : Y → S, ContMDiffAt I₁ I₀ ∞ r (J a) ∧
        ∀ᶠ b in 𝓝 a, r (J b) = b := by
  let C : ChartedSpace D S := {
    atlas := range e
    chartAt := e
    mem_chart_source := h₀
    chart_mem_atlas := fun a => mem_range_self a }
  have H : IsManifold I₀ ∞ S := by
    refine isManifold_of_contDiffOn I₀ ∞ S ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ z hz
    have hz₀ : z ∈ (e a).target := hz.1.1
    have hz₁ : (e a).symm z ∈ (e b).source := hz.1.2
    have ht : ContMDiffAt I₀ I₀ ∞ (f b ∘ J ∘ (e a).symm) z :=
      (h₁ b _ hz₁).2.comp z (h₂ a z hz₀)
    apply ContDiffAt.contDiffWithinAt
    apply (contMDiffAt_iff_contDiffAt.mp ht).congr_of_eventuallyEq
    filter_upwards [(e a).continuousAt_symm hz₀ ((e b).open_source.mem_nhds hz₁)] with t ht'
    exact (h₁ b _ ht').1
  let : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I₀
  have he (a) : e a ∈ IsManifold.maximalAtlas I₀ ∞ S :=
    IsManifold.chart_mem_maximalAtlas a
  refine ⟨C, H, inferInstance, ?_, ?_⟩
  · intro a
    have ha := contMDiffAt_of_mem_maximalAtlas (he a) (h₀ a)
    apply ((h₂ a _ ((e a).map_source (h₀ a))).comp a ha).congr_of_eventuallyEq
    filter_upwards [(e a).open_source.mem_nhds (h₀ a)] with b hb
    exact congrArg J ((e a).left_inv hb).symm
  intro a
  have hx : f a (J a) ∈ (e a).target := by
    rw [← (h₁ a a (h₀ a)).1]
    exact (e a).map_source (h₀ a)
  refine ⟨(e a).symm ∘ f a, (contMDiffAt_symm_of_mem_maximalAtlas (he a) hx).comp
    (J a) (h₁ a a (h₀ a)).2, ?_⟩
  filter_upwards [(e a).open_source.mem_nhds (h₀ a)] with b hb
  rw [Function.comp_apply, ← (h₁ a b hb).1, (e a).left_inv hb]

end Piece

/-- Glue the split charts on the existing subspace topology. -/
theorem native_disc_marking_chartpiece : nativeDiscMarkingChartpieceContract := by
  intro F _ _ _ Y _ _ _ _ _ X _ k V c U hc hu S ι n hi hp
  obtain ⟨⟨d, P, hP, hd, hb⟩, hinc, hbd⟩ := hp
  let J : S → Y := ι ∘ Subtype.val
  have hj : Topology.IsEmbedding J := hi.comp Topology.IsEmbedding.subtypeVal
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact F Y
  let : SecondCountableTopology S := hj.secondCountableTopology
  have he : range J = ι '' S := by
    rw [show J = ι ∘ Subtype.val from rfl, range_comp, Subtype.range_val]
  have hcharts (a : S) := by
    obtain ⟨hy, ho, ht, hz⟩ := hu (J a)
    have h := hinc a.val a.property
    rw [← he] at h
    exact piece_chart (n := n) J hj a _ (hc (J a)) _ hy ho ht hz h
  choose e f h₀ h₁ h₂ using hcharts
  obtain ⟨C, H, K, hs, hr⟩ := piece_manifold J e f h₀ h₁ h₂
  exact ⟨C, H, K, hs, d, P, hP, hd, hb, hr, hbd⟩

end DifferentialGeometry.PDE.RicciFlow
end
