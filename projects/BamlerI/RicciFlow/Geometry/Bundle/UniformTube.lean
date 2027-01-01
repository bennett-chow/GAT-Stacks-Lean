/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.VectorBundle.UniformDisk
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-!
# A uniform vector-bundle tube from local inverses

The actual base-preserving map restricts to a smooth inverse on a single positive
gauge disk over a neighborhood of a compact set. The gauge need only be continuous,
positive off zero and absolutely homogeneous. Empty sets and zero-rank fibers are
included. No continuity of an injectivity-radius function is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle
open scoped Manifold ContDiff Topology
namespace Bundle
variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {I : ModelWithCorners ℝ G H} [ChartedSpace H (TotalSpace F E)]
  {G' H' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ G' H'} [ChartedSpace H' (B × Z)] [T2Space (B × Z)]

/-- A base-preserving local diffeomorphism near a compact zero section restricts
to one diffeomorphism on a uniform positive gauge disk over an open base collar. -/
theorem exists_uniform_diffeomorph_gauge_tube
    {S : Set B} (hS : IsOpen S) (ρ : TotalSpace F E → ℝ)
    (hρ : ContinuousOn ρ (TotalSpace.proj ⁻¹' S))
    (hhom : ∀ b ∈ S, ∀ r : ℝ, ∀ v : E b, ρ ⟨b, r • v⟩ = |r| * ρ ⟨b, v⟩)
    (hpos : ∀ b ∈ S, ∀ v : E b, v ≠ 0 → 0 < ρ ⟨b, v⟩)
    {C : Set B} (hC : IsCompact C) (hCS : C ⊆ S)
    (f : TotalSpace F E → B × Z) {D : Set (TotalSpace F E)} (hD : IsOpen D)
    (hCD : ∀ b ∈ C, zeroSection F E b ∈ D)
    (hbase : ∀ q ∈ D, (f q).1 = q.proj)
    (hloc : ∀ b ∈ C, IsLocalDiffeomorphAt I J ∞ f (zeroSection F E b)) :
    ∃ V : Set B, IsOpen V ∧ C ⊆ V ∧ V ⊆ S ∧ ∃ r : ℝ, 0 < r ∧
      ∃ Φ : PartialDiffeomorph I J (TotalSpace F E) (B × Z) ∞,
        Φ.source = {q | q.proj ∈ V ∧ ρ q < r} ∧
        Φ.target = f '' Φ.source ∧ Φ.source ⊆ D ∧ Φ.toFun = f := by
  classical
  by_cases hne : C.Nonempty
  · have hzero : Continuous (zeroSection F E) :=
      Bundle.Trivialization.continuous_zeroSection ℝ
    have hloc' : IsLocalDiffeomorphOn I J ∞ f (zeroSection F E '' C) := by
      rintro ⟨q, b, hb, rfl⟩
      exact hloc b hb
    have hinj : InjOn f (zeroSection F E '' C) := by
      rintro q ⟨b, hb, rfl⟩ q' ⟨b', hb', rfl⟩ heq
      have hbb : b = b' := by
        have h := congrArg Prod.fst heq
        simpa only [hbase _ (hCD b hb), hbase _ (hCD b' hb'), zeroSection_proj] using h
      exact congrArg (zeroSection F E) hbb
    obtain ⟨φ, hsrc, hf⟩ :=
      DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
        hloc' (hC.image hzero) (hne.image _) hinj
    let ψ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict φ D hD
    have hCψ : ∀ b ∈ C, zeroSection F E b ∈ ψ.source := by
      intro b hb
      exact ⟨hsrc ⟨b, hb, rfl⟩, hCD b hb⟩
    obtain ⟨V, hV, hCV, hVS, r, hr, hsub⟩ :=
      exists_uniform_gauge_disk_subset hS ρ hρ hhom hpos hC hCS ψ.open_source hCψ
    let U : Set (TotalSpace F E) := {q | q.proj ∈ V ∧ ρ q < r}
    have hUψ : U ⊆ ψ.source := fun q hq => hsub q hq.1 hq.2
    have hρV : ContinuousOn ρ (TotalSpace.proj ⁻¹' V) :=
      hρ.mono (preimage_mono hVS)
    have hU : IsOpen U := hρV.isOpen_inter_preimage
      (hV.preimage (FiberBundle.continuous_proj F E)) isOpen_Iio
    let Φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict ψ U hU
    have hs : Φ.source = U := inter_eq_right.mpr hUψ
    have hforward : Φ.toFun = f := hf
    have ht : Φ.target = f '' Φ.source := by
      rw [← Φ.toPartialEquiv.image_source_eq_target]
      exact congrArg (fun k => k '' Φ.source) hforward
    exact ⟨V, hV, hCV, hVS, r, hr, Φ, hs, ht, fun _ h => h.1.2, hforward⟩
  · have hempty : C = ∅ := not_nonempty_iff_eq_empty.mp hne
    let Φ : PartialDiffeomorph I J (TotalSpace F E) (B × Z) ∞ :=
      { toFun := f
        invFun := fun q => zeroSection F E q.1
        source := ∅
        target := ∅
        map_source' := fun _ h => h.elim
        map_target' := fun _ h => h.elim
        left_inv' := fun _ h => h.elim
        right_inv' := fun _ h => h.elim
        open_source := isOpen_empty
        open_target := isOpen_empty
        contMDiffOn_toFun := contMDiffOn_empty
        contMDiffOn_invFun := contMDiffOn_empty }
    refine ⟨∅, isOpen_empty, by simp [hempty], empty_subset _, 1, one_pos, Φ, ?_, ?_,
      empty_subset _, rfl⟩
    · ext q
      simp only [Φ, mem_empty_iff_false, mem_ofPred_eq, false_and]
    · exact (image_empty f).symm

end Bundle
