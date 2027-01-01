/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.VectorBundle.UniformDisk
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-!
# A uniform vector-bundle disk from local inverses at the zero section

Preservation of the base coordinate proves injectivity on the compact zero
section. The local inverses then glue on an open neighborhood. Uniform gauge
disk containment gives one radius without choosing an injectivity-radius function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
namespace Bundle
variable {B F : Type*} [TopologicalSpace B] [T2Space B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ChartedSpace HZ Z]

/-- The original uniform bundle-tube conclusion holds for continuous positive
homogeneous gauges, hence for continuous fiber norms. Empty compact sets and
rank-zero fibers are included, and the original map is retained exactly. -/
theorem exists_uniform_localDiffeomorph_tube
    (ρ : TotalSpace F E → ℝ) (hρ : Continuous ρ)
    (hhom : ∀ b : B, ∀ r : ℝ, ∀ v : E b, ρ ⟨b, r • v⟩ = |r| * ρ ⟨b, v⟩)
    (hpos : ∀ b : B, ∀ v : E b, v ≠ 0 → 0 < ρ ⟨b, v⟩)
    {C : Set B} (hC : IsCompact C) {U : Set (TotalSpace F E)} (hU : IsOpen U)
    (hCU : ∀ b ∈ C, zeroSection F E b ∈ U)
    (f : TotalSpace F E → B × Z) (hbase : ∀ q ∈ U, (f q).1 = q.proj)
    (hloc : ∀ b ∈ C, IsLocalDiffeomorphAt (IB.prod 𝓘(ℝ, F)) (IB.prod IZ) ∞
      f (zeroSection F E b)) :
    ∃ V : Set B, IsOpen V ∧ C ⊆ V ∧ ∃ r > 0,
      ∃ Φ : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) (IB.prod IZ)
        (TotalSpace F E) (B × Z) ∞,
        Φ.source = {q | q.proj ∈ V ∧ ρ q < r} ∧
        Φ.source ⊆ U ∧ Φ.target = f '' Φ.source ∧ Φ.toFun = f := by
  classical
  by_cases hne : C.Nonempty
  · have hZ : Continuous (zeroSection F E : B → TotalSpace F E) :=
      Trivialization.continuous_zeroSection ℝ
    have hL : IsLocalDiffeomorphOn (IB.prod 𝓘(ℝ, F)) (IB.prod IZ) ∞ f
        (zeroSection F E '' C) := by
      rintro ⟨q, b, hb, rfl⟩
      exact hloc b hb
    have hi : InjOn f (zeroSection F E '' C) := by
      rintro q ⟨b, hb, rfl⟩ q' ⟨b', hb', rfl⟩ heq
      have he := congrArg Prod.fst heq
      rw [hbase _ (hCU b hb), hbase _ (hCU b' hb')] at he
      exact congrArg (zeroSection F E) he
    obtain ⟨φ, hsrc, hf⟩ := hL.exists_partialDiffeomorph_of_isCompact
      (hC.image hZ) (hne.image (zeroSection F E)) hi
    let ψ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict φ U hU
    have hz (b : B) (hb : b ∈ C) : zeroSection F E b ∈ ψ.source :=
      ⟨hsrc ⟨b, hb, rfl⟩, hCU b hb⟩
    obtain ⟨V, hV, hCV, _, r, hr, hsub⟩ := exists_uniform_gauge_disk_subset isOpen_univ ρ
      hρ.continuousOn (fun b _ => hhom b) (fun b _ => hpos b) hC (subset_univ _)
      ψ.open_source hz
    let D : Set (TotalSpace F E) := {q | q.proj ∈ V ∧ ρ q < r}
    have hD : IsOpen D := (hV.preimage (FiberBundle.continuous_proj F E)).inter
      (hρ.isOpen_preimage _ isOpen_Iio)
    have hDψ : D ⊆ ψ.source := fun q hq => hsub q hq.1 hq.2
    let Φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict ψ D hD
    have hsource : Φ.source = D := inter_eq_right.mpr hDψ
    have hforward : Φ.toFun = f := hf
    have htarget : Φ.target = f '' Φ.source := by
      rw [← Φ.toPartialEquiv.image_source_eq_target]
      exact congrArg (fun g => g '' Φ.source) hforward
    exact ⟨V, hV, hCV, r, hr, Φ, hsource, fun q hq => hq.1.2, htarget, hforward⟩
  · have hCempty : C = ∅ := not_nonempty_iff_eq_empty.mp hne
    let Φ : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) (IB.prod IZ)
        (TotalSpace F E) (B × Z) ∞ :=
      { toFun := f
        invFun := fun p => zeroSection F E p.1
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
    refine ⟨∅, isOpen_empty, by simp only [hCempty, subset_refl], 1, one_pos, Φ,
      ?_, empty_subset _, ?_, rfl⟩
    · ext q
      simp only [Φ, mem_empty_iff_false, mem_ofPred_eq, false_and]
    · exact (image_empty f).symm

end Bundle
