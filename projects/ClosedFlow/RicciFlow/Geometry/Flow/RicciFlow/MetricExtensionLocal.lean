/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension of a smooth metric family near a compact set

Bamler I's `exists_contMDiffOn_metric_family_extension` extends a closed-slab metric family
across the slab endpoints on a COMPACT manifold: compactness gives one positive time collar.
On a σ-compact Hausdorff manifold the same construction works near a compact set `C`: the
coefficients are extended near `Icc a b ×ˢ K'` for a compact neighbourhood `K'` of `C`,
symmetrized, and made positive on a product collar by the tube lemma; a smooth bump equal to
one on `K'` then blends them with a fixed metric of the family. The resulting family is a
smooth metric family on an open time collar, and agrees with the original one near `C` at
every time of the slab (Bamler, *Compactness theory of super Ricci flows*, Lemma 9.19,
gap G1). No evolution equation is extended.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `eventually_pos_family_local` from private
`eventually_pos_bilinear_section` in `Geometry/Metric/LocalRealization.lean`. Changes: a family `B
p` of bilinear forms at the points `f p`, continuous at `p₀`, in place of a smooth section of the
bundle of bilinear forms.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.LocalBarrier
open DifferentialGeometry DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Coefficients
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, Nonempty (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  {n : WithTop ℕ∞}

private theorem pullback_section_iff_local (f : C^n⟮I', M'; I, M⟯)
    (w : ∀ p : M', (f *ᵖ V) p) (U : Set M') :
    ContMDiffOn I' (I'.prod 𝓘(ℝ, F)) n
      (fun p => (⟨p, w p⟩ : TotalSpace F (f *ᵖ V))) U ↔
    ContMDiffOn I' (I.prod 𝓘(ℝ, F)) n
      (fun p => (⟨f p, w p⟩ : TotalSpace F V)) U := by
  constructor
  · intro h p hp
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨(f.contMDiff p).contMDiffWithinAt, ?_⟩
    exact (Bundle.contMDiffWithinAt_section.mp (h p hp))
  · intro h p hp
    exact Bundle.contMDiffWithinAt_section.mpr
      (Bundle.contMDiffWithinAt_totalSpace.mp (h p hp)).2

end Coefficients

section Bilinear
variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- Local smooth coefficient extensions near a compact subset of `ℝ × M` glue to one global
smooth bilinear-form-valued section agreeing with the given forms on that subset. -/
private theorem exists_extended_bilinear_coefficients_on {K : Set (ℝ × M)} (hK : IsCompact K)
    (B : (p : ℝ × M) → TangentSpace I p.2 →L[ℝ] TangentSpace I p.2 →L[ℝ] ℝ)
    (hloc : ∀ p ∈ K, ∃ U ∈ 𝓝 p,
      ∃ l : (p : ℝ × M) → TangentSpace I p.2 →L[ℝ] TangentSpace I p.2 →L[ℝ] ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun z => (⟨z.2, l z⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) U ∧
      ∀ z ∈ U, z ∈ K → l z = B z) :
    ∃ A : (p : ℝ × M) → TangentSpace I p.2 →L[ℝ] TangentSpace I p.2 →L[ℝ] ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p => (⟨p.2, A p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) ∧
      ∀ p ∈ K, A p = B p := by
  let : ∀ p : ℝ × M, AddCommGroup
      (((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) *ᵖ
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) p) :=
    fun p => inferInstanceAs (AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : ∀ p : ℝ × M, Module ℝ
      (((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) *ᵖ
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) p) :=
    fun p => inferInstanceAs (Module ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  obtain ⟨A, _, hA⟩ :=
    DifferentialGeometry.Topology.exists_contMDiffSection_eqOn_of_isCompact_of_local
    (I := 𝓘(ℝ, ℝ).prod I) (F := E →L[ℝ] E →L[ℝ] ℝ) (m := (⊤ : ℕ∞))
    ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) *ᵖ
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
    hK B (fun p hp => by
      obtain ⟨U, hU, l, hl, heq⟩ := hloc p hp
      exact ⟨U, hU, l, (pullback_section_iff_local (F := E →L[ℝ] E →L[ℝ] ℝ)
        (V := (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
        (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) l U).mpr hl, heq⟩)
  refine ⟨A, ?_, hA⟩
  have h := (pullback_section_iff_local (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
    (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) A univ).mp
    A.contMDiff.contMDiffOn
  exact contMDiffOn_univ.mp h

end Bilinear

section PositiveFamily
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {P : Type*} [TopologicalSpace P]

private theorem eventually_pos_family_local
    (f : P → M)
    (B : (p : P) → TangentSpace I (f p) →L[ℝ] TangentSpace I (f p) →L[ℝ] ℝ)
    (p₀ : P)
    (hB : ContinuousAt (fun p => (⟨f p, B p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) p₀)
    (hpos : ∀ v : TangentSpace I (f p₀), v ≠ 0 → 0 < B p₀ v v) :
    ∀ᶠ p in 𝓝 p₀, ∀ v : TangentSpace I (f p), v ≠ 0 → 0 < B p v v := by
  let e := trivializationAt E (TangentSpace I) (f p₀)
  let C : P → E →L[ℝ] E →L[ℝ] ℝ := fun p =>
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (f p₀) ⟨f p, B p⟩).2
  have hcf := (FiberBundle.continuousAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ) _).mp hB
  have hC : ContinuousAt C p₀ := hcf.2
  have hx : f p₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (f p₀)
  have hCp : ∀ v : E, v ≠ 0 → 0 < C p₀ v v := by
    intro v hv
    rw [DifferentialGeometry.BilinearForm.trivializationAt_apply (f p₀) hx]
    apply hpos
    intro heq
    have hv0 := congrArg (e.continuousLinearMapAt ℝ (f p₀)) heq
    rw [e.continuousLinearMapAt_symmL hx, map_zero] at hv0
    exact hv hv0
  have hcone : ∀ᶠ p in 𝓝 p₀, ∀ v : E, v ≠ 0 → 0 < C p v v :=
    hC (DifferentialGeometry.Analysis.isOpen_pos_diagonal.mem_nhds hCp)
  have hbase : ∀ᶠ p in 𝓝 p₀, f p ∈ e.baseSet :=
    hcf.1 (e.open_baseSet.mem_nhds hx)
  filter_upwards [hcone, hbase] with p hp hbase
  intro v hv
  let w := e.continuousLinearMapAt ℝ (f p) v
  have hw : w ≠ 0 := by
    intro heq
    have hv0 := congrArg (e.symmL ℝ (f p)) heq
    rw [e.symmL_continuousLinearMapAt hbase, map_zero] at hv0
    exact hv hv0
  have hval := hp w hw
  rw [DifferentialGeometry.BilinearForm.trivializationAt_apply (f p₀) hbase] at hval
  change 0 < B p (e.symmL ℝ (f p) (e.continuousLinearMapAt ℝ (f p) v))
    (e.symmL ℝ (f p) (e.continuousLinearMapAt ℝ (f p) v)) at hval
  rwa [e.symmL_continuousLinearMapAt hbase] at hval

end PositiveFamily

section Symmetry
variable [IsManifold I ∞ M]

private theorem exists_smooth_symmetrization_local
    (A : (p : ℝ × M) → TangentSpace I p.2 →L[ℝ] TangentSpace I p.2 →L[ℝ] ℝ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun (p : ℝ × M) => (⟨p.2, A p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))) :
    ∃ S : (p : ℝ × M) → TangentSpace I p.2 →L[ℝ] TangentSpace I p.2 →L[ℝ] ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun (p : ℝ × M) => (⟨p.2, S p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) ∧
      ∀ p v w, S p v w = (A p v w + A p w v) / 2 := by
  -- Auxiliary model norms only, used internally for the bilinear transpose API.
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup E)
  let : ∀ x : M, NormedSpace ℝ (TangentSpace I x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ E)
  let : ∀ x : M, AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : ∀ x : M, Module ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (Module ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  let : FiberBundle E (TangentSpace I : M → Type _) := inferInstance
  let : VectorBundle ℝ E (TangentSpace I : M → Type _) := inferInstance
  let Aflip : (p : ℝ × M) → TangentSpace I p.2 →L[ℝ] TangentSpace I p.2 →L[ℝ] ℝ :=
    fun p => (A p).flip
  let Sum : (p : ℝ × M) → TangentSpace I p.2 →L[ℝ] TangentSpace I p.2 →L[ℝ] ℝ :=
    fun p => A p + Aflip p
  let S : (p : ℝ × M) → TangentSpace I p.2 →L[ℝ] TangentSpace I p.2 →L[ℝ] ℝ :=
    fun p => (2 : ℝ)⁻¹ • Sum p
  refine ⟨S, ?_, fun p v w => ?_⟩
  · have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun (p : ℝ × M) => (⟨p.2, Aflip p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) := by
      intro p₀
      have h₀ := hA p₀
      rw [Bundle.contMDiffAt_totalSpace] at h₀ ⊢
      refine ⟨h₀.1, ?_⟩
      let e := trivializationAt E (TangentSpace I) p₀.2
      let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
        (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
      have hL := ContinuousLinearMap.contDiff (n := ∞) L
      have h := hL.contDiffAt.contMDiffAt.comp p₀ h₀.2
      apply h.congr_of_eventuallyEq
      have hbase : ∀ᶠ p : ℝ × M in 𝓝 p₀, p.2 ∈ e.baseSet :=
        continuous_snd.continuousAt (e.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) p₀.2))
      filter_upwards [hbase] with p hp
      ext v w
      change ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p₀.2) ⟨p.2, Aflip p⟩).2 v w =
        (((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p₀.2) ⟨p.2, A p⟩).2).flip v w
      rw [DifferentialGeometry.BilinearForm.trivializationAt_apply p₀.2 hp]
      simp only [ContinuousLinearMap.flip_apply]
      rw [DifferentialGeometry.BilinearForm.trivializationAt_apply p₀.2 hp]
      rfl
    exact contMDiff_const.smul_bundle (hA.add_bundle hf)
  · change (2 : ℝ)⁻¹ * (A p v w + A p w v) = (A p v w + A p w v) / 2
    ring

end Symmetry

section FullMetric
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Extension of a metric family near a compact set.** A closed-slab family of locally
smoothly extendible metrics on a σ-compact Hausdorff manifold has a jointly smooth metric
family on an open time collar of the slab that agrees with it, at every time of the slab, on
an open neighbourhood of a given compact set. Nothing is asserted away from that set. -/
theorem exists_metric_family_extension_near_isCompact
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b)
    {C : Set M} (hC : IsCompact C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : Set M, IsOpen N ∧ C ⊆ N ∧
      ∃ G : ℝ → SmoothRiemannianMetric I M,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun p => (⟨p.2, (G p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
            (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
          (Ioo (a - ε) (b + ε) ×ˢ univ) ∧
        ∀ s ∈ Icc a b, ∀ y ∈ N, (G s).inner y = (g s).inner y := by
  classical
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K', hK', hCK'⟩ := exists_compact_superset hC
  obtain ⟨A, hA, hAg⟩ := exists_extended_bilinear_coefficients_on (I := I)
    (isCompact_Icc.prod hK') (fun p => (g p.1).inner p.2) (fun p hp => by
      obtain ⟨U, hU, l, hl, heq⟩ := hg p ⟨hp.1, mem_univ _⟩
      exact ⟨U, hU, l, hl, fun z hz hzK => heq z hz ⟨hzK.1, mem_univ _⟩⟩)
  obtain ⟨S, hS, hval⟩ := exists_smooth_symmetrization_local A hA
  have hSg (p : ℝ × M) (hp : p ∈ Icc a b ×ˢ K') : S p = (g p.1).inner p.2 := by
    ext v w
    rw [hval, hAg p hp, (g p.1).symm p.2 w v]
    ring
  have hsym (p : ℝ × M) (v w : TangentSpace I p.2) : S p v w = S p w v := by
    rw [hval, hval]
    ring
  let P : Set (ℝ × M) := {p | ∀ v : TangentSpace I p.2, v ≠ 0 → 0 < S p v v}
  have hPo : IsOpen P := isOpen_iff_mem_nhds.mpr fun p hp =>
    eventually_pos_family_local Prod.snd S p hS.continuous.continuousAt hp
  have hKP : Icc a b ×ˢ K' ⊆ P := fun p hp v hv => by
    rw [hSg p hp]
    exact (g p.1).pos p.2 v hv
  obtain ⟨U, W, hU, hW, hIU, hKW, hUW⟩ := generalized_tube_lemma isCompact_Icc hK' hPo hKP
  obtain ⟨ε, hε, hεU⟩ := isCompact_Icc.exists_thickening_subset_open hU hIU
  have hcollar : Ioo (a - ε) (b + ε) ⊆ U := by
    intro t ht
    apply hεU
    rw [Metric.mem_thickening_iff]
    by_cases hta : t < a
    · refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hta)]
      linarith [ht.1]
    by_cases hbt : b < t
    · refine ⟨b, ⟨hab, le_rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbt)]
      linarith [ht.2]
    · exact ⟨t, ⟨le_of_not_gt hta, le_of_not_gt hbt⟩, by simpa using hε⟩
  obtain ⟨ψ, hψ0, hψ1, hψ01⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
    hW.isClosed_compl hK'.isClosed (disjoint_compl_left.mono_right hKW)
  let F : (p : ℝ × M) → TangentSpace I p.2 →L[ℝ] TangentSpace I p.2 →L[ℝ] ℝ :=
    fun p => ψ p.2 • S p + (1 - ψ p.2) • (g b).inner p.2
  have hψs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => ψ p.2) :=
    ψ.contMDiff.comp contMDiff_snd
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => (⟨p.2, F p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    (hψs.smul_bundle hS).add_bundle
      ((contMDiff_const.sub hψs).smul_bundle ((g b).contMDiff.comp contMDiff_snd))
  have hFapp (p : ℝ × M) (v w : TangentSpace I p.2) :
      F p v w = ψ p.2 * S p v w + (1 - ψ p.2) * (g b).inner p.2 v w := rfl
  have hFpos (p : ℝ × M) (hp : p.1 ∈ U) (v : TangentSpace I p.2) (hv : v ≠ 0) :
      0 < F p v v := by
    rw [hFapp]
    have hg0 := (g b).pos p.2 v hv
    obtain ⟨h0, h1⟩ := hψ01 p.2
    by_cases hψ : ψ p.2 = 0
    · rw [hψ]
      linarith
    · have hpW : p.2 ∈ W := by
        by_contra h
        exact hψ (hψ0 h)
      have hSpos := hUW ⟨hp, hpW⟩ v hv
      have hψpos : 0 < ψ p.2 := lt_of_le_of_ne h0 (Ne.symm hψ)
      have h2 : 0 ≤ (1 - ψ p.2) * (g b).inner p.2 v v := mul_nonneg (by linarith) hg0.le
      have h3 : 0 < ψ p.2 * S p v v := mul_pos hψpos hSpos
      linarith
  have hFsym (p : ℝ × M) (v w : TangentSpace I p.2) : F p v w = F p w v := by
    rw [hFapp, hFapp, hsym p v w, (g b).symm p.2 v w]
  have hsmooth (t : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => (⟨x, F (t, x)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  let metricAt (t : U) : SmoothRiemannianMetric I M := {
    inner := fun x => F (t, x)
    symm := fun x v w => hFsym (t, x) v w
    pos := fun x v hv => hFpos (t, x) t.property v hv
    isVonNBounded := fun x => posDef_isVonNBounded (E := E) (F (t, x))
      (hFpos (t, x) t.property)
    contMDiff := hsmooth t }
  have haU : a ∈ U := hIU ⟨le_rfl, hab⟩
  let G (t : ℝ) : SmoothRiemannianMetric I M :=
    if ht : t ∈ U then metricAt ⟨t, ht⟩ else metricAt ⟨a, haU⟩
  have hinner (t : ℝ) (ht : t ∈ U) (x : M) : (G t).inner x = F (t, x) := by
    simp only [G, dite_eq_left ht, metricAt]
  refine ⟨ε, hε, interior K', isOpen_interior, hCK', G, ?_, ?_⟩
  · apply hF.contMDiffOn.congr
    intro p hp
    rw [hinner p.1 (hcollar hp.1) p.2]
  · intro s hs y hy
    have hyK : y ∈ K' := interior_subset hy
    rw [hinner s (hIU hs) y]
    ext v w
    rw [hFapp, hψ1 hyK, hSg (s, y) ⟨hs, hyK⟩]
    simp

end FullMetric

end RicciFlow.Geometry.LocalBarrier
