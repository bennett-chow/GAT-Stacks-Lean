/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.LevelAtlas
import DifferentialGeometry.Topology.Manifold.Sard
import DifferentialGeometry.Topology.Morse.CriticalPoint
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Topology.Manifold.ModelWithCorners
import Mathlib.Geometry.Manifold.Instances.Real
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion

/-!
# A compact manifold containing a prescribed compact neighborhood

Choose a compactly supported smooth bump f equal to one near K and a regular
value a in (0,1). The level f(x) - a - z² = 0 in M × ℝ is compact and regular.
On the open neighborhood interior{f=1}, its positive graph has constant height.

The construction engine returns the actual smooth product embedding and this
constant-height graph identity, together with a bundled neighborhood
diffeomorphism. These witnesses let metric consumers induce the product metric
and prove exact agreement. The classical neighborhood theorem forgets the
additional data. No metric, completeness, connectedness or orientation is needed;
dimension zero and the empty compact set are allowed.

The target uses the standard finite-coordinate smooth model. An inner-product
consumer must transport the model by a continuous linear equivalence; the
supremum norm on `Fin n → ℝ` is not silently treated as Euclidean.
-/

noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology

universe uM
namespace RicciFlow.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem regular_double
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (hreg : ∀ x, f x = a → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    {p : M × ℝ} (hp : f p.1 - a - p.2 ^ 2 = 0) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : M × ℝ => f q.1 - a - q.2 ^ 2) p ≠ 0 := by
  let F : M × ℝ → ℝ := fun q => f q.1 - a - q.2 ^ 2
  have hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F :=
    ((hf.comp contMDiff_fst).sub contMDiff_const).sub (contMDiff_snd.pow 2)
  intro hzero
  have hV : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ => (p.1, z)) := contMDiff_const.prodMk contMDiff_id
  have hv := mfderiv_comp p.2 (hF.mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => f p.1 - a - z ^ 2) p.2 =
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F p).comp _ at hv
  rw [hzero, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at hv
  change fderiv ℝ (fun z : ℝ => f p.1 - a - z ^ 2) p.2 = 0 at hv
  have hd : HasDerivAt (fun z : ℝ => f p.1 - a - z ^ 2) (-2 * p.2) p.2 := by
    convert (hasDerivAt_const p.2 (f p.1 - a)).sub ((hasDerivAt_id p.2).pow 2) using 1
    · rfl
    · dsimp
      ring
  have hz : p.2 = 0 := by
    have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hv
    rw [hd.hasFDerivAt.fderiv] at hh
    change 1 * (-2 * p.2) = 0 at hh
    linarith
  apply hreg p.1 (by
    simpa only [hz, zero_pow (by norm_num : 2 ≠ 0), sub_zero, sub_eq_zero] using hp)
  have hH : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x : M => (x, p.2)) := contMDiff_id.prodMk contMDiff_const
  have hh := mfderiv_comp p.1 (hF.mdifferentiableAt (by simp))
    (hH.mdifferentiableAt (by simp))
  change mfderiv I 𝓘(ℝ, ℝ) (fun x => f x - a - p.2 ^ 2) p.1 =
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F p).comp _ at hh
  rw [hzero, ContinuousLinearMap.zero_comp] at hh
  change mfderiv I 𝓘(ℝ, ℝ) ((f - fun _ => a) - fun _ => p.2 ^ 2) p.1 = 0 at hh
  rw [mfderiv_sub ((hf.mdifferentiableAt (by simp)).sub mdifferentiableAt_const)
    mdifferentiableAt_const,
    mfderiv_sub (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mfderiv_const, mfderiv_const] at hh
  change (mfderiv I 𝓘(ℝ, ℝ) f p.1 : E →L[ℝ] ℝ) - 0 - 0 = 0 at hh
  simpa only [sub_zero] using hh

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [ChartedSpace H M] in
private theorem compact_double
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hbound : ∀ x, f x ≤ 1) {a : ℝ} (ha : 0 < a) :
    IsCompact {p : M × ℝ | f p.1 - a - p.2 ^ 2 = 0} := by
  have hclosed : IsClosed {p : M × ℝ | f p.1 - a - p.2 ^ 2 = 0} :=
    isClosed_eq (((hf.comp continuous_fst).sub continuous_const).sub
      (continuous_snd.pow 2)) continuous_const
  refine (hc.prod (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))).of_isClosed_subset
    hclosed ?_
  intro p hp
  change f p.1 - a - p.2 ^ 2 = 0 at hp
  have hz : p.2 ^ 2 ≤ 1 := by
    have hb := hbound p.1
    linarith
  refine ⟨subset_tsupport f ?_, abs_le.mp ((sq_le_one_iff_abs_le_one p.2).mp hz)⟩
  intro hzero
  have hsq := sq_nonneg p.2
  rw [hzero] at hp
  linarith

/-- A compact part of a smooth manifold has a compact smooth product embedding
whose restriction to an open neighborhood of that part is a constant-height
graph. The topology, smooth structure, embedding and neighborhood diffeomorphism
are all supplied as compatible witnesses. -/
theorem exists_closed_neighborhood_embedding [T2Space M] [SigmaCompactSpace M]
    {K : Set M} (hK : IsCompact K) :
    ∃ (N : Type uM) (tN : TopologicalSpace N),
      letI := tN
      ∃ cN : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) N,
        letI := cN
        T2Space N ∧ CompactSpace N ∧
        IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ N ∧
        ∃ j : N → M × ℝ,
          IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ j ∧
          ∃ (c : ℝ) (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N),
            K ⊆ U ∧ ∃ Φ : Diffeomorph I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) U V ∞,
              ∀ x : U, j (Φ x).val = (x.val, c) := by
  classical
  obtain ⟨f, hf, hc, hone, _, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hK isOpen_univ (subset_univ K)
  obtain ⟨a, ha, hreg⟩ := hf.exists_regular_value_of_hasCompactSupport hc
    (by norm_num : (0 : ℝ) < 1)
  let F : M × ℝ → ℝ := fun p => f p.1 - a - p.2 ^ 2
  have hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F :=
    ((hf.comp contMDiff_fst).sub contMDiff_const).sub (contMDiff_snd.pow 2)
  let e : (E × ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ E + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp only [Module.finrank_prod,
      Module.finrank_self, Module.finrank_fin_fun])
  let J := (I.prod 𝓘(ℝ, ℝ)).transContinuousLinearEquiv e
  have hFJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ F :=
    e.contMDiff_transContinuousLinearEquiv_left.mpr hF
  have hrJ : ∀ p, F p = 0 → mfderiv J 𝓘(ℝ, ℝ) F p ≠ 0 := by
    intro p hp hzero
    exact regular_double hf hreg hp
      ((DifferentialGeometry.Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff
        (I.prod 𝓘(ℝ, ℝ)) e F p).mp hzero)
  let N := {p : M × ℝ // F p = 0}
  let cs := DifferentialGeometry.Manifold.RegularLevel.levelChartedSpace J hFJ hrJ
  let := cs
  let := DifferentialGeometry.Manifold.RegularLevel.levelIsManifold J hFJ hrJ
  let : CompactSpace N := isCompact_iff_compactSpace.mp
    (compact_double hf.continuous hc (fun x => (hbound (mem_range_self x)).2) ha.1)
  have hinc : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Subtype.val : N → M × ℝ) :=
    e.contMDiff_transContinuousLinearEquiv_right.mp
      (DifferentialGeometry.Manifold.RegularLevel.contMDiff_level_inclusion J hFJ hrJ)
  have hemb : IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ (Subtype.val : N → M × ℝ) := by
    refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
      (by simp) hinc ?_, .subtypeVal⟩
    intro p v w hvw
    have hj := DifferentialGeometry.Manifold.RegularLevel.isSmoothEmbedding_level_inclusion
      J hFJ hrJ
    apply hj.isImmersion.mfderiv_injective (by simp) p
    let Ψ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞)
      (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) e
    have hchain := mfderiv_comp p (Ψ.mdifferentiable (by simp) p.val)
      (hinc.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) J (Subtype.val : N → M × ℝ) p =
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) J id p.val).comp
        (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
          (I.prod 𝓘(ℝ, ℝ)) (Subtype.val : N → M × ℝ) p) at hchain
    rw [hchain]
    exact congrArg (mfderiv (I.prod 𝓘(ℝ, ℝ)) J id p.val) hvw
  let U : TopologicalSpace.Opens M := ⟨interior {x | f x = 1}, isOpen_interior⟩
  let V : TopologicalSpace.Opens N :=
    ⟨{p | p.val.1 ∈ U ∧ 0 < p.val.2},
      (U.isOpen.preimage continuous_subtype_val.fst).inter
        (isOpen_lt continuous_const continuous_subtype_val.snd)⟩
  have hKsub : K ⊆ U := subset_interior_iff_mem_nhdsSet.mpr hone
  have honeU (x : U) : f x.val = 1 := interior_subset (s := {x : M | f x = 1}) x.property
  let c := Real.sqrt (1 - a)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (sub_pos.mpr ha.2)
  have hcsq : c ^ 2 = 1 - a := Real.sq_sqrt (sub_pos.mpr ha.2).le
  let Φ : U ≃ V := {
    toFun := fun x => ⟨⟨(x.val, c), by
      change f x.val - a - c ^ 2 = 0
      rw [honeU, hcsq, sub_self]⟩, x.property, hcpos⟩
    invFun := fun y => ⟨y.val.val.1, y.property.1⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := by
      intro y
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change c = y.val.val.2
        have hy : f y.val.val.1 - a - y.val.val.2 ^ 2 = 0 := y.val.property
        have hfone : f y.val.val.1 = 1 := interior_subset (s := {x : M | f x = 1}) y.property.1
        change Real.sqrt (1 - a) = y.val.val.2
        rw [show 1 - a = y.val.val.2 ^ 2 by rw [hfone] at hy; linarith]
        exact Real.sqrt_sq y.property.2.le }
  have hgraph : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x : U => (x.val, c)) := contMDiff_subtype_val.prodMk contMDiff_const
  have hgraphJ : ContMDiff I J ∞ (fun x : U => (x.val, c)) :=
    e.contMDiff_transContinuousLinearEquiv_right.mpr hgraph
  have hgraphN : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
      (fun x : U => (Φ x).val) := by
    apply DifferentialGeometry.Manifold.RegularLevel.contMDiff_level_factor J hFJ hrJ hgraphJ
  let D : Diffeomorph I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) U V ∞ :=
    { toEquiv := Φ
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V Φ).mp hgraphN
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U Φ.symm).mp
        (hinc.fst.comp contMDiff_subtype_val) }
  exact ⟨N, inferInstance, cs, inferInstance, inferInstance, inferInstance,
    Subtype.val, hemb, c, U, V, hKsub, D, fun _ => rfl⟩

/-- A compact part of a smooth manifold has an open neighborhood diffeomorphic
to an open subset of a compact boundaryless manifold of the same dimension. -/
theorem exists_closed_neighborhood [T2Space M] [SigmaCompactSpace M]
    {K : Set M} (hK : IsCompact K) :
    ∃ (N : Type uM) (tN : TopologicalSpace N),
      letI := tN
      ∃ cN : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) N,
        letI := cN
        T2Space N ∧ CompactSpace N ∧
        IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ N ∧
        ∃ (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N),
          K ⊆ U ∧ Nonempty (Diffeomorph I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) U V ∞) := by
  obtain ⟨N, tN, cN, hT, hC, hM, j, hj, c, U, V, hU, Φ, hΦ⟩ :=
    exists_closed_neighborhood_embedding (I := I) hK
  exact ⟨N, tN, cN, hT, hC, hM, U, V, hU, ⟨Φ⟩⟩

end RicciFlow.Topology.Manifold
