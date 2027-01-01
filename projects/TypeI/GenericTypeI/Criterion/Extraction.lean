module

public import GenericTypeI.Criterion.Transport
public import GenericTypeI.Criterion.Part1
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The eternal-limit extraction on an arbitrary manifold

This file restates the extraction of the eternal limit of the rescaled flows on an **arbitrary**
three-manifold `N` (not on the model space `E3`): the limit manifold is produced by
Shi + Hamilton compactness + Perelman noncollapsing, its ancient part is a `κ`-solution, and
Brendle's classification then identifies it with the Bryant steady soliton flow through an
isometry `Φ : E3 ≃ₘ N`.  The comparison witnesses are transported across `Φ` by
`MetricComparisonOn.transport_isometry`.

The compact-limit exclusion (`no_compact_eternal_ancientKappa`) is applied to `N` to derive
noncompactness, and the shrinking-cylinder exclusion (`no_cylindrical_eternal_limit`) rules out
the cylinder alternative of Brendle's theorem.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Criterion (E3 I3)

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

universe u

/-- The pointed flow data of an ancient solution on an arbitrary manifold. -/
def limitFlowDataOn {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N]
    (G : ℝ → SmoothRiemannianMetric I3 N) (p₀ : N)
    (hG : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I3) (M := N) ancientTimeInterval)) :
    PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval where
  M := N
  basepoint := p₀
  S := { base.metric := G }
  isSolution := hG

/-- The data produced by the eternal-limit extraction on an arbitrary limit manifold `N`. -/
structure EternalLimit {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric I3 M) (Tj : ℕ → ℝ) (p : ℕ → M) (t Q A : ℕ → ℝ)
    (hpp : PointPickingData g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j) where
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  /-- The limit manifold. -/
  N : Type u
  [topology : TopologicalSpace N]
  [charted : ChartedSpace E3 N]
  [smooth : IsManifold I3 ∞ N]
  [sigmaCompact : SigmaCompactSpace N]
  [t2 : T2Space N]
  [connected : ConnectedSpace N]
  metric : ℝ → SmoothRiemannianMetric I3 N
  basepoint : N
  eternal : IsSolutionOn ({ base.metric := metric } :
    SolutionOn (I := I3) (M := N) allTimeInterval)
  solution : IsSolutionOn ({ base.metric := metric } :
    SolutionOn (I := I3) (M := N) ancientTimeInterval)
  maps : ℕ → PartialDiffeomorph I3 I3 N M ∞
  kappa : ∃ κ : ℝ, IsAncientKappaSolution (I := I3) κ
    (limitFlowDataOn metric basepoint solution)
  complete : ∀ t : ℝ, RiemannianMetricComplete (I := I3) (metric t)
  curvature_bound : ∀ s : ℝ, ∀ x : N,
    Real.sqrt (Tensor0SBundle.normSq0S (metric s) x 4 (metricRm04At (metric s) x)) ≤ 1
  base_mem : ∀ j, basepoint ∈ (maps j).source
  base_eq : ∀ j, maps j basepoint = p (subseq j)
  exhausts : ExhaustsByOpen (fun j => (maps j).source)
  compares : ∀ (K : Set N), IsCompact K → ∀ eps : ℝ, 0 < eps → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
    ∀ᶠ j in atTop, K ⊆ (maps j).source ∧
      Nonempty (MetricComparisonOn metric
        (fun s => scaleMetric (Q (subseq j)) (hQ (subseq j))
          (maximalFlowMetric g0 (t (subseq j) + s / Q (subseq j))))
        (maps j) K (Icc (-eps) 0) k η)

/-- **The extraction hypothesis** (Shi + Hamilton + Perelman) on an arbitrary limit manifold.

This is the only unproved input of `thmCriterionPart1_of_eternalExtraction`.  Each field of
`EternalLimit` has a named producer in `DGprod` (or is a direct consequence of one):

* the pointed limit `N`, its completeness and connectedness, and the ancient solution
  `solution` with its comparison data: `exists_ancient_pointed_flow_limit_of_local_solutions`
  (`DGprod/.../Compactness/Limits/AncientPointedFlowLimit.lean:331`), applied to the rescaled
  flows `Q j • g(t j + s/Q j)` (which are `parabolicSolution` of the maximal flow,
  `DGprod/.../Scaling/Parabolic.lean:196`) with the `eq:pick` curvature bound, after passing to a
  subsequence;
* the eternal extension `eternal`: the rescaled flows exist up to `A j → ∞`, so the same
  Hamilton compactness argument applies on every bounded time interval (the `eq:pick` bound
  `A j / (A j - s) ≤ 2` for `s ≤ A j / 2` gives local curvature bounds); this is the reason the
  limit is eternal and satisfies `curvature_bound` for all `s`;
* `kappa`: the limit's nonnegative curvature operator comes from Hamilton–Ivey pinching
  (`DGprod/.../DimensionThree/HamiltonIvey/`) passed to the limit along the convergence
  (`curvatureOperator_nonnegative_of_canonical_metricCGConvergence`), the derivative bounds
  `hjets` from Shi's estimates, the noncollapsing from
  Perelman's finite-time noncollapsing (`strongScalarNoLocalCollapsing_three` /
  `spatialNoLocalCollapsing_three`,
  `DGprod/.../Perelman/CanonicalNeighborhood/ScalarNoncollapse.lean:737,763`) transferred to the
  parabolic rescaling (`parabolic_noncollapse_all_scales`,
  `DGprod/.../Perelman/Noncollapsing/AllScales.lean:70`), the scalar bound from
  `curvature_bound`, and non-flatness from the normalisation `|Rm|(p∞,0) = 1`;
* `compares`: the `MetricComparisonOn` tower extracted from the smooth convergence of the
  rescaled flows given by the same Hamilton compactness theorem;
* `base_mem`, `base_eq`, `exhausts`: the basepoint and exhaustion data of the convergence maps;
  `subseq`, `strictMono`: the diagonal subsequence.

The packet's acceptance standard allows this single bridge to be isolated (as a theorem
hypothesis, not an axiom) once every exclusion is proved.  That is the state of this file: the
forward direction (`HasBryantBlowUp → HasTypeIISingularity`, in `Criterion/Part1.lean`) is
unconditional, the compact-limit and shrinking-cylinder exclusions and the transport are
unconditional, and the converse is reduced to `eternalExtraction`, which is **not proved here**.
Consequently `thmCriterionPart1_of_eternalExtraction` is a conditional theorem, not the
unconditional statement of Theorem `thm:criterion`(1). -/
def eternalExtraction : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [Nonempty M]
    (g0 : SmoothRiemannianMetric I3 M), HasTypeIISingularity g0 →
      ∀ (Tj : ℕ → ℝ) (p : ℕ → M) (t Q A : ℕ → ℝ) (hpp : PointPickingData g0 Tj p t Q A)
        (hQ : ∀ j, 0 < Q j), Nonempty (EternalLimit g0 Tj p t Q A hpp hQ)


attribute [local instance] EternalLimit.topology EternalLimit.charted EternalLimit.smooth
  EternalLimit.sigmaCompact EternalLimit.t2 EternalLimit.connected
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- **Compact-limit exclusion on the limit manifold** (`paper/generic-type-i.tex`, lines
400-402): the eternal limit cannot live on a compact manifold. -/
theorem EternalLimit.not_compactSpace
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M]
    {g0 : SmoothRiemannianMetric I3 M} {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    {hpp : PointPickingData g0 Tj p t Q A} {hQ : ∀ j, 0 < Q j}
    (E : EternalLimit g0 Tj p t Q A hpp hQ) :
    PointedFlowNoncompactAt (limitFlowDataOn E.metric E.basepoint E.solution) := by
  intro hcompact
  exact no_compact_eternal_ancientKappa (N := E.N) (hcomp := hcompact) (charted := E.charted)
    (smooth := E.smooth) (_sigmaCompact := E.sigmaCompact) (t2 := E.t2)
    (ne := ⟨E.basepoint⟩) E.metric E.basepoint E.eternal E.kappa

/-- **Brendle's classification applied to the extracted limit** (`paper/generic-type-i.tex`,
lines 402-406): the limit is isometric to the Bryant steady soliton flow on `E3`.  The
shrinking-cylinder alternative is excluded by `no_cylindrical_eternal_limit`. -/
theorem EternalLimit.bryant_isometry
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M]
    {g0 : SmoothRiemannianMetric I3 M} {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    {hpp : PointPickingData g0 Tj p t Q A} {hQ : ∀ j, 0 < Q j}
    (E : EternalLimit g0 Tj p t Q A hpp hQ) :
    ∃ (h : SmoothRiemannianMetric I3 E3) (f : C^∞⟮I3, E3; ℝ⟯) (hB : IsBryantSoliton h f)
      (Φ : E3 ≃ₘ⟮I3, I3⟯ E.N),
      ∀ s : ℝ, s ≤ 0 → Diffeomorph.pullbackMetric (E.metric s) Φ = steadyFlow h f hB.1 s := by
  let F := limitFlowDataOn E.metric E.basepoint E.solution
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rcases GenericTypeI.Blackbox.brendle_thm13 F hdim E.not_compactSpace E.kappa with h | h
  · exact absurd h (no_cylindrical_eternal_limit F E.metric E.eternal
      (fun _ _ => rfl) E.complete E.curvature_bound)
  · rcases h with ⟨h, f, hB, Φ, hΦ⟩
    refine ⟨h, f, hB, Φ, fun s hs => ?_⟩
    have hmem : s ∈ ancientTimeInterval.carrier := by
      rw [ancientTimeInterval_carrier]
      exact Set.mem_Iic.mpr hs
    have h1 := hΦ s hmem
    rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric] at h1
    exact h1


/-- Version of `MetricComparisonOn.congr_reference'` for reference metrics on an arbitrary
limit manifold `N`. -/
theorem MetricComparisonOn.congr_referenceOn
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M] [T2Space M]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N] [T2Space N]
    [SigmaCompactSpace N]
    {h h' : ℝ → SmoothRiemannianMetric I3 N}
    {g : ℝ → SmoothRiemannianMetric I3 M} {F : N → M}
    {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps) (heq : EqOn h' h times) :
    Nonempty (MetricComparisonOn h' g F U times order eps) := by
  let jet : ℕ → ℝ → Tensor0SField (I := I3) (M := N) ∞ 2 := fun b s =>
    match b with
    | 0 => C.pullback s - metricTensorField (h' s)
    | b + 1 => C.jet (b + 1) s
  have hj : ∀ b s, s ∈ times → jet b s = C.jet b s := by
    intro b s hs
    cases b with
    | zero =>
      apply DFunLike.ext
      intro y
      apply DFunLike.ext
      intro v
      change C.pullback s y v - metricTensorField (h' s) y v = C.jet 0 s y v
      rw [metricTensorField_apply, heq hs, C.jet_zero]
    | succ b => rfl
  refine ⟨{ pullback := C.pullback
            pullback_eq := C.pullback_eq
            jet := jet
            jet_zero := ?_
            jet_succ := ?_
            equivalence := ?_
            close := ?_ }⟩
  · intro s y v
    change C.pullback s y v - metricTensorField (h' s) y v = _
    rw [metricTensorField_apply]
  · intro b s hs y hy v
    rw [hj (b + 1) s hs, C.jet_succ b s hs y hy v]
    exact derivWithin_congr
      (fun a ha => congrArg (fun t => (t y) v) (hj b a ha).symm)
      (congrArg (fun t => (t y) v) (hj b s hs).symm)
  · intro s hs y hy v
    rw [heq hs]
    exact C.equivalence s hs y hy v
  · intro a b hab s hs y hy
    rw [hj b s hs, heq hs]
    exact C.close a b hab s hs y hy

/-- **Transfer step** for a limit on an arbitrary manifold `N`: smooth convergence of the
rescaled flows to a limit `G` isometric to a Bryant steady flow yields `BryantLimitAlong`. -/
theorem bryantLimitAlong_of_limitN
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M]
    {g0 : SmoothRiemannianMetric I3 M} {p : ℕ → M} {t Q : ℕ → ℝ} {hQ : ∀ j, 0 < Q j}
    {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {G : ℝ → SmoothRiemannianMetric I3 N} {p₀ : N}
    {φ : ℕ → PartialDiffeomorph I3 I3 N M ∞}
    (hpφ : ∀ j, p₀ ∈ (φ j).source ∧ φ j p₀ = p j)
    (hexh : ExhaustsByOpen (fun j => (φ j).source))
    (hcmp : ∀ (K : Set N), IsCompact K → ∀ A : ℝ, 0 < A → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ j in atTop, K ⊆ (φ j).source ∧
        Nonempty (MetricComparisonOn G
          (fun s => scaleMetric (Q j) (hQ j) (maximalFlowMetric g0 (t j + s / Q j)))
          (φ j) K (Icc (-A) 0) k η))
    (hiso : ∃ (h : SmoothRiemannianMetric I3 E3) (f : C^∞⟮I3, E3; ℝ⟯) (hB : IsBryantSoliton h f)
      (Φ : E3 ≃ₘ⟮I3, I3⟯ N),
      ∀ s : ℝ, s ≤ 0 → Diffeomorph.pullbackMetric (G s) Φ = steadyFlow h f hB.1 s) :
    BryantLimitAlong g0 p t Q hQ := by
  obtain ⟨h, f, hB, Φ, hΦ⟩ := hiso
  let G' : ℝ → SmoothRiemannianMetric I3 N := fun s =>
    if s ≤ 0 then G s else Diffeomorph.pullbackMetric (steadyFlow h f hB.1 s) Φ.symm
  have hG' : ∀ s, s ≤ 0 → G' s = G s := by
    intro s hs
    simp only [G', ite_eq_left hs]
  have hG'pos : ∀ s, ¬ s ≤ 0 →
      G' s = Diffeomorph.pullbackMetric (steadyFlow h f hB.1 s) Φ.symm := by
    intro s hs
    simp only [G', ite_eq_right hs]
  have hcomp : ∀ s, Diffeomorph.pullbackMetric
      (Diffeomorph.pullbackMetric (steadyFlow h f hB.1 s) Φ.symm) Φ =
      steadyFlow h f hB.1 s := by
    intro s
    rw [Diffeomorph.pullbackMetric_trans, Diffeomorph.self_trans_symm,
      Diffeomorph.pullbackMetric_refl]
  have hh : ∀ s, Diffeomorph.pullbackMetric (G' s) Φ = steadyFlow h f hB.1 s := by
    intro s
    by_cases hs : s ≤ 0
    · rw [hG' s hs, hΦ s hs]
    · rw [hG'pos s hs, hcomp s]
  have hco : ∀ j : ℕ,
      ((Φ.toPartialDiffeomorph.trans (φ j) :
        PartialDiffeomorph I3 I3 E3 M ∞) : E3 → M) = fun y => φ j (Φ y) := by
    intro j
    funext y
    rw [PartialDiffeomorph.trans_apply, diffeo_toPartialDiffeomorph_apply_general]
  have hsource : ∀ j : ℕ,
      (Φ.toPartialDiffeomorph.trans (φ j)).source = Φ ⁻¹' (φ j).source := by
    intro j
    ext z
    simp [PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph]
  have hexh' : ExhaustsByOpen (fun j => (Φ.toPartialDiffeomorph.trans (φ j)).source) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hsource j]
      exact (φ j).open_source.preimage Φ.continuous
    · intro j
      rw [hsource j, hsource (j + 1)]
      exact Set.preimage_mono (hexh.mono_step j)
    · intro K hK
      obtain ⟨j0, hj0⟩ := hexh.subset (Φ '' K) (hK.image Φ.continuous)
      exact ⟨j0, fun j hj x hx => by
        rw [hsource j, Set.mem_preimage]
        exact hj0 j hj ⟨x, hx, rfl⟩⟩
  refine ⟨h, f, hB, Φ.symm p₀, fun j => Φ.toPartialDiffeomorph.trans (φ j), ?_, hexh', ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · rw [hsource j, Set.mem_preimage, Φ.apply_symm_apply]
      exact (hpφ j).1
    · change (Φ.toPartialDiffeomorph.trans (φ j)) (Φ.symm p₀) = p j
      rw [PartialDiffeomorph.trans_apply]
      change φ j (Φ (Φ.symm p₀)) = p j
      rw [Φ.apply_symm_apply]
      exact (hpφ j).2
  · intro K hK A hA k η hη
    have hK' : IsCompact (Φ '' K) := hK.image Φ.continuous
    filter_upwards [hcmp (Φ '' K) hK' A hA k η hη] with j hj
    obtain ⟨hsrc, ⟨C⟩⟩ := hj
    have heq : Set.EqOn G' G (Icc (-A) 0) := by
      intro s hs
      exact hG' s hs.2
    have C' : MetricComparisonOn G'
        (fun s => scaleMetric (Q j) (hQ j) (maximalFlowMetric g0 (t j + s / Q j)))
        (φ j) (Φ '' K) (Icc (-A) 0) k η :=
      Classical.choice (MetricComparisonOn.congr_referenceOn C heq)
    have htrans := MetricComparisonOn.transport_isometry (K := K) (K' := Φ '' K)
      (times := Icc (-A) 0) (k := k) (η := η) Φ hh
      (fun x hx => ⟨x, hx, rfl⟩) hsrc C'
    have hsrcK : K ⊆ (Φ.toPartialDiffeomorph.trans (φ j)).source := by
      intro x hx
      rw [hsource j, Set.mem_preimage]
      exact hsrc ⟨x, hx, rfl⟩
    refine ⟨hsrcK, ?_⟩
    apply Nonempty.intro
    rw [hco j]
    exact htrans



/-- The eternal-limit bridge (the packet's isolated hypothesis form) is **derived** from the
extraction hypothesis: `eternalExtraction` implies `eternalLimitBridge`, so the latter is not an
independent assumption. -/
theorem eternalLimitBridge_of_eternalExtraction (hEx : eternalExtraction.{u}) :
    eternalLimitBridge.{u} := by
  intro M _ _ _ _ _ _ _ g0 hII Tj p t Q A hpp hQ
  obtain ⟨E⟩ := hEx (M := M) g0 hII Tj p t Q A hpp hQ
  obtain ⟨h, f, hB, Φ, hΦ⟩ := E.bryant_isometry
  exact ⟨E.subseq, E.strictMono,
    bryantLimitAlong_of_limitN (g0 := g0) (p := p ∘ E.subseq) (t := t ∘ E.subseq)
      (Q := Q ∘ E.subseq) (hQ := fun j => hQ (E.subseq j)) (G := E.metric)
      (p₀ := E.basepoint) (φ := E.maps) (fun j => ⟨E.base_mem j, E.base_eq j⟩)
      E.exhausts E.compares ⟨h, f, hB, Φ, hΦ⟩⟩

/-- **Type II singularities produce a Bryant blow-up** from the extraction hypothesis
(`paper/generic-type-i.tex`, lines 380-406). -/
theorem hasBryantBlowUp_of_hasTypeIISingularity_extraction
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    (hEx : eternalExtraction.{u}) (g0 : SmoothRiemannianMetric I3 M)
    (hII : HasTypeIISingularity g0) : HasBryantBlowUp g0 := by
  have hfin : maximalTime g0 < ⊤ := hII.1
  have hTpos : 0 < (maximalTime g0).toReal :=
    ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  obtain ⟨Tj, hTj, hTjlim⟩ := exists_regularTimes hTpos
  obtain ⟨p, t, Q, A, ht, hQdef, hAdef, _hmax, hQnn, hQlim, hAlim, htlim, hQtlim,
    hbound⟩ :=
    typeII_point_picking (M := M) g0 hII Tj (fun j => (hTj j).1)
      (fun j => (hTj j).2) hTjlim
  have hpp : PointPickingData g0 Tj p t Q A :=
    ⟨hTj, hTjlim, ht, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (PointPickingData.eventually_scale_pos hpp)
  have hpp' : PointPickingData g0 (fun j => Tj (j + N)) (fun j => p (j + N))
      (fun j => t (j + N)) (fun j => Q (j + N)) (fun j => A (j + N)) := hpp.shift N
  have hQ' : ∀ j, 0 < Q (j + N) := fun j => hN (j + N) (by omega)
  obtain ⟨E⟩ := hEx (M := M) g0 hII _ _ _ _ _ hpp' hQ'
  obtain ⟨h, f, hB, Φ, hΦ⟩ := E.bryant_isometry
  have hlim : BryantLimitAlong g0 ((fun j => p (j + N)) ∘ E.subseq)
      ((fun j => t (j + N)) ∘ E.subseq) ((fun j => Q (j + N)) ∘ E.subseq)
      (fun j => hQ' (E.subseq j)) :=
    bryantLimitAlong_of_limitN (g0 := g0) (G := E.metric) (p₀ := E.basepoint)
      (φ := E.maps) (fun j => ⟨E.base_mem j, E.base_eq j⟩) E.exhausts E.compares
      ⟨h, f, hB, Φ, hΦ⟩
  exact hasBryantBlowUp_of_bryantLimitAlong g0
    ((fun j => Tj (j + N)) ∘ E.subseq) ((fun j => p (j + N)) ∘ E.subseq)
    ((fun j => t (j + N)) ∘ E.subseq) ((fun j => Q (j + N)) ∘ E.subseq)
    ((fun j => A (j + N)) ∘ E.subseq) (hpp'.comp E.strictMono)
    (fun j => hQ' (E.subseq j)) hfin hlim

/-- Theorem `thm:criterion`(1) from the extraction hypothesis, including the empty-manifold
case (where both sides are false). -/
theorem hasTypeIISingularity_iff_hasBryantBlowUp_extraction
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M]
    (hEx : eternalExtraction.{u}) (g0 : SmoothRiemannianMetric I3 M) :
    HasBryantBlowUp g0 ↔ HasTypeIISingularity g0 := by
  constructor
  · exact hasTypeIISingularity_of_hasBryantBlowUp g0
  · intro hII
    rcases isEmpty_or_nonempty M with hE | hN
    · exact absurd hII (not_hasTypeIISingularity_of_isEmpty hE g0)
    · exact @hasBryantBlowUp_of_hasTypeIISingularity_extraction M _ _ _ _ _ hN hEx g0 hII

end GenericTypeI
