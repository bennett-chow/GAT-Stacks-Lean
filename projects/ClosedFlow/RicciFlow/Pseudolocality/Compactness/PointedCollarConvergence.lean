/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedSliceConvergence
import RicciFlow.Geometry.Compactness.Pointed.FlowMaps
import RicciFlow.Geometry.Compactness.Pointed.CommonSource

/-!
# Closed pointed convergence in the collar interface

The actual sequence, subsequence, maps and limiting flow are retained.
The derivative reference metric is the fixed terminal limit metric.
This is geometric convergence support; it does not assert a kernel moment,
kernel tightness or preservation of mass in a density limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace RicciFlow.Pseudolocality.Compactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

private theorem fixedReference_derivNormSupOn_eq_of_open_pullback
    {Y : PointedFlowSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (Φ : PointedCGHMaps Y P f) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M) (i : ℕ) (t : ℝ)
    (U : Opens P.M) (hUsrc : (U : Set P.M) ⊆ Φ.source i)
    (A : SmoothRiemannianMetric I U) (K : Set P.M) (hKU : K ⊆ U) (p : ℕ)
    (hA : ∀ (x : U) (v w : TangentSpace I x),
      A.inner x v w = ((Y.term (f i)).S.family.metric t).inner (Φ.map i x)
        (mfderiv I I (Φ.map i) x v) (mfderiv I I (Φ.map i) x w)) :
    (Φ.fixedReferenceMetricData R G i).derivNormSupOn K p t =
      metricDerivNormSupOn (Subtype.val ⁻¹' K) p A
        ((G t).restrictOpen U) (R.restrictOpen U) := by
  let V := sourceOpen Φ i
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let D := Φ.fixedReferenceMetricData R G i
  let B : SmoothRiemannianMetric I V := D.pullbackMetric t
  have hB : B.restrictOpenOfSubset hUsrc = A := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    have hpull := D.pullback_inner t (⟨y, hUsrc y.property⟩ : V) v w
    have hval : MDifferentiableAt I I (fun z : V => (z : P.M))
        (⟨y, hUsrc y.property⟩ : V) :=
      ((contMDiff_subtype_val (I := I) (U := V) (n := ∞)).contMDiffAt).mdifferentiableAt
        (by simp)
    have hPhi : MDifferentiableAt I I (Φ.map i) (y : P.M) :=
      (Φ.partialDiffeomorph i).mdifferentiableAt (by simp) (hUsrc y.property)
    have hd (z : TangentSpace I y) :
        mfderiv I I (fun q : V => Φ.map i (q : P.M))
          (⟨y, hUsrc y.property⟩ : V) z = mfderiv I I (Φ.map i) (y : P.M) z :=
      (mfderiv_comp_apply (⟨y, hUsrc y.property⟩ : V) hPhi hval z).trans
        (congrArg (mfderiv I I (Φ.map i) (y : P.M))
          (mfderiv_subtype_val_apply (I := I) V (⟨y, hUsrc y.property⟩ : V) z))
    exact hpull.trans ((congrArg₂
      (fun v' w' => ((Y.term (f i)).S.family.metric t).inner (Φ.map i (y : P.M)) v' w')
      (hd v) (hd w)).trans (hA y v w).symm)
  have hG : ((G t).restrictOpen V).restrictOpenOfSubset hUsrc = (G t).restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rfl
  have hR : (R.restrictOpen V).restrictOpenOfSubset hUsrc = R.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rfl
  have hpt (y : U) (a : ℕ) :
      metricDerivNorm a B ((G t).restrictOpen V) (R.restrictOpen V)
          (⟨y, hUsrc y.property⟩ : V) =
        metricDerivNorm a A ((G t).restrictOpen U) (R.restrictOpen U) y := by
    have h := metricDerivNorm_flat hUsrc B ((G t).restrictOpen V) (R.restrictOpen V) a y
    rw [hB, hG, hR] at h
    exact h.symm
  change metricDerivNormSupOn (Subtype.val ⁻¹' K : Set V) p
    B ((G t).restrictOpen V) (R.restrictOpen V) = _
  unfold metricDerivNormSupOn
  congr 1
  ext r
  constructor
  · rintro ⟨a, ha, y, hy, hr⟩
    let z : U := ⟨y, hKU hy⟩
    exact ⟨a, ha, z, hy, (hpt z a).symm.trans hr⟩
  · rintro ⟨a, ha, y, hy, hr⟩
    exact ⟨a, ha, (⟨y, hUsrc y.property⟩ : V), hy, (hpt y a).trans hr⟩

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}

namespace ClosedPointedFlowLimit

/-- The original pointed maps equipped with the original closed Ricci flows.
No metric is extended and no new subsequence is selected. -/
def collarMaps (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith)))) :
    PointedCGHMaps
      (X.withFlow (fun i => ({ base.metric := g i } :
        SolutionOn (I := I) (M := (X.obj i).M)
          (RealTimeInterval.closed (-T) 0 (by linarith)))) hg)
      L.space L.subseq :=
  L.maps.withFlow _ hg

/-- Closed-window convergence through the given pointed maps supplies the
collar convergence contract with the fixed reference `L.space.metric` and
the actual limiting flow `L.flow`. Only the original solutions are supplied;
kernel estimates and endpoint extension assumptions are not needed here. -/
theorem sourceSpacetimeConvergence (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith)))) :
    SourceSpacetimeConvergenceData (L.collarMaps hg)
      ((L.collarMaps hg).fixedReferenceMetricData L.space.metric L.flow) := by
  let Φ := L.collarMaps hg
  refine ⟨?_⟩
  intro K hK p a b hwin ε hε
  obtain ⟨k, hKU⟩ := L.exists_domain_containing_compact hK
  have hKv : IsCompact ((Subtype.val : L.domain k → L.space.M) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKU)
  obtain ⟨N, hN⟩ := L.localMetric_converges k _ hKv p hε
  refine ⟨max N (L.tail k), fun i hi => ?_⟩
  have hiN : N ≤ i := (le_max_left _ _).trans hi
  have hitail : L.tail k ≤ i := (le_max_right _ _).trans hi
  have hU : (L.domain k : Set L.space.M) ⊆ Φ.source i := L.in_source k i hitail
  refine ⟨hKU.trans hU, fun t ht => ?_⟩
  rw [fixedReference_derivNormSupOn_eq_of_open_pullback Φ L.space.metric L.flow i t
    (L.domain k) hU (L.localMetric k i t) K hKU p ?_]
  · exact hN i hiN t (hwin ht)
  · intro x v w
    rw [L.localMetric_eq_pullback k i hitail t, localPullMetric_inner]
    have heq : L.localMap k i hitail = fun y : L.domain k => L.maps.map i y.val := by
      funext y
      exact L.localMap_eq k i hitail y
    rw [heq]
    have hval : MDifferentiableAt I I (Subtype.val : L.domain k → L.space.M) x :=
      (contMDiff_subtype_val (I := I) (U := L.domain k) (n := ∞)).mdifferentiable (by simp) x
    have hmap : MDifferentiableAt I I (L.maps.map i) x.val :=
      (L.maps.partialDiffeomorph i).mdifferentiableAt (by simp) (hU x.property)
    have hd (z : TangentSpace I x) :
        mfderiv I I (fun y : L.domain k => L.maps.map i y.val) x z =
          mfderiv I I (L.maps.map i) x.val z :=
      (mfderiv_comp_apply x hmap hval z).trans
        (congrArg (mfderiv I I (L.maps.map i) x.val)
          (mfderiv_subtype_val_apply (I := I) (L.domain k) x z))
    rw [hd v, hd w]
    rfl

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
