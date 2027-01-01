/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InnerMetricConvergence

/-! # Actual pullback identity with independently sized source and limit

The native PointedPullbackExtensions statements use one common manifold
universe. The SourceDomainMetricData proof is generic; this adapter preserves
that generality for the original source and shrinker model.
-/
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact

/-- The restricted metric is the literal original source pullback. -/
theorem sourceMetric_inner_eq_actual_pullback
    {X : PointedFlowSeq (I := I)}
    {P : PointedRiemannianManifold (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    (hsrc : SourceIsSigmaCompact Phi) (htgt : TargetIsSigmaCompact Phi)
    (i : ℕ) (t : ℝ) (x : P.M) (hx : x ∈ Phi.source i)
    (v w : TangentSpace I x) :
    (sourceMetric Phi hsrc htgt i t).inner ⟨x, hx⟩ v w =
      ((X.term (phi i)).S.base.metric t).inner (Phi.map i x)
        (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w) := by
  let : TopologicalSpace (SourceDomain Phi i) := sourceDomTop Phi i
  let : ChartedSpace H (SourceDomain Phi i) := sourceDomCharted Phi i
  let : IsManifold I ∞ (SourceDomain Phi i) := sourceDomSmooth Phi i
  let : T2Space (SourceDomain Phi i) := sourceDomT2 Phi i
  let : SigmaCompactSpace (SourceDomain Phi i) := sourceDomSigmaOf Phi i (hsrc i)
  let d := SourceDomainMetricData.ofRestrictPullback (I := I) (Φ := Phi) (k := i)
    (hsrc i) (fun _ => sourceMetricRestriction Phi P.metric i) (fun _ => P.metric)
  have hmetric : sourceMetric Phi hsrc htgt i t = d.pullbackMetric t :=
    sourceFlow_metric_eq Phi i (hsrc i) (htgt i)
      (fun _ => sourceMetricRestriction Phi P.metric i) (fun _ => P.metric) t
  have hval : MDifferentiableAt I I
      (fun y : SourceDomain Phi i => (y : P.M)) ⟨x, hx⟩ :=
    ((contMDiff_subtype_val (I := I) (U := sourceOpen Phi i)
      (n := ∞)).contMDiffAt).mdifferentiableAt (by simp)
  have hPhi : MDifferentiableAt I I (Phi.map i) x :=
    (Phi.partialDiffeomorph i).mdifferentiableAt (by simp) hx
  have hderiv (z : TangentSpace I x) :
      mfderiv I I (fun y : SourceDomain Phi i => Phi.map i (y : P.M)) ⟨x, hx⟩ z =
        mfderiv I I (Phi.map i) x z := by
    have hcomp := mfderiv_comp_apply (⟨x, hx⟩ : SourceDomain Phi i) hPhi hval z
    have hincl :
        mfderiv I I (fun y : SourceDomain Phi i => (y : P.M)) ⟨x, hx⟩ z = z :=
      mfderiv_subtype_val_apply (I := I) (sourceOpen Phi i) ⟨x, hx⟩ z
    exact hcomp.trans (congrArg (mfderiv I I (Phi.map i) x) hincl)
  rw [hmetric]
  exact (d.pullback_inner t ⟨x, hx⟩ v w).trans
    (congrArg₂ (fun v' w' => ((X.term (phi i)).S.base.metric t).inner
      (Phi.map i x) v' w') (hderiv v) (hderiv w))


/-- Every fixed compact has an eventual open neighborhood of exact source agreement. -/
theorem eventually_metric_extensions_eq_actual_pullback
    {X : PointedFlowSeq (I := I)}
    {P : PointedRiemannianManifold (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi) (htgt : TargetIsSigmaCompact Phi) :
    ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (gSeqExt Phi R bf hsrc htgt i t).inner x v w =
            ((X.term (phi i)).S.base.metric t).inner (Phi.map i x)
              (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w) := by
  intro K hK
  obtain ⟨N, hN⟩ := bf.grow_cover K hK
  filter_upwards [Filter.eventually_ge_atTop N] with i hi
  obtain ⟨W, hW, hgrow, hchi⟩ := bf.chi_one i
  refine ⟨W ∩ Phi.source i, hW.inter (Phi.source_open i),
    fun x hx => ⟨hgrow (hN i hi hx), bf.grow_subset i (hN i hi hx)⟩,
    inter_subset_right, ?_⟩
  intro t x hx v w
  have heq := gSeqExt_inner_of_mem Phi R bf hsrc htgt i t x hx.2 v w
  rw [hchi x hx.1, one_smul, sub_self, zero_smul, add_zero] at heq
  exact heq.trans (sourceMetric_inner_eq_actual_pullback Phi hsrc htgt i t x hx.2 v w)

end RicciFlow.VolumeDichotomy
