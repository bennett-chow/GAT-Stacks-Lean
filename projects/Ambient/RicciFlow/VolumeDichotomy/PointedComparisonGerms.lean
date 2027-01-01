/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalSourceDomains
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Convergence
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

/-! # Actual common-map pullback coefficients and extension germs -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance flowTopology {D : RealTimeInterval} (F : PointedFlowData (I := I) D) :
    TopologicalSpace F.M := F.topology
private local instance flowCharted {D : RealTimeInterval} (F : PointedFlowData (I := I) D) :
    ChartedSpace H F.M := F.charted
private local instance flowSmooth {D : RealTimeInterval} (F : PointedFlowData (I := I) D) :
    IsManifold I ∞ F.M := F.smooth

variable {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{v, uE, uH} (I := I)} {σ : ℕ → ℕ}

/-- Ordinary coordinate coefficients of the actual comparison pullback. This
uses the source metric and the differential of the actual common map. -/
def pointedComparisonGram (Φ : PointedCGHMaps X P σ) (k : ℕ) (t : ℝ) (p : P.M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  let x := (extChartAt I p).symm y
  ((X.term (σ k)).S.base.metric t).inner (Φ.map k x)
    (mfderiv I I (Φ.map k) x (chartBasisVecFiber (I := I) p i x))
    (mfderiv I I (Φ.map k) x (chartBasisVecFiber (I := I) p j x))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem sourceMetric_inner_comparison
    (Φ : PointedCGHMaps X P σ) (hsrc : SourceIsSigmaCompact Φ)
    (htgt : TargetIsSigmaCompact Φ) (k : ℕ) (t : ℝ) (x : P.M)
    (hx : x ∈ Φ.source k) (v w : TangentSpace I x) :
    (sourceMetric Φ hsrc htgt k t).inner ⟨x, hx⟩ v w =
      ((X.term (σ k)).S.base.metric t).inner (Φ.map k x)
        (mfderiv I I (Φ.map k) x v) (mfderiv I I (Φ.map k) x w) := by
  let : TopologicalSpace (SourceDomain Φ k) := sourceDomTop Φ k
  let : ChartedSpace H (SourceDomain Φ k) := sourceDomCharted Φ k
  let : IsManifold I ∞ (SourceDomain Φ k) := sourceDomSmooth Φ k
  let : T2Space (SourceDomain Φ k) := sourceDomT2 Φ k
  let : SigmaCompactSpace (SourceDomain Φ k) := sourceDomSigmaOf Φ k (hsrc k)
  let d := SourceDomainMetricData.ofRestrictPullback (I := I) (Φ := Φ) (k := k)
    (hsrc k) (fun _ => sourceMetricRestriction Φ P.metric k) (fun _ => P.metric)
  have hmetric : sourceMetric Φ hsrc htgt k t = d.pullbackMetric t :=
    sourceFlow_metric_eq Φ k (hsrc k) (htgt k)
      (fun _ => sourceMetricRestriction Φ P.metric k) (fun _ => P.metric) t
  have hval : MDifferentiableAt I I
      (fun y : SourceDomain Φ k => (y : P.M)) ⟨x, hx⟩ :=
    ((contMDiff_subtype_val (I := I) (U := sourceOpen Φ k)
      (n := ∞)).contMDiffAt).mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt I I (Φ.map k) x :=
    (Φ.partialDiffeomorph k).mdifferentiableAt (by simp) hx
  have hderiv (z : TangentSpace I x) :
      mfderiv I I (fun y : SourceDomain Φ k => Φ.map k (y : P.M)) ⟨x, hx⟩ z =
        mfderiv I I (Φ.map k) x z := by
    have hcomp := mfderiv_comp_apply (⟨x, hx⟩ : SourceDomain Φ k) hΦ hval z
    have hincl :
        mfderiv I I (fun y : SourceDomain Φ k => (y : P.M)) ⟨x, hx⟩ z = z :=
      mfderiv_subtype_val_apply (I := I) (sourceOpen Φ k) ⟨x, hx⟩ z
    exact hcomp.trans (congrArg (mfderiv I I (Φ.map k) x) hincl)
  rw [hmetric]
  exact (d.pullback_inner t ⟨x, hx⟩ v w).trans
    (congrArg₂ (fun v' w' => ((X.term (σ k)).S.base.metric t).inner
      (Φ.map k x) v' w') (hderiv v) (hderiv w))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The auxiliary global extension has the same coefficient germ as the raw
comparison pullback wherever its cutoff equals one. This holds at all times. -/
theorem gSeqExt_comparisonGram_germ
    (Φ : PointedCGHMaps X P σ) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (k : ℕ) (t : ℝ) (p : P.M) (i j : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ (extChartAt I p).target)
    (hygrow : (extChartAt I p).symm y ∈ bf.grow k) :
    (fun z => chartGramOnE (gSeqExt Φ R bf hsrc htgt k t) p i j z) =ᶠ[𝓝 y]
      pointedComparisonGram Φ k t p i j := by
  obtain ⟨U, hU, hUg, hχ⟩ := bf.chi_one k
  have hmem : U ∩ Φ.source k ∈ 𝓝 ((extChartAt I p).symm y) :=
    (hU.inter (Φ.source_open k)).mem_nhds ⟨hUg hygrow, bf.grow_subset k hygrow⟩
  filter_upwards [(continuousAt_extChartAt_symm'' hy).preimage_mem_nhds hmem] with z hz
  change (gSeqExt Φ R bf hsrc htgt k t).inner ((extChartAt I p).symm z)
    (chartBasisVecFiber (I := I) p i ((extChartAt I p).symm z))
    (chartBasisVecFiber (I := I) p j ((extChartAt I p).symm z)) = _
  rw [gSeqExt_inner_of_mem Φ R bf hsrc htgt k t _ hz.2,
    hχ _ hz.1, one_smul, sub_self, zero_smul, add_zero]
  exact sourceMetric_inner_comparison Φ hsrc htgt k t _ hz.2 _ _

end RicciFlow.VolumeDichotomy
