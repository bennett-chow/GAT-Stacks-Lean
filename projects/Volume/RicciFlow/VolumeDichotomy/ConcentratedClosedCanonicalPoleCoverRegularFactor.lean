/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConcentratedClosedCanonicalPhysicalCone
import RicciFlow.VolumeDichotomy.ClosedCanonicalPoleCoverSelection
import RicciFlow.VolumeDichotomy.ZeroAVRRegularFactor
import RicciFlow.VolumeDichotomy.ClosedModelScalarBall
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # The selected regular factor from a fixed canonical scalar chart -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Assemble buffers and the cone on the actual fixed-chart selected physical diagonal. -/
theorem CandidateCanonicalLimitWitness.regular_factor_diagonal_of_chart_of_pole_covers_concentrated
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcovers : ClosedTerminalPoleSingularCoverStatement E N)
    {x : ℕ → M} {m H r R : ℝ} (hm : 0 < m)
    (hfloor : ∀ y, m ≤ metricScalarAt g y) (hH : 0 < H) (hsmall : H < m / 4)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
      x (-H) H (by linarith) r R)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (h17 : BamlerUnitSplitStaticStatement E N) (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
 :
    ∃ h : ℝ, ∃ hh : 0 < h, ∃ hdepth : h < H / 2, ∃ R₀ : ℝ, 0 < R₀ ∧
      let z := fun n => x (c.seq n)
      let hs : ∀ n, h ≤ metricScalarAt g (z n) / 2 := fun n => by linarith [hfloor (z n)]
      ∀ extra : ℕ → Set M → ℕ → Prop, (∀ n C, IsCompact C → ∀ᶠ i in atTop, extra n C i) →
        W.HasRegularFactorDiagonal (fun y t => κ y t) z
          (fun n => hm.trans_le (hfloor (z n))) hh hs R₀ extra := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let : CompactSpace N := ⟨W.source.closed⟩
  obtain ⟨h,hh,hdepth,R₀,hR₀,chooseRows⟩ :=
    W.centered_split_selection_of_chart_of_pole_covers hdim κ hcompare hLu hmin hline hcovers
      hm hfloor hH hsmall c hf hq
  have hvol := W.exists_uniform_scalar_ball_noncollapse
  let z := fun n => x (c.seq n)
  let q := fun n => metricScalarAt g (z n)
  let pos := fun n => hm.trans_le (hfloor (z n))
  have hs (n : ℕ) : h ≤ q n / 2 := by dsimp [q]; linarith [hfloor (z n)]
  refine ⟨h,hh,hdepth,R₀,hR₀,?_⟩
  change ∀ extra : ℕ → Set M → ℕ → Prop, (∀ n C, IsCompact C → ∀ᶠ i in atTop, extra n C i) →
    W.HasRegularFactorDiagonal (fun y t => κ y t) z pos hh hs R₀ extra
  intro extra he
  let μ := fun y t => (κ y t : Measure M)
  have hprob (y t) : IsProbabilityMeasure (μ y t) := inferInstanceAs (IsProbabilityMeasure (κ y t))
  obtain ⟨K,U,hKU,hbuf⟩ := W.exists_model_buffer_domains hLu μ hprob hmin hdim hh q pos hs z
  let A := fun n i => (W.retainsScalarBuffer μ n i (z n) (pos n) (hs n) (K n) (U n) ∧
    W.retainsScalarCurvature n i (closure (U n)) (pos n) h) ∧ extra n (closure (U n)) i
  have hA (n : ℕ) : ∀ᶠ i in atTop, A n i :=
    ((hbuf n).and (W.eventually_retainsScalarCurvature n (hKU n).2.2.1 (pos n) hh (hs n))).and
      (he n _ (hKU n).2.2.1)
  obtain ⟨j,hsel,b,hent,hcentral,X,⟨split⟩,hregtime⟩ := chooseRows A (Eventually.of_forall hA)
  have hret := hsel.mono fun _ hi => hi.2.2.1
  have hN : ∀ᶠ n in atTop, b ≤ W.scalarPoleNash n (j n) (z n) (pos n) (hs n) := by
    filter_upwards [hent] with n hn
    exact hn (h-1) ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],by linarith⟩ h
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],le_rfl⟩ (by linarith) _
  have hmodel := fixedModelKernelInputs_of_positiveSourceComparison hn μ hprob hcompare
    (kernelDefectTimeMeasurability_of_kernel hn μ κ (fun _ _ _ => rfl))
  have hcone := W.regular_chart_cone_on_physical_limit_of_closed_regularity_concentrated
    hdim hzero κ hcompare h17 hmin hexclude hvol
    hsmooth hh hm (by linarith) q (fun n => hfloor (z n)) hs z (hf.comp c.seq_strict.tendsto_atTop)
    (hq.comp c.seq_strict.tendsto_atTop) K U hKU j hret (fun t ht => by
      obtain ⟨V,hV⟩ := c.transported_second_moments_on_window hn hdim μ hmodel hm
        (fun n => hfloor (x n)) hH hsmall hf hq ⟨hh.le,hdepth.le⟩ (sub_nonneg.mpr ht.le)
      exact ⟨V,hV.mono fun n hi => hi t ⟨by linarith,ht⟩⟩) hN X
  have hintr := X.strictPast_intrinsic hh.le (fun n => W.scalarPhysicalMetric n (j n) (pos n))
    (fun n => (scalarDiagonalTail W.source n (q n)).scalarRecanonicalRicciFlowOn
      (n := n) (j n) (pos n) (hs n) le_rfl) (fun n => W.scalarPhysicalMap n (j n) (q n) (z n))
  refine ⟨j,K,U,hKU,hret,hsel.mono (fun _ hi => ⟨hi.1,hi.2.2.2⟩),b,hent,hcentral,
    W.physical_center_scalar_tendsto_one z pos hh.le U (fun n => (hKU n).2.2.2.2.1) j
      (hret.mono fun _ hi => hi.2),X,split,split.factor_intrinsic hintr,?_,hintr,hcone,?_⟩
  · intro t
    have ht : (t : ℝ) < h := t.2
    let τ : X.limit.times := ⟨t,X.allTimes.ge ht.le⟩
    obtain ⟨y⟩ := X.limit.nonempty_slice τ
    exact split.factor_pathConnected hintr t y
  filter_upwards [hregtime] with t ht
  intro hth
  let τ : X.limit.times := ⟨t,X.allTimes.ge (show t ≤ h from hth.le)⟩
  obtain ⟨y⟩ := X.limit.nonempty_slice τ
  exact ⟨ht hth,split.complete_smooth_factor_at_good_time hth y (ht hth) (hintr _)
    (fun φ htφ => hcone φ t htφ)⟩

end RicciFlow.VolumeDichotomy
