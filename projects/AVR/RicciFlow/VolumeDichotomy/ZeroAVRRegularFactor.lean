/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ActualRegularChartCone
import RicciFlow.VolumeDichotomy.GoodSplitSliceFactor
import RicciFlow.VolumeDichotomy.GaussianFactorIntrinsic

/-! # Regular curvature and complete smooth slice factors from the original sequence -/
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

/-- A single choice of physical rows realizes the regular geometry, the
original pole/center estimates, and any further fixed-compact comparisons. -/
def CandidateCanonicalLimitWitness.HasRegularFactorDiagonal
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (μ : M → ℝ → Measure M) (p : ℕ → M)
    (hp : ∀ n, 0 < metricScalarAt g (p n)) {h : ℝ} (hh : 0 < h)
    (hs : ∀ n, h ≤ metricScalarAt g (p n) / 2) (R : ℝ)
    (extra : ℕ → Set M → ℕ → Prop) : Prop :=
  let q := fun n => metricScalarAt g (p n)
  ∃ (j : ℕ → ℕ) (K U : ℕ → Set M), CandidateCanonicalLimitWitness.ModelBufferDomains hn
    (h := h) q hp p K U ∧
    (∀ᶠ n in atTop, W.retainsScalarBuffer μ n (j n) (p n) (hp n) (hs n) (K n) (U n) ∧
      W.retainsScalarCurvature n (j n) (closure (U n)) (hp n) h) ∧
    (∀ᶠ n in atTop, n ≤ j n ∧ extra n (closure (U n)) (j n)) ∧
    ∃ b : ℝ, (∀ᶠ n in atTop, W.scalarRowNashLower n (j n) (hp n) (hs n) b) ∧
      (∀ᶠ n in atTop, 1/2 ≤ W.scalarCentralMass n (j n) (p n) (hp n) (hs n) R) ∧
      Tendsto (fun n => metricScalarAt (W.scalarPhysicalMetric n (j n) (hp n) 0)
        (W.scalarPhysicalMap n (j n) (q n) (p n))) atTop (𝓝 1) ∧
      ∃ X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
        (fun n => W.scalarClosedPair n (j n) (p n) (hp n) hh.le (hs n)),
        ∃ split : InteriorGaussianSplit X.strictPast, split.factor.IsIntrinsic ∧
        (∀ t : Iio h, PathConnectedSpace (split.factor.Slice t)) ∧ X.strictPast.IsIntrinsic ∧
        (∀ (φ : X.strictPast.RegularChart) (t : ℝ), t ∈ φ.openTimes → ∀ y : φ.Carrier,
          metricAlgebraicCurvatureTensorAt (φ.metric t) y ∈
            algebraicCurvatureOperatorNonnegativeCone) ∧
        ∀ᵐ t : ℝ, ∀ ht : t < h,
          (∀ y : X.strictPast.Slice ⟨t,ht⟩, X.strictPast.HasLocalDimension ⟨⟨t,ht⟩,y⟩ 4) ∧
          ∃ R : RiemannianSliceRealization (I := 𝓡 4) (X.strictPast.Slice ⟨t,ht⟩),
            RiemannianMetricComplete R.model.metric ∧ ConnectedSpace R.model.M ∧
              HasCompleteSmoothThreeFactor R.model.metric

/-- From the escaping zero-AVR sequence, the selected actual limit has
nonnegative curvature on every regular chart, and almost every pre-pole
slice has a complete, connected, smooth three-dimensional product factor. -/
theorem exists_regular_factor_diagonal_of_zero_avr
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ m : ℝ, ∃ hm : 0 < m, ∃ hfloor : ∀ y, m ≤ metricScalarAt g y,
    ∃ H r R : ℝ, ∃ hH : 0 < H, ∃ hscale : H < m / 4, 0 < r ∧ 0 < R ∧
    ∃ (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
      x (-H) H (by linarith) r R) (L : CenteredPotentialLine hn c),
      HasNonnegativeThreeFactorPatch hn c L ∧
      ∃ h : ℝ, ∃ hh : 0 < h, ∃ hdepth : h < H / 2, ∃ R₀ : ℝ, 0 < R₀ ∧
        let z := fun n => x (c.seq n)
        let hs : ∀ n, h ≤ metricScalarAt g (z n) / 2 := fun n => by linarith [hfloor (z n)]
        ∀ extra : ℕ → Set M → ℕ → Prop, (∀ n C, IsCompact C → ∀ᶠ i in atTop, extra n C i) →
          W.HasRegularFactorDiagonal (fun y t => κ y t) z
            (fun n => hm.trans_le (hfloor (z n))) hh hs R₀ extra := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let : CompactSpace N := ⟨W.source.closed⟩
  obtain ⟨m,hm,hfloor,H,r,R,hH,hsmall,hr,hR,c,L,hpatch,h,hh,hdepth,R₀,hR₀,chooseRows⟩ :=
    exists_centered_original_split_diagonal_of_zero_avr W hdim hzero κ hcompare hreg hexclude
      hvol hLu hmin hline hcodim x hf hq
  let z := fun n => x (c.seq n)
  let q := fun n => metricScalarAt g (z n)
  let pos := fun n => hm.trans_le (hfloor (z n))
  have hs (n : ℕ) : h ≤ q n / 2 := by dsimp [q]; linarith [hfloor (z n)]
  refine ⟨m,hm,hfloor,H,r,R,hH,hsmall,hr,hR,c,L,hpatch,h,hh,hdepth,R₀,hR₀,?_⟩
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
  have hcone := W.regular_chart_cone_on_physical_limit hdim hzero κ hcompare hreg hexclude hvol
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
