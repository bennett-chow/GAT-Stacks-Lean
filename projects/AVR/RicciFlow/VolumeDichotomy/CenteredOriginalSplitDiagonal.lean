/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ZeroAVRRegularTimes
import RicciFlow.VolumeDichotomy.CanonicalCentralMass

/-! # One original noncollapsed split diagonal with positive central mass -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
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

/-- All centers and both times are allowed in the original row slab. -/
def CandidateCanonicalLimitWitness.scalarRowNashLower
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) {q h : ℝ} (hq : 0 < q) (hs : h ≤ q / 2) (b : ℝ) : Prop := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let V := scalarDiagonalTail W.source n q
  let J := Icc (-((n : ℝ) + 1)) h
  exact ∀ s ∈ J, ∀ t ∈ J, s < t → ∀ y : N,
    b ≤ pointedNashEntropy (V.scalarRecanonicalMetric i hq) (V.scalarDiagonalKernel i hq hs) s t y

/-- Mass of the physical time-zero ball about the image of the original center. -/
def CandidateCanonicalLimitWitness.scalarCentralMass
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) (z : M) {q h : ℝ} (hq : 0 < q) (hs : h ≤ q / 2) (R : ℝ) : ℝ := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let V := scalarDiagonalTail W.source n q
  let p := W.scalarClosedCenter n q V z i
  exact (timeKernel (sliceVolume (V.scalarRecanonicalMetric i hq))
    (V.scalarDiagonalKernel i hq hs) 0 h p).real
      (riemannianClosedBallOf (V.scalarRecanonicalMetric i hq 0) p R)

/-- This single diagonal retains full-slab, all-pole entropy control,
time-zero central mass, the genuine metric-flow splitting, and four-dimensional
regularity of all points at almost every time. Its inner indices also retain
arbitrary eventually valid comparison tests on the same outer sequence. -/
def CenteredOriginalSplitDiagonal
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (z : ℕ → M) {h : ℝ} (hh : 0 < h) (q : ℕ → ℝ)
    (hq : ∀ n, 0 < q n) (hs : ∀ n, h ≤ q n / 2) (R : ℝ) (A : ℕ → ℕ → Prop) : Prop :=
  ∃ inner : ℕ → ℕ,
    (∀ᶠ n in atTop, n ≤ inner n ∧
      (W.tail (2 * scalarSourceDepth n (q n) + 1)).offset ≤ inner n ∧ A n (inner n)) ∧
    ∃ b : ℝ, (∀ᶠ n in atTop, W.scalarRowNashLower n (inner n) (hq n) (hs n) b) ∧
    (∀ᶠ n in atTop, 1 / 2 ≤ W.scalarCentralMass n (inner n) (z n) (hq n) (hs n) R) ∧
    ∃ X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
      (fun n => W.scalarClosedPair n (inner n) (z n) (hq n) hh.le (hs n)),
      Nonempty (InteriorGaussianSplit X.strictPast) ∧
        ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ y : X.strictPast.Slice ⟨t,ht⟩,
          X.strictPast.HasLocalDimension ⟨⟨t,ht⟩,y⟩ 4

/-- Original-sequence version with positive central mass and a.e. regularity. -/
theorem exists_centered_original_split_diagonal_of_zero_avr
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
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ m : ℝ, ∃ hm : 0 < m, ∃ hfloor : ∀ y, m ≤ metricScalarAt g y,
    ∃ H r R : ℝ, ∃ hH : 0 < H, ∃ hscale : H < m / 4, 0 < r ∧ 0 < R ∧
    ∃ (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
      x (-H) H (by linarith) r R) (L : CenteredPotentialLine hn c),
      HasNonnegativeThreeFactorPatch hn c L ∧
      ∃ h : ℝ, ∃ hh : 0 < h, ∃ hdepth : h < H / 2, ∃ R₀ : ℝ, 0 < R₀ ∧
        let z := fun n => x (c.seq n)
        let q := fun n => metricScalarAt g (z n)
        let hs : ∀ n, h ≤ q n / 2 := fun n => by dsimp [q]; linarith [hfloor (z n)]
        ∀ A : ℕ → ℕ → Prop, (∀ᶠ n in atTop, ∀ᶠ i in atTop, A n i) →
          CenteredOriginalSplitDiagonal W z hh q (fun n => hm.trans_le (hfloor (z n)))
            hs R₀ A := by
  classical
  let : CompactSpace N := ⟨W.source.closed⟩
  obtain ⟨m,hm,hfloor,H,r,R,hH,hsmall,hr,hR,c,L,hpatch,hsplit⟩ :=
    exists_split_ancient_limit_of_zero_avr W hdim hzero κ hcompare hreg hexclude hvol hLu hmin
      hline x hf hq
  let z := fun n => x (c.seq n)
  let q := fun n => metricScalarAt g (z n)
  let pos := fun n => hm.trans_le (hfloor (z n))
  let V := fun n => scalarDiagonalTail W.source n (q n)
  obtain ⟨h,hh,hdepth,R₀,hR₀,hcentral⟩ := W.exists_uniform_central_closedBall_mass hm
    (fun n => hfloor (x n)) hH (by linarith) c V
  have hs (n : ℕ) : h ≤ q n / 2 := by dsimp only [q]; linarith [hfloor (z n)]
  refine ⟨m,hm,hfloor,H,r,R,hH,hsmall,hr,hR,c,L,hpatch,h,hh,hdepth,R₀,hR₀,?_⟩
  change ∀ A : ℕ → ℕ → Prop, (∀ᶠ n in atTop, ∀ᶠ i in atTop, A n i) →
    CenteredOriginalSplitDiagonal W z hh q pos hs R₀ A
  intro A hA
  obtain ⟨b,hb⟩ := exists_uniform_scalar_diagonal_nash_lower W.source
  let P := fun n i => A n i ∧ W.scalarRowNashLower n i (pos n) (hs n) b ∧
    1 / 2 ≤ W.scalarCentralMass n i (z n) (pos n) (hs n) R₀
  have hP : ∀ᶠ n in atTop, ∀ᶠ i in atTop, P n i := by
    filter_upwards [hA,hcentral] with n hn hc
    exact hn.and ((hb n (q n) h (pos n) (hs n) (V n)).and hc)
  let test := fun n i => (∀ᶠ j in atTop, P n j) → P n i
  have he (n : ℕ) : ∀ᶠ i in atTop, test n i := by
    by_cases hp : ∀ᶠ i in atTop, P n i
    · exact hp.mono (fun _ hi _ => hi)
    · exact Eventually.of_forall (fun _ h => (hp h).elim)
  obtain ⟨j,hj,X,⟨split⟩⟩ := hsplit h hh hdepth.le test he
  have hall := hj.and hP
  have hentropy : ∀ᶠ n in atTop, W.scalarRowNashLower n (j n) (pos n) (hs n) b :=
    hall.mono fun _ hn => (hn.1.2.2 hn.2).2.1
  have hN : ∀ᶠ n in atTop, b ≤ W.scalarPoleNash n (j n) (z n) (pos n) (hs n) := by
    filter_upwards [hentropy] with n hn
    exact hn (h-1) ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],by linarith⟩ h
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],le_rfl⟩ (by linarith) _
  exact ⟨j,hall.mono (fun _ hn => ⟨hn.1.1,hn.1.2.1,(hn.1.2.2 hn.2).1⟩),b,hentropy,
    hall.mono (fun _ hn => (hn.1.2.2 hn.2).2.2),X,⟨split⟩,
    W.ae_regular_scalar_diagonal hcodim hh.le q pos hs j z hN X split⟩

end RicciFlow.VolumeDichotomy
