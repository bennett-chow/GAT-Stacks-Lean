/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPoleCoversRegularTimes
import RicciFlow.VolumeDichotomy.CenteredOriginalSplitDiagonal

/-! Central mass, entropy and the actual split rows for a fixed canonical chart. -/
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

/-- Select the same physical rows for a supplied scalar chart; no universal regularity input. -/
theorem CandidateCanonicalLimitWitness.centered_split_selection_of_chart_of_pole_covers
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
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ h : ℝ, ∃ hh : 0 < h, ∃ hdepth : h < H / 2, ∃ R₀ : ℝ, 0 < R₀ ∧
      let z := fun n => x (c.seq n)
      let q := fun n => metricScalarAt g (z n)
      let hs : ∀ n, h ≤ q n / 2 := fun n => by dsimp [q]; linarith [hfloor (z n)]
      ∀ A : ℕ → ℕ → Prop, (∀ᶠ n in atTop, ∀ᶠ i in atTop, A n i) →
        CenteredOriginalSplitDiagonal W z hh q (fun n => hm.trans_le (hfloor (z n))) hs R₀ A := by
  classical
  let : CompactSpace N := ⟨W.source.closed⟩
  have hprob : ∀ y t, IsProbabilityMeasure (κ y t) := fun _ _ => inferInstance
  have hmeas := kernelDefectTimeMeasurability_of_kernel hn (fun y t => κ y t) κ
    (fun _ _ _ => rfl)
  have hk := fixedModelKernelInputs_of_positiveSourceComparison hn (fun y t => κ y t)
    hprob hcompare hmeas
  have hsplit := fun (h : ℝ) (hh : 0 < h) (hdepth : h ≤ H / 2)
    (A : ℕ → ℕ → Prop) (hA : ∀ n, ∀ᶠ i in atTop, A n i) =>
    c.exists_canonical_split_diagonal W hLu _ hk hmin
    hline hdim hm (fun n => hfloor (x n)) hH hsmall hf hq hh hdepth
    (fun n => scalarDiagonalTail W.source n _) A hA
  let z := fun n => x (c.seq n)
  let q := fun n => metricScalarAt g (z n)
  let pos := fun n => hm.trans_le (hfloor (z n))
  let V := fun n => scalarDiagonalTail W.source n (q n)
  obtain ⟨h,hh,hdepth,R₀,hR₀,hcentral⟩ := W.exists_uniform_central_closedBall_mass hm
    (fun n => hfloor (x n)) hH (by linarith) c V
  have hs (n : ℕ) : h ≤ q n / 2 := by dsimp only [q]; linarith [hfloor (z n)]
  refine ⟨h,hh,hdepth,R₀,hR₀,?_⟩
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
    W.ae_regular_scalar_diagonal_of_pole_covers hcovers hh.le q pos hs j z hN X split⟩

end RicciFlow.VolumeDichotomy
