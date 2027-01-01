/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalSplitDiagonal

/-! # The original escaping sequence produces an ancient metric-flow product -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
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

/-- The actual based closed pairs of our diagonal use the original source,
outer scalar values, inner indices, and images of the original centers. -/
def CandidateCanonicalLimitWitness.scalarClosedPair
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) (z : M) {q h : ℝ} (hq : 0 < q) (hh : 0 ≤ h) (hs : h ≤ q / 2) :
    MetricFlowPair.{u} (closedPoleSlab n h hh).carrier := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  let V := scalarDiagonalTail W.source n q
  exact closedPoleHeatPair hh n (V.scalarRecanonicalMetric i hq)
    (V.scalarRecanonicalRicciFlowOn (n := n) i hq hs le_rfl) (W.scalarClosedCenter n q V z i)

/-- Appendix B, the global metric-flow splitting implication. From the
original zero-AVR sequence one obtains a local smooth nonnegative product
at its centers AND a split ancient metric-flow limit of the actual closed
source on those same outer rows. Every lower bound on inner accuracy that
eventually holds in each row is available when choosing the diagonal. -/
theorem exists_split_ancient_limit_of_zero_avr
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
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ m : ℝ, ∃ hm : 0 < m, ∃ hfloor : ∀ y, m ≤ metricScalarAt g y,
    ∃ H r R : ℝ, ∃ hH : 0 < H, ∃ hscale : H < m / 4, 0 < r ∧ 0 < R ∧
    ∃ (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
      x (-H) H (by linarith) r R) (L : CenteredPotentialLine hn c),
      HasNonnegativeThreeFactorPatch hn c L ∧
      ∀ h : ℝ, ∀ hh : 0 < h, ∀ hdepth : h ≤ H / 2,
        ∀ A : ℕ → ℕ → Prop, (∀ n, ∀ᶠ j in atTop, A n j) →
        let q := fun n => metricScalarAt g (x (c.seq n))
        ∃ j : ℕ → ℕ, (∀ᶠ n in atTop, n ≤ j n ∧
          (W.tail (2 * scalarSourceDepth n (q n) + 1)).offset ≤ j n ∧ A n (j n)) ∧
          ∃ X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
            (fun n => W.scalarClosedPair n (j n) (x (c.seq n))
              (hm.trans_le (hfloor (x (c.seq n)))) hh.le (by linarith [hfloor (x (c.seq n))])),
            Nonempty (InteriorGaussianSplit X.strictPast) := by
  obtain ⟨m,hm,hfloor,H,r,R,hH,hd,hr,hR,c,L,hpatch⟩ :=
    exists_nonnegativeThreeFactorPatch_of_zero_avr hn hdim hzero κ hcompare hreg hexclude
      hvol x hf hq
  refine ⟨m,hm,hfloor,H,r,R,hH,hd,hr,hR,c,L,hpatch,?_⟩
  intro h hh hdepth A hA
  have hprob : ∀ y t, IsProbabilityMeasure (κ y t) := fun _ _ => inferInstance
  have hmeas := kernelDefectTimeMeasurability_of_kernel hn (fun y t => κ y t) κ
    (fun _ _ _ => rfl)
  have hk := fixedModelKernelInputs_of_positiveSourceComparison hn (fun y t => κ y t)
    hprob hcompare hmeas
  exact c.exists_canonical_split_diagonal W hLu _ hk hmin hline hdim hm (fun n => hfloor (x n))
    hH hd hf hq hh hdepth (fun n => scalarDiagonalTail W.source n _) A hA

end RicciFlow.VolumeDichotomy

