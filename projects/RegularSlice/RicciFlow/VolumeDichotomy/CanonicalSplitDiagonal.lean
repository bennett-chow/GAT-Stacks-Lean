/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CandidateOriginalWeakRows
import RicciFlow.VolumeDichotomy.CenteredWeakCoordinate
import RicciFlow.VolumeDichotomy.ScalarWeakDiagonal
import RicciFlow.VolumeDichotomy.LocalSectionalProduct

/-! # A split ancient closed diagonal from the original zero-AVR sequence -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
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

/-- A pole in the actual inner closed row. At every index beyond the chart
offset this is precisely the comparison image of the original model point. -/
def CandidateCanonicalLimitWitness.scalarClosedCenter
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (n : ℕ) (q : ℝ)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    (p : M) (i : ℕ) : N :=
  let d := 2 * scalarSourceDepth n q + 1
  W.scalarComparisonMap d V (i-(W.tail d).offset) p

/-- The original centered chart yields the same strict-past product on a single
closed diagonal carrying any eventually valid finite set of additional tests.
The tolerances, cutoff functions, poles, closed rows and based limit are all
constructed from the source. -/
theorem CenteredSmoothFlowChart.exists_canonical_split_diagonal
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hk : FixedModelKernelInputs hn μ)
    (hmin : HasMinimalRescaledPoleKernels hn μ) (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hdim : Module.finrank ℝ E = 4) {x : ℕ → M} {m H r R : ℝ}
    (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n)) (hH : 0 < H) (hsmall : H < m / 4)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
      (-H) H (by linarith) r R)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    {h : ℝ} (hh : 0 < h) (hband : h ≤ H / 2)
    (V : ∀ n, ClosedPoleSlabTail W.source
      (2 * scalarSourceDepth n (metricScalarAt g (x (c.seq n))) + 1) 1 zero_le_one)
    (A : ℕ → ℕ → Prop) (hA : ∀ n, ∀ᶠ i in atTop, A n i) :
    let : CompactSpace N := ⟨W.source.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
    let q := fun n => metricScalarAt g (x (c.seq n))
    let hqpos := fun n => hm.trans_le (hfloor (c.seq n))
    let hs : ∀ n, h ≤ q n / 2 := fun n => by dsimp [q]; linarith [hfloor (c.seq n)]
    ∃ i : ℕ → ℕ, (∀ᶠ n in atTop, n ≤ i n ∧ (W.tail (2*scalarSourceDepth n (q n)+1)).offset ≤ i n
      ∧ A n (i n)) ∧ ∃ X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
        (fun n => closedPoleHeatPair hh.le n ((V n).scalarRecanonicalMetric (i n) (hqpos n))
          ((V n).scalarRecanonicalRicciFlowOn (n := n) (i n) (hqpos n) (hs n) le_rfl)
          (W.scalarClosedCenter n (q n) (V n) (x (c.seq n)) (i n))),
        Nonempty (InteriorGaussianSplit X.strictPast) := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let q := fun n => metricScalarAt g (x (c.seq n))
  let hpos := fun n => hm.trans_le (hfloor (c.seq n))
  have hs (n : ℕ) : h ≤ q n / 2 := by dsimp [q]; linarith [hfloor (c.seq n)]
  let p := fun n => W.scalarClosedCenter n (q n) (V n) (x (c.seq n))
  let off := fun n => (W.tail (2*scalarSourceDepth n (q n)+1)).offset
  apply exists_split_closed_diagonal_of_fixed_tolerance W.source hline hh q hpos hs V p
    (fun n i => off n ≤ i ∧ A n i) (fun n => (eventually_ge_atTop (off n)).and (hA n))
  intro _ δ hδ hδ1
  let l := splittingStart h δ 1
  let u := splittingEnd h δ 1
  have hord : l < u ∧ u < h := splitting_time_order hδ hδ1 zero_lt_one
  let β := δ/(2*(u-l))
  have hden : 0 < 2*(u-l) := by linarith [hord.1]
  have hβ : 0 < β := div_pos hδ hden
  have hbudget : 2*β*(u-l) ≤ δ := by
    dsimp only [β]
    rw [show 2*(δ/(2*(u-l)))*(u-l) = (δ/(2*(u-l)))*(2*(u-l)) by ring,
      div_mul_cancel₀ _ hden.ne']
  obtain ⟨χ,_,hcoord⟩ := c.exists_compact_model_weak_coordinate hn hdim μ hk hm hfloor hH
    hsmall hf hq ⟨hh.le,hband⟩ hord.1.le hord.2 hβ
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (-l)
  filter_upwards [hcoord,eventually_ge_atTop N₀] with n hco hn₀
  obtain ⟨L,_,C,hC,hv,hsupp,hmom⟩ := hco
  have hwin : Icc l u ⊆ Ioo (-((n:ℝ)+1)) h := fun t ht =>
    ⟨by linarith [show (N₀ : ℝ) ≤ n by exact_mod_cast hn₀,ht.1],ht.2.trans_lt hord.2⟩
  exact W.scalar_inner_fixed_tolerance_weaklySplit hLu μ hk.probability hmin hdim n (hpos n)
    (hs n) hh hδ hδ1 (V n) (x (c.seq n))
    (cutoffCenteredCoordinate hn (q n) (x (c.seq n)) χ L) hC hv hsupp hwin hβ hbudget hmom

end RicciFlow.VolumeDichotomy
