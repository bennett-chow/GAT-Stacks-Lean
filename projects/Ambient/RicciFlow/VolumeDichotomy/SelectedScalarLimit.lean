/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ZeroAVRRegularFactor
import RicciFlow.VolumeDichotomy.OriginalCentralNormalization
import RicciFlow.VolumeDichotomy.GoodSliceNoncollapse
import RicciFlow.VolumeDichotomy.NativeLimitWorldlines

/-! # A common geometric limit for all subsequent Appendix B arguments -/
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

/-- Physical rows realizing the model, with the compact sets, entropy and center controls. -/
structure SelectedScalarRows (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (μ : M → ℝ → Measure M) (p : ℕ → M) (hp : ∀ n, 0 < metricScalarAt g (p n))
    {h : ℝ} (hh : 0 < h) (hs : ∀ n, h ≤ metricScalarAt g (p n) / 2) (R : ℝ)
    (extra : ℕ → Set M → ℕ → Prop) where
  row : ℕ → ℕ
  core : ℕ → Set M
  buffer : ℕ → Set M
  domains : CandidateCanonicalLimitWitness.ModelBufferDomains hn (h := h)
    (fun n => metricScalarAt g (p n)) hp p core buffer
  retained : ∀ᶠ n in atTop, W.retainsScalarBuffer μ n (row n) (p n) (hp n) (hs n)
    (core n) (buffer n) ∧ W.retainsScalarCurvature n (row n) (closure (buffer n)) (hp n) h ∧
      W.retainsPhysicalMetric n (row n) (closure (buffer n)) (hp n) h
  further : ∀ᶠ n in atTop, n ≤ row n ∧ extra n (closure (buffer n)) (row n)
  entropyFloor : ℝ
  nash : ∀ᶠ n in atTop, W.scalarRowNashLower n (row n) (hp n) (hs n) entropyFloor
  mass : ∀ᶠ n in atTop, 1 / 2 ≤ W.scalarCentralMass n (row n) (p n) (hp n) (hs n) R
  normalized : Tendsto (fun n => metricScalarAt (W.scalarPhysicalMetric n (row n) (hp n) 0)
    (W.scalarPhysicalMap n (row n) (metricScalarAt g (p n)) (p n))) atTop (𝓝 1)

/-- The regular geometry carried by a single pole limit, over its entire strict past. -/
structure RegularPoleGeometry {h : ℝ} (hh : 0 ≤ h) (H : ℝ≥0)
    (P : ∀ n, MetricFlowPair.{u} (closedPoleSlab n h hh).carrier) where
  limit : AncientPoleLimit hh H P
  split : InteriorGaussianSplit limit.strictPast
  intrinsic : limit.strictPast.IsIntrinsic
  cone : ∀ (φ : limit.strictPast.RegularChart) (t : ℝ), t ∈ φ.openTimes → ∀ y : φ.Carrier,
    metricAlgebraicCurvatureTensorAt (φ.metric t) y ∈ algebraicCurvatureOperatorNonnegativeCone
  regular_ae : ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ y : limit.strictPast.Slice ⟨t, ht⟩,
    limit.strictPast.HasLocalDimension ⟨⟨t, ht⟩,y⟩ 4

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

/-- A physical row selection and a regular pole geometry over precisely those rows. -/
def SelectedScalarLimit (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (μ : M → ℝ → Measure M) (p : ℕ → M) (hp : ∀ n, 0 < metricScalarAt g (p n))
    {h : ℝ} (hh : 0 < h) (hs : ∀ n, h ≤ metricScalarAt g (p n) / 2) (R : ℝ)
    (extra : ℕ → Set M → ℕ → Prop) :=
  (A : SelectedScalarRows W μ p hp hh hs R extra) ×
    RegularPoleGeometry hh.le (bamlerHn (Module.finrank ℝ E))
      (fun n => W.scalarClosedPair n (A.row n) (p n) (hp n) hh.le (hs n))

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)

abbrev row := Z.1.row
abbrev core := Z.1.core
abbrev buffer := Z.1.buffer
abbrev domains := Z.1.domains
abbrev retained := Z.1.retained
abbrev further := Z.1.further
abbrev entropyFloor := Z.1.entropyFloor
abbrev nash := Z.1.nash
abbrev mass := Z.1.mass
abbrev normalized := Z.1.normalized

abbrev limit := Z.2.limit
abbrev split := Z.2.split
abbrev intrinsic := Z.2.intrinsic
abbrev cone := Z.2.cone
abbrev regular_ae := Z.2.regular_ae
end SelectedScalarLimit

/-- The family of diagonals already proved for the original sequence allows
metric comparisons and an arbitrary collection of further tests on the same rows. -/
theorem exists_selectedScalarLimit
    (hD : ∀ test : ℕ → Set M → ℕ → Prop, (∀ n C, IsCompact C → ∀ᶠ i in atTop, test n C i) →
      W.HasRegularFactorDiagonal μ p hp hh hs R test)
    (he : ∀ n C, IsCompact C → ∀ᶠ i in atTop, extra n C i) :
    Nonempty (SelectedScalarLimit W μ p hp hh hs R extra) := by
  let test := fun n C i => W.retainsPhysicalMetric n i C (hp n) h ∧ extra n C i
  obtain ⟨j,K,U,hKU,hret,hx,b,hb,hm,hS,X,L,_,_,hint,hcone,hae⟩ :=
    hD test (fun n C hC =>
      (W.eventually_retainsPhysicalMetric n hC (hp n) hh (hs n)).and (he n C hC))
  exact ⟨⟨⟨j,K,U,hKU,(hret.and hx).mono (fun _ hi => ⟨hi.1.1,hi.1.2,hi.2.2.1⟩),
    hx.mono (fun _ hi => ⟨hi.1,hi.2.2⟩),b,hb,hm,hS⟩,⟨X,L,hint,hcone,
    hae.mono (fun _ ht hlt => (ht hlt).1)⟩⟩⟩

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)

/-- Native pole entropy at unit scale along the selected sequence. -/
theorem pole_nash : ∀ᶠ n in atTop,
    Z.entropyFloor ≤ W.scalarPoleNash n (Z.row n) (p n) (hp n) (hs n) := by
  filter_upwards [Z.nash] with n hn
  exact hn (h-1) ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],by linarith⟩ h
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],le_rfl⟩ (by linarith) _

/-- Actual noncollapse on the canonical smooth realization of any entirely
regular slice of this single limit, with a constant independent of the slice. -/
theorem spatial_noncollapse (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    {η : ℝ} (hη : ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {t : ℝ} (ht : t < h) (y : Z.limit.strictPast.Slice ⟨t, ht⟩)
    (hreg : ∀ z : Z.limit.strictPast.Slice ⟨t, ht⟩,
      Z.limit.strictPast.HasLocalDimension ⟨⟨t, ht⟩,z⟩ 4) :
    let B := goodSliceRealization Z.limit.strictPast ordConnected_Iio
      (show (Iio h).Nontrivial from
        ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
      ht 4 y hreg (Z.intrinsic _)
    ScalarBallNoncollapse B.model.metric (η / 8^4) :=
  W.good_slices_scalar_noncollapse μ hex hh _ hp hs p Z.core Z.buffer Z.domains Z.row
    Z.retained Z.pole_nash hη Z.limit ht (Z.intrinsic _) y hreg

/-- At a regular zero slice the original centers converge inside one
comparison chart. Their limit in the complete four-manifold has scalar one. -/
theorem center_at_zero (hex : ClosedFourDimensionalRegularSliceExhaustion E N) (hR : 0 < R)
    (y : Z.limit.strictPast.Slice ⟨0, hh⟩) (hreg : ∀ z : Z.limit.strictPast.Slice ⟨0, hh⟩,
      Z.limit.strictPast.HasLocalDimension ⟨⟨0, hh⟩,z⟩ 4) :
    let B := goodSliceRealization Z.limit.strictPast ordConnected_Iio
      (show (Iio h).Nontrivial from
        ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
      hh 4 y hreg (Z.intrinsic _)
    let τ : Z.limit.limit.times := ⟨0,Z.limit.allTimes.ge hh.le⟩
    let k := Z.limit.seq
    ∃ c : RegularSliceComparison B.model.metric B.model.basepoint
      (fun i => W.scalarPhysicalMetric (k i) (Z.row (k i)) (hp (k i)) 0)
      (fun i => W.scalarPhysicalMeasure (k i) (Z.row (k i)) (p (k i)) (hp (k i)) (hs (k i)) 0)
      (fun C => (Z.limit.limit.conjugate.probability τ : Measure (Z.limit.limit.flow.Slice τ)).real
        (B.identify '' C)), c.RepresentsScalarCenter
          (fun i => W.scalarPhysicalMap (k i) (Z.row (k i))
            (metricScalarAt g (p (k i))) (p (k i))) 1 :=
  W.captures_physical_centers_of_regular_zero hex hh _ hp hs p Z.row hR Z.pole_nash Z.mass
    Z.normalized Z.limit Z.intrinsic y hreg

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
