/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketSoliton
import RicciFlow.VolumeDichotomy.ClosedTangentPhysicalSolitonError
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCompactMass

/-! # Scalar positivity from the same almost-selfsimilar rows

The closed-row scalar lower bound is transferred through the literal prescribed
comparison maps. Spatial completeness of the target is not assumed. This is the
comparison engine needed before deriving growth bounds for f-W on a singular
tangent's regular part.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Every smooth metric limit on the prescribed physical comparison maps
has nonnegative scalar curvature, using the actual almost-selfsimilar rows. -/
theorem nonnegative_scalar_on_same_row_comparison
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {t : ℝ} (ht : t < 0) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (g : SmoothRiemannianMetric (𝓡 d) M) (e : ℕ → M → N)
    (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hg : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (σ i) t) (e i) (he i)) g g) (x : M) :
    0 ≤ metricScalarAt g x := by
  let S := P.subsequence σ hσ.tendsto_atTop
  have hgS : ∀ᶠ i in atTop, S.rowAlmostSelfsimilar i 0 (S.pole i) (ε (σ i)) 1 := by
    change ∀ᶠ i in atTop, P.rowAlmostSelfsimilar (σ i) 0 (P.pole (σ i)) (ε (σ i)) 1
    exact hσ.tendsto_atTop.eventually hgood
  have hscalar := ((hg {x} isCompact_singleton 2).tendstoUniformlyOn_metricScalarAt
    isCompact_singleton).tendsto_at (mem_singleton x)
  have hphysical : Tendsto (fun i => metricScalarAt (S.metric i t) (e i x)) atTop
      (𝓝 (metricScalarAt g x)) := by
    apply hscalar.congr'
    exact Eventually.of_forall fun i =>
      metricScalarAt_localPull (P.metric (σ i) t) (e i) (he i) x
  exact (S.tangent_rows_soliton_error_on_negative_band
    (hε.comp hσ.tendsto_atTop) (l := t) ht hgS).2.2
      (fun _ => t) (fun i => e i x) (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)
      (metricScalarAt g x) hphysical

/-- Scalar curvature is nonnegative on every actual original comparison
chart, using its own existing physical compact-mass comparison. -/
theorem tangent_regular_chart_scalar_nonnegative {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : V) :
    0 ≤ metricScalarAt ((K.lim.metric t).restrictOpen V) x := by
  obtain ⟨_,ho⟩ := P.original_window_compact_mass_on_prescribed_maps hb htimes σ hσ K
  obtain ⟨c,_,_,_⟩ := ho t ht V x
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have hn := P.nonnegative_scalar_on_same_row_comparison hε hgood neg c.seq c.strict
    ((K.lim.metric t).restrictOpen c.domain) c.embed c.localDiffeo c.metric ⟨x.val,c.contains⟩
  rw [CheegerGromovCompactness.metricScalarAt_restrictOpen] at hn ⊢
  exact hn

/-- The actual entropy-calibrated potential is nonnegative and bounds both
age-weighted scalar curvature and its own age-weighted gradient square.
This uses scalar positivity transferred from the same closed rows, without
spatial completeness or a substitute normalization constant. -/
theorem tangent_regular_chart_calibrated_potential_growth {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : V) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let f (y : V) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    0 ≤ f x-W ∧ (0-t)*metricScalarAt g x ≤ f x-W ∧
      (0-t)*normGradSqFun g (fun y => f y-W) x ≤ f x-W := by
  intro A hI v g f
  have hR := P.tangent_regular_chart_scalar_nonnegative hε hgood hb htimes σ hσ K V ht x
  change 0 ≤ metricScalarAt g x at hR
  have hg := normGradSqFun_nonneg g f x
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have hτ := (sub_pos.mpr neg).le
  have hn := P.tangent_regular_chart_source_entropy_normalization
    hε hgood hW hb htimes σ hσ K V ht x
  change (0-t)*(metricScalarAt g x + normGradSqFun g f x) = f x-W at hn
  obtain ⟨hf,_⟩ := P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K V ht
  change ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f at hf
  rw [normGradSqFun_sub_const g (hf.mdifferentiableAt (by simp)) W]
  have hRs := mul_nonneg hτ hR
  have hgs := mul_nonneg hτ hg
  constructor
  · nlinarith only [hn,hRs,hgs]
  constructor <;> nlinarith only [hn,hRs,hgs]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
