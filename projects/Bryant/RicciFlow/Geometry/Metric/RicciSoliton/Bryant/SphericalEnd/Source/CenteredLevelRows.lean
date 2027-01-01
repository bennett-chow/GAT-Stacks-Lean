/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenteredRoundLevels
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRowTransfer
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

/-! # Exact levels through the physical center on individual nearby tangent rows -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩


open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

open BryantLaw
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
local notation "J" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)

/-- A finite test of the exact compact level through a specified physical center.
The closed sphere has a single global marking and all derivatives in the test
are intrinsic derivatives of its induced physical metric. -/
def HasCenteredLevelAtScale {f : C^∞⟮I₄, M; ℝ⟯} (x : M) (α : RoundLink)
    (d : ℝ) (hd : 0 < d) (L : SmoothRiemannianMetric (𝓡 3) RoundLink) (p : ℕ) (δ : ℝ) : Prop :=
  ∃ (Ψ : PartialDiffeomorph J I₄ RoundCylinder M ∞) (h : RoundLink → ℝ)
    (hr : IsRegularSphericalLevelGraph g f Ψ (f x) h), Ψ (α,h α) = x ∧
    let G := markedGraphMetric g f Ψ hr d hd
    (∀ a (v : TangentSpace (𝓡 3) a),
      L.inner a v v ≤ 4 * G.inner a v v ∧ G.inner a v v ≤ 4 * L.inner a v v) ∧
      metricDerivNormSupOn univ p G L L < δ

variable [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯} (H : SmoothCylindricalModel g f)

include H in
/-- Every sufficiently late tangent row eventually has a regular spherical potential
level through the original marked point, with a single prescribed finite intrinsic
test against the actual round metric. The second scales and marks are unchanged. -/
theorem eventually_centered_level_rows
    {t : ℕ → Ico 0 S.endTime} {z : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {b : P.times} {q : P.flow.Slice b} {F : MetricFlow.{u} (Iic (0 : ℝ))}
    {μ : F.ConjugateHeatFlow} (V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (d : ℕ → ℕ → ℝ≥0) [hne : ∀ i n, NeZero (d i n)] (hd : ∀ i n, 0 < (d i n : ℝ))
    (hz : ∀ i, Tendsto (fun n => (d i n : ℝ)) atTop (𝓝 0))
    (hv : ∀ i, P.IsTangentFlowAlong b q (V i) (d i))
    (hlim : ∀ T : ℝ, 0 < T → Tendsto
      (fun i => modelWindowDistance (V i) (ofConjugateHeatFlowSupport μ) T) atTop (𝓝 0))
    (x : ℕ → ℕ → M) {T ε : ℕ → ℝ} {order : ℕ → ℕ} {u : ℝ}
    (A : ∀ i n, AnchoredBlowdownStage (g := g) hdom t z l (x i n) b q (d i n)
      (hd i n) u (T (i+n)) (ε (i+n)) (order (i+n)))
    (hT : Tendsto T atTop atTop) (hε : Tendsto ε atTop (𝓝 0)) (ho : Tendsto order atTop atTop)
    (hu : u < 0) (hQ : (ofConjugateHeatFlowSupport μ).HasSingletonSlice 0)
    (hfut : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous)
    (hH : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hr : IsRoundShrinkingCylinder (ofConjugateHeatFlowSupport μ)) (α : RoundLink)
    {C₀ : ℝ} (hC : 0 ≤ C₀) (hm : ∀ i n, (A i n).HasMajority hdom C₀)
    (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let L := scaleMetric (-4*u) (by linarith) roundLinkMetric
    ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      HasCenteredLevelAtScale (g := g) (f := f) (x i n) α (d i n) (hd i n) L p δ := by
  intro L
  apply eventually_rows_of_tangent_diagonals P.flow b q
    (fun _ hy => hdom ((mem_Iic.mp hy).trans_lt (P.subset b.2))) V _ hQ d hz
    (fun i => isTangentFlowAlong_iff.mp (hv i)) hlim
  intro σ hσ k hk ht
  let := fun i => hne (σ i) (k i)
  have hsum : Tendsto (fun i => σ i + k i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right (σ i) (k i)) hσ.tendsto_atTop
  obtain ⟨κ,hκ,Ψ,h,hreg,hfix,hconv⟩ :=
    AnchoredBlowdownStage.exists_centered_levels_of_round_diagonal
    (fun i => A (σ i) (k i)) (isTangentFlowAlong_iff.mpr ht) (hT.comp hsum)
    (hε.comp hsum) hk H (ho.comp hsum) hu hfut hH hr α hC
    (fun i => hm (σ i) (k i))
  obtain ⟨n,hn⟩ := hconv univ isCompact_univ p δ hδ
  have hquad := hconv.eventually_quadratic_bounds isCompact_univ (by norm_num : 0 < (1/2 : ℝ))
  obtain ⟨s,hs,hq⟩ := ((eventually_ge_atTop n).and hquad).exists
  refine ⟨κ s,Ψ s,h s,hreg s,hfix s,?_,hn s hs⟩
  intro a v
  have h := hq a (mem_univ _) v
  have hpos := metric_inner_self_nonneg L a v
  change (1-1/2) * L.inner a v v ≤ _ ∧ _ ≤ (1+1/2)*L.inner a v v at h
  constructor <;> linarith only [h.1,h.2,hpos]

end BryantBlueprint.SmoothCylindricalModel
