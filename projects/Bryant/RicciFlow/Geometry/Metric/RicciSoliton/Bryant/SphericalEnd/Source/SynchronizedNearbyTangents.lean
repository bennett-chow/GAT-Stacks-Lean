/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NearbyTangentSections
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EntropyFlatHeatCenterStages
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SynchronizedCompactLevel

/-! # Original entropy, metric and heat-center tests on the same nearby tangent row -/
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u


namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


private local instance (s : ℝ) : NeZero (centerLength s) :=
  ⟨NNReal.coe_ne_zero.mp (centerLength_pos s).ne'⟩

include H hB he in
/-- For every sufficiently close tangent the same original physical stages realize its
limit, the smoothly convergent spherical sections, the strict heat majority and all of
the increasingly flat entropy windows. The compact sections are defined at every
selected index, including the marks in the curvature and majority observations. -/
theorem exists_synchronized_spherical_rows
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hl : Tendsto (fun n => (l n : ℝ)) atTop atTop)
    (hc : FConvergesOnCompactIntervals (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (b : Iio (0 : ℝ)) (x : M) (V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hv : ∀ i, P.IsTangentFlowAtInfinity ⟨b, hdom b.2⟩ (e b x) (V i))
    {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
    (hlim : ∀ T : ℝ, 0 < T → Tendsto
      (fun i => modelWindowDistance (V i) (ofConjugateHeatFlowSupport μ) T) atTop (𝓝 0))
    (hQ : (ofConjugateHeatFlowSupport μ).HasSingletonSlice 0)
    (hfut : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous)
    (hH : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hr : IsRoundShrinkingCylinder (ofConjugateHeatFlowSupport μ)) (α : RoundLink)
    (T ε : ℕ → ℝ) (order : ℕ → ℕ) (K : ℕ → Set M)
    (hT : ∀ n, 0 < T n) (hε : ∀ n, ε n ∈ Ioo (0 : ℝ) 1) (hK : ∀ n, IsCompact (K n)) :
    let bb : P.times := ⟨b, hdom b.2⟩
    let C₀ := 2*Real.sqrt (64*(bamlerHn 4 : ℝ))+1
    ∀ᶠ i in atTop, ∃ (v : ℕ → ℝ) (a : ℕ → M) (c : ℝ), Tendsto v atTop atTop ∧
      P.IsTangentFlowAlong bb (e b x) (V i) (fun n => centerLength (v n)) ∧
      ∃ (L : AnchoredBlowdownStage.BufferedCompactLevelLimit H a
        (fun n => (centerLength (v n) : ℝ)) (fun n => centerLength_pos (v n)) α), L.index = id ∧
      ∃ A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (a n) bb (e b x)
        (centerLength (v n)) (centerLength_pos _) (-1) (T n) (ε n) (order n),
        (∀ n, (A n).HasMajority hdom C₀) ∧ (∀ n, (A n).TracksPhysicalCurvature H hdom (K n)) ∧
          ∀ n, S.HasMarkedFlatWindow ((A n).slab.terminal (A n).stage)
            ((A n).slab.physicalPole (A n).stage) (l (A n).index) (centerLength (v n)) n c := by
  intro bb C₀
  obtain ⟨z,hz,hrows⟩ := H.exists_heat_centered_compact_levels_of_tangents hB hdom e he b x V
    hv hlim hQ hfut hH hr α
  obtain ⟨c,hc₀⟩ := H.exists_entropy_flat_heat_center_stages hB hdom e he t p l hl hc b x
  filter_upwards [hrows] with i hi
  obtain ⟨v,hv',htan,⟨L⟩⟩ := hi
  let v' := fun n => v (L.index n)
  have hv₀ : Tendsto v' atTop atTop := hv'.comp L.increasing.tendsto_atTop
  obtain ⟨σ,hσ,hstage⟩ := hc₀ z hz v' hv₀ T ε order K hT hε hK
  choose A hmajor htrack hflat using hstage
  exact ⟨v' ∘ σ,fun n => physicalBackwardCenter e b z (v' (σ n)),c,hv₀.comp hσ.tendsto_atTop,
    htan.comp_strictMono (L.increasing.comp hσ),L.selected hσ,rfl,A,hmajor,htrack,hflat⟩

end BryantBlueprint.SmoothCylindricalModel
