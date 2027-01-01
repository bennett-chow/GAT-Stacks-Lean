/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CMZPointedSlice
import RicciFlow.VolumeDichotomy.TangentFixedRescaling
import RicciFlow.VolumeDichotomy.TangentPhysicalGoodTime

/-! Chan--Ma--Zhang's pointed-slice theorem in the original closed-source
variables. This is a named published implication, not an axiom. The source
hypothesis retains the actual native closed kernels and one all-poles,
all-times Nash bound, so rebasing never silently loses noncollapse. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open Bamler.SmoothFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The same actual closed source kernels have one common pointed Nash lower
bound at every center and every ordered pair of times of each growing slab. -/
def ClosedNoncollapsedLimitPresentation.AllPoleNashLower
    {h L₀ : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (C : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q) (L : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ s ∈ (closedPoleSlab (C.depth j) h hh).carrier,
    ∀ t ∈ (closedPoleSlab (C.depth j) h hh).carrier, s < t → ∀ x : N,
      L ≤ pointedNashEntropy (C.metric j)
        (heatKernelOverOfLocallySmooth (C.metric j) ordConnected_Icc (C.ricciFlow j).locallySmooth)
        s t x

/-- The actual interior-based tangent source family, after a strict source
subsequence. The original metric-flow kernel and prescribed pole are fixed. -/
def interiorTangentSourceFamily {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)] (κ : ℕ → ℕ) :
    Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)) :=
  fun o => standardTangentFamily (closedLimitInteriorPast Q hfull hb) z T scale (o.map κ)

/-- CMZ1.2/Corollary1.3, arXiv:2310.14007v1, for actual based rescalings of
one genuine uniformly noncollapsed closed-source limit.

Why these inputs imply the paper's source hypotheses: native journal6.22
constructs the source poles (`exists_fixedBasedPastFamily_convergence`), and
journal6.6 plus the exact distance scaling law gives actual compact-time
convergence after each fixed rescaling (`exists_fixed_parabolic_rescaled_convergence`).
The transformed source metrics are genuine ordinary closed Ricci flows
(`closed_rescaled_ricciFlowOn`). Uniqueness identifies their chosen native
heat kernels, and `closed_rescaled_kernel_nash_unit_lower` transfers the SAME
all-poles lower bound L to their unit-scale anchors. Increasing source depths
allow every fixed normalized closed slab. Thus the based rescalings are
uniformly noncollapsed F-limit flows in CMZ Definition1.1. No model-chart
sequence, smooth factor or project-specific source-center convergence is
postulated here. The target time is strictly below the pole time zero.

This source-form published implication does not claim a proved conversion
into the separately defined integer-slab `ClosedNoncollapsedLimitPresentation`
normal form for every rescaled row. -/
def CMZInteriorRescalingStatement : Prop :=
  Module.finrank ℝ E = 4 → ∀ {h : ℝ} (hh : 0 ≤ h) (L₀ L : ℝ)
    (Q : MetricFlowPair.{u} (Iic h))
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q),
    P.AllPoleNashLower L → ∀ hfull : Q.times = Iic h,
    ∀ {b : ℝ} (hb : b < h),
    ∀ z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0,by simp⟩,
    ∀ (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0)
      (hscaleNZ : ∀ n, NeZero (scale n)),
      let := hscaleNZ
      Tendsto (fun n => (scale n : ℝ)) atTop atTop →
      (closedLimitInteriorPast Q hfull hb).IsTangentFlowAlong ⟨0,by simp⟩ z T scale →
      (∃ L' : ℝ, Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N)
        (le_refl (0 : ℝ)) L' T)) →
      ∀ (κ : ℕ → ℕ), StrictMono κ →
      ∀ (C : Correspondence.{u, u}
        (fun o => (interiorTangentSourceFamily Q hfull hb z T scale κ o).flow) (Iic 0))
        (J : Set ℝ),
        ConvergesWithinOnCompacts (interiorTangentSourceFamily Q hfull hb z T scale κ) C J →
        ∀ {s : ℝ}, s < 0 → ∀ hs : ∀ o,
          s ∈ (interiorTangentSourceFamily Q hfull hb z T scale κ o).times,
        (∀ x : T.flow.Slice ⟨s,hs none⟩, T.flow.IsRegularPoint ⟨⟨s,hs none⟩,x⟩) →
        ∀ (R : ∀ n, RiemannianSliceRealization (I := 𝓡 4)
          ((interiorTangentSourceFamily Q hfull hb z T scale κ (some n)).flow.Slice
            ⟨s,hs (some n)⟩))
          (R₀ : RiemannianSliceRealization (I := 𝓡 4) (T.flow.Slice ⟨s,hs none⟩)),
          Nonempty (CMZPointedSliceComparison
            (interiorTangentSourceFamily Q hfull hb z T scale κ) hs R R₀)

end RicciFlow.VolumeDichotomy
