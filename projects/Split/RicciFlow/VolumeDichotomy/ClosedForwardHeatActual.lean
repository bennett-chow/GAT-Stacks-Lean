/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardHeatLimit
import RicciFlow.VolumeDichotomy.ClosedForwardHeatRows
import RicciFlow.VolumeDichotomy.ClosedForwardHeatWindow

/-! # Bounded forward heat solutions on the actual canonical model -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

/-- The canonical closed-source witness constructs bounded forward solutions
for every compact smooth datum on every strict pre-extinction band. The
comparison maps are the assigned maps recentered at one negative old time. -/
theorem CandidateCanonicalLimitWitness.closedForward_exists_bounded_solution
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {Q a h : ℝ} (hQ : 0 < Q) (hah : a < h) (hhQ : h < Q)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hcompact : HasCompactSupport φ) (hφRange : ∀ x, φ x ∈ Icc 0 1) :
    ∃ U : ℝ → M → ℝ,
      ContinuousOn (uncurry U) (Icc a h ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry U) (Ioo a h ×ˢ univ) ∧
      U a = φ ∧ (∀ t ∈ Icc a h, ∀ x, U t x ∈ Icc 0 1) ∧
      ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => U s x)
        (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
          (localSignScaledMetric hn Q hQ t) (U t) x) t := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  let b := (h+Q)/2
  let L := a-1
  let H := (b+Q)/2
  have hhb : h < b := by dsimp only [b]; linarith
  have hbQ : b < Q := by dsimp only [b]; linarith
  have hbH : b < H := by dsimp only [H]; linarith
  have hHQ : H < Q := by dsimp only [H]; linarith
  have hLH : L < H := by dsimp only [L]; linarith
  obtain ⟨α,hα,n,_,hwindow⟩ :=
    exists_closed_forward_reference_window (a := L) hQ hHQ
  let c := Q/(1-α)
  have hc : 0 < c := div_pos hQ (sub_pos.mpr hα)
  let τ : ℝ → ℝ := fun s => α+(1-α)*(s/Q)
  have hclock (s : ℝ) : α+s/c = τ s := by
    dsimp only [c,τ]
    field_simp [hQ.ne',(sub_pos.mpr hα).ne']
  have hold (s : ℝ) (hs : s ∈ Icc L H) : τ s ∈ (classicalSlab n).regular :=
    hwindow s ⟨(min_le_left _ _).trans hs.1,hs.2.trans (le_max_left _ _)⟩
  have hαreg : α ∈ (classicalSlab n).regular := by
    simpa only [zero_div,mul_zero,add_zero] using
      hwindow 0 ⟨min_le_right _ _,le_max_right _ _⟩
  have hcarrier : Icc (τ L) (τ H) ⊆ (classicalSlab n).carrier := by
    intro t ht
    exact ⟨(hold L ⟨le_rfl,hLH.le⟩).1.le.trans ht.1,
      ht.2.trans (hold H ⟨hLH.le,le_rfl⟩).2.le⟩
  let D := (canonicalPoleDiffeomorph hn α).symm
  let Φ := fun j => recenteredComparisonMap D (W.commonMaps ((W.tail n).offset+j))
  let rows := fun j s => scaleMetric c hc (W.closedComparisonMetric n j (τ s))
  have cmp : InnerKernelComparison L H (localSignScaledMetric hn Q hQ) rows Φ :=
    W.rebasedRegularityComparison n hα hQ hcarrier
  have hrows (j : ℕ) : IsRicciFlowOn (rows j) (Icc L H) := by
    have hh := W.closedForward_rebased_row_isRicciFlowOn n j hc hαreg
      (fun s hs => by rw [hclock]; exact hold s hs)
    have he : rows j = fun s =>
        scaleMetric c hc (W.closedComparisonMetric n j (α+s/c)) := by
      funext s
      dsimp only [rows]
      rw [hclock]
    rw [he]
    exact hh
  let J := RealTimeInterval.infiniteOpen Q 0 hQ
  have hsol := scalarBlowupMetric_isSolutionOn hn hQ J (fun _ ht => ht)
  have hreg : Icc L H ⊆ J.regular := fun _ ht => ht.2.trans_lt hHQ
  have hmodel : IsRicciFlowOn (localSignScaledMetric hn Q hQ) (Icc L H) :=
    nativeRicciFlowOn_of_solutionOn_regular_subset _ hsol hreg
  have hw : Icc a b ⊆ Ioo L H := by
    intro t ht
    exact ⟨by dsimp only [L]; linarith [ht.1],ht.2.trans_lt hbH⟩
  exact cmp.closedForward_exists_bounded_solution hah hhb hw hmodel hrows o
    hφ hφRange hcompact.isCompact (fun _ hx => image_eq_zero_of_notMem_tsupport hx)

end RicciFlow.VolumeDichotomy
