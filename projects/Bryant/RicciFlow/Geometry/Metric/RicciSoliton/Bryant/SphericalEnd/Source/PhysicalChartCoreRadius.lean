/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedRadius
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMovingChart

/-! # Two-sided physical curvature radii of compact moving chart images -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    (D : B.RadiusAtlas p)
local notation "Πst" => B.subsequencePairs D.index


/-- On compact subsets of a physical convergence chart whose limit points have
positive radius, a single positive curvature radius works at every moving label.
The times may move and need not be retained times of the correspondence. -/
theorem RadiusAtlas.eventually_uniform_chartPointAt_radius
    (K : ConvergenceChart (B.subsequencePairs D.index) D.terminalCorrespondence {0})
    {t : ℝ} (ht : t ∈ interior K.lim.times) (ht₀ : t < 0) (L : Set K.lim.Carrier) (hL : IsCompact L)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 t))
    (hpos : ∀ x ∈ L, 0 < D.radius (K.lim.toSpaceTime (x, ⟨t, interior_subset ht⟩))) :
    ∃ a > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ L, ENNReal.ofReal a <
      curvatureRadius (B.originalSolution (D.index n)) (B.chartPointAt K n (r n) x) (r n) := by
  classical
  obtain he | hn := L.eq_empty_or_nonempty
  · exact ⟨1,one_pos,by simp [he]⟩
  let τ : K.lim.times := ⟨t,interior_subset ht⟩
  let j (x : K.lim.Carrier) := K.lim.toSpaceTime (x,τ)
  have hj : Continuous j := K.lim.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_id.prodMk continuous_const)
  have hcont : ContinuousOn (D.radius ∘ j) L := D.continuous.comp hj.continuousOn
    (fun _ _ => ht₀)
  obtain ⟨x,hx,hmin⟩ := hL.exists_isMinOn hn hcont
  obtain ⟨a,_,ha,hax⟩ := ENNReal.lt_iff_exists_real_btwn.mp (hpos x hx)
  refine ⟨a,ENNReal.ofReal_pos.mp ha,?_⟩
  by_contra hn'
  obtain ⟨κ,hκ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn')
  simp only [not_forall,exists_prop,not_lt] at hbad
  choose xs hxs hlow using hbad
  let : SecondCountableTopology K.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (Euc K.lim.dim) K.lim.Carrier
  obtain ⟨y,hy,σ,hσ,hs⟩ := hL.tendsto_subseq hxs
  let η := κ ∘ σ
  have hη : StrictMono η := hκ.comp hσ
  have hg := ((hr.comp hη.tendsto_atTop).eventually (isOpen_interior.mem_nhds ht)).and
    (hη.tendsto_atTop.eventually K.eventually_embedding)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  let θ (i : ℕ) := η (i+N)
  have hθ : StrictMono θ := hη.comp fun _ _ hi => Nat.add_lt_add_right hi N
  have ht' (i : ℕ) := hN (i+N) (Nat.le_add_left ..)
  have hw (i : ℕ) : r (θ i) ∈ (K.chart (θ i)).times := (ht' i).2.1 (interior_subset (ht' i).1)
  let ys (i : ℕ) := (K.chart (θ i)).toSpaceTime
    (K.toCarrier (θ i) (xs (σ (i+N))),⟨r (θ i),hw i⟩)
  have hp := (K.converges_iff θ hθ y τ ys).mpr
    ⟨fun i => (xs (σ (i+N)),r (θ i)),.of_forall
      (fun i => ⟨hw i,interior_subset (ht' i).1,rfl⟩),
      (hs.comp (tendsto_add_atTop_nat N)).prodMk_nhds (hr.comp hθ.tendsto_atTop)⟩
  have hlim := D.supported_subsequence_radius_limit (j y) ht₀ hθ ys
    ((D.point_iff θ _ _).mp hp)
  have h := hlim.eventually (lt_mem_nhds (hax.trans_le (hmin hy)))
  obtain ⟨i,hi⟩ := h.exists
  have hb := hlow (σ (i+N))
  have heq := B.chartPointAt_of_mem K (θ i) (hw i) (xs (σ (i+N)))
  change curvatureRadius (B.originalSolution (D.index (θ i)))
    (B.chartPointAt K (θ i) (r (θ i)) (xs (σ (i+N)))) (r (θ i)) ≤ ENNReal.ofReal a at hb
  rw [heq] at hb
  exact hi.not_ge hb

end BryantBlueprint.PhysicalSourceSlabs
