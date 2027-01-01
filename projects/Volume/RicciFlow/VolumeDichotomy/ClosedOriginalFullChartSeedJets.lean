/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedChartObservableJetLocality
import RicciFlow.VolumeDichotomy.ClosedOriginalChartSeedNeighborhood
import RicciFlow.VolumeDichotomy.ClosedOriginalChartSeedAwayFromSupport
import RicciFlow.VolumeDichotomy.ClosedOriginalChartSeedOverlapJets

/-! # Smooth convergence of physical zero extensions on the whole comparison chart -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private theorem physical_seed_map_at_equal_row (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {t : ℝ} {i j : ℕ} (ij : i = j) (hi : t ∈ (K.chart i).times)
    (hj : t ∈ (K.chart j).times) (z : K.lim.Carrier) :
    ((K.chart i).slice ⟨t, hi⟩ (K.toCarrier i z)).val =
      ((K.chart j).slice ⟨t,hj⟩ (K.toCarrier j z)).val := by
  subst j
  rfl

/-- Pull a compact seed from one original chart through another original chart,
using their prescribed embeddings on the same rows. Derivatives of every order
converge on compact sets, including across the boundary of the other chart. -/
theorem original_compact_seed_jets_on_entire_physical_chart (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ θ : ℕ → ℕ) (hσ : StrictMono σ) (hθ : StrictMono θ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ interior A.lim.times) (hb : t ∈ interior B.lim.times)
    (a : ℕ → A.lim.Carrier → N) (b : ℕ → B.lim.Carrier → N)
    (arow : ∀ᶠ i in atTop, ∃ hi : t ∈ (A.chart (θ i)).times, ∀ x,
      a i x = ((A.chart (θ i)).slice ⟨t, hi⟩ (A.toCarrier (θ i) x)).val)
    (brow : ∀ᶠ i in atTop, ∃ hi : t ∈ (B.chart (θ i)).times, ∀ x,
      b i x = ((B.chart (θ i)).slice ⟨t, hi⟩ (B.toCarrier (θ i) x)).val)
    (sa : ∀ i, ContMDiff (𝓡 A.lim.dim) 𝓘(ℝ, E) ∞ (a i))
    (sb : ∀ i, IsLocalDiffeomorph (𝓡 B.lim.dim) 𝓘(ℝ, E) ∞ (b i))
    (ib : ∀ i, Injective (b i)) (q₀ : B.lim.Carrier)
    (f : B.lim.Carrier → ℝ) (sf : ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ f) (cf : HasCompactSupport f)
    (x : A.lim.Carrier) :
    let a₀ := A.lim.slice ⟨t,interior_subset ha⟩
    let b₀ := B.lim.slice ⟨t,interior_subset hb⟩
    MapCInfConvergenceOnCompacts (extChartAt (𝓡 A.lim.dim) x).target
      (fun i => scalarOnE (I := 𝓡 A.lim.dim) x ((b i).extend f 0 ∘ a i))
      (scalarOnE (I := 𝓡 A.lim.dim) x (b₀.extend f 0 ∘ a₀)) := by
  classical
  intro a₀ b₀
  obtain ⟨limitSmooth,openOverlap⟩ :=
    P.original_chart_seed_smooth_and_open_overlap σ A B t ha hb x q₀ f sf cf
  apply closedChart_scalar_jets_of_normalized_open_germs _ _
    (fun i => (closedLine_compact_chart_seed_smooth _ (sb i) (ib i) sf cf).comp (sa i))
    limitSmooth ?_ x
  intro p
  by_cases hit : a₀ p ∈ range b₀
  · obtain ⟨S,compact,near,overlap⟩ := openOverlap p hit
    let U : Opens A.lim.Carrier := ⟨interior S,isOpen_interior⟩
    let V : Opens B.lim.Carrier := ⊤
    let z : U := ⟨p,near⟩
    let : Nonempty U := ⟨z⟩
    let : Nonempty V := ⟨⟨q₀,trivial⟩⟩
    obtain ⟨η,limitMap,o,ta,tb,jets⟩ := P.original_smooth_seed_jets_on_prescribed_overlap
      σ A B t ha hb U V S compact interior_subset (by
        intro v hv
        obtain ⟨y,hy⟩ := overlap v hv
        exact ⟨y,trivial,hy⟩)
    let m := (A.lim.metric t).restrictOpen U
    let D := metricChartEuclideanEquiv m z
    let K := extChartAt (𝓡 A.lim.dim) z
    let w := K.symm ∘ D.symm
    obtain ⟨r,hr,cv⟩ := jets z
    refine ⟨U,near,m,r,hr,?_⟩
    let τ i := θ i - o
    have tail : Tendsto τ atTop atTop := (tendsto_sub_atTop_nat o).comp hθ.tendsto_atTop
    apply ((cv f sf).comp_tendsto_atTop tail).congr_eventually Metric.isOpen_ball
    · filter_upwards [arow,brow,hθ.tendsto_atTop.eventually_ge_atTop o] with i haRow hbRow large
      obtain ⟨ia,ea⟩ := haRow
      obtain ⟨ib',eb⟩ := hbRow
      have ix : θ i = τ i + o := (Nat.sub_add_cancel large).symm
      have eb' : b i = (fun y => ((B.chart (τ i+o)).slice ⟨t,tb (τ i)⟩
          (B.toCarrier (τ i+o) y)).val) := funext fun y =>
        (eb y).trans (P.physical_seed_map_at_equal_row σ B ix ib' _ y)
      intro v _
      change (b i).extend f 0 (a i (w v).val) = _
      rw [eb',ea]
      congr 1
      exact P.physical_seed_map_at_equal_row σ A ix ia _ _
    · intro v _
      have point : a₀ (w v).val = b₀ (η (w v)).val := by
        simpa only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and]
          using limitMap (w v)
      change b₀.extend f 0 (a₀ (w v).val) = f (η (w v)).val
      rw [point,(B.lim.injective_slice _).extend_apply]
  · let S := b₀ '' tsupport f
    have miss : a₀ p ∉ S := fun ⟨v,_,eq⟩ => hit ⟨v,eq⟩
    obtain ⟨W,openW,inW,rows⟩ := P.original_chart_seed_zero_near_point_off_limiting_support
      full conc σ θ hσ hθ A B t ha hb a b arow brow f cf p miss
    have closed : IsClosed S := (cf.image (B.lim.continuous_slice _)).isClosed
    let U : Opens A.lim.Carrier := ⟨W ∩ a₀ ⁻¹' Sᶜ,
      openW.inter (closed.isOpen_compl.preimage (A.lim.continuous_slice _))⟩
    let m := (A.lim.metric t).restrictOpen U
    refine ⟨U,⟨inW,miss⟩,m,1,zero_lt_one,?_⟩
    apply (mapCInfConvergence_const (fun _ => (0 : ℝ))).congr_eventually Metric.isOpen_ball
    · filter_upwards [rows] with i vanish
      intro v _
      let z : U := (extChartAt (𝓡 A.lim.dim) (⟨p,inW,miss⟩ : U)).symm
        ((metricChartEuclideanEquiv m (⟨p,inW,miss⟩ : U)).symm v)
      exact vanish z.property.1
    · intro v _
      let z : U := (extChartAt (𝓡 A.lim.dim) (⟨p,inW,miss⟩ : U)).symm
        ((metricChartEuclideanEquiv m (⟨p,inW,miss⟩ : U)).symm v)
      change b₀.extend f 0 (a₀ z.val) = 0
      by_cases present : a₀ z.val ∈ range b₀
      · obtain ⟨y,ey⟩ := present
        rw [← ey,(B.lim.injective_slice _).extend_apply]
        by_contra nz
        exact z.property.2 ⟨y,subset_tsupport f nz,ey⟩
      · exact extend_apply' (f := b₀) f (fun _ => (0 : ℝ)) _ present

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
