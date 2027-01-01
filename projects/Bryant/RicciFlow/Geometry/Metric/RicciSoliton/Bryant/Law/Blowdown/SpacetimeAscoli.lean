/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.SpacetimeJets
import DifferentialGeometry.Analysis.Calculus.Compactness.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Spacetime compactness from spatial estimates and a time modulus

A local time modulus for values and local bounds for the first spatial
derivative give equicontinuity, by the mean value theorem on a closed ball.
Arzelà–Ascoli gives a jointly continuous value limit. The moving-time jet
theorem then improves the convergence in every spatial order.
-/

noncomputable section
open Set Filter Topology Metric
open scoped Topology ContDiff
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Small oscillation in time of the component values at fixed spatial
points. The allowable index threshold and time neighborhood can vary with
the point and tolerance. -/
def TimeEquicontinuousValues (D : Set (ℝ × E)) (f : ℕ → ℝ → E → F) : Prop :=
  ∀ p ∈ D, ∀ ε > 0, ∀ᶠ q : ℕ × ℝ in atTop ×ˢ 𝓝 p.1,
    dist (f q.1 q.2 p.2) (f q.1 p.1 p.2) < ε

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A locally uniform bound for the first time derivative implies the
required time modulus. Only eventual estimates near each time are needed. -/
theorem timeEquicontinuousValues_of_deriv_bound {D : Set (ℝ × E)} (f : ℕ → ℝ → E → F)
    (h : ∀ p ∈ D, ∃ C : ℝ, ∀ᶠ q : ℕ × ℝ in atTop ×ˢ 𝓝 p.1,
      DifferentiableAt ℝ (fun s => f q.1 s p.2) q.2 ∧
        ‖deriv (fun s => f q.1 s p.2) q.2‖ ≤ C) : TimeEquicontinuousValues D f := by
  intro p hp ε hε
  obtain ⟨C,hC⟩ := h p hp
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hC
  obtain ⟨R,hR,hRQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hQ
  let S := Metric.closedBall p.1 R
  let c := max C 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  apply eventually_prod_iff.mpr
  refine ⟨P,hP,fun t => t ∈ S ∧ dist t p.1 < ε/c, ?_, ?_⟩
  · filter_upwards [closedBall_mem_nhds p.1 hR, ball_mem_nhds p.1 (div_pos hε hc)] with t ht hεt
    exact ⟨ht,hεt⟩
  · intro n hn t ht
    have hd (s : ℝ) (hs : s ∈ S) := hPQ hn (hRQ hs)
    have hl := (convex_closedBall p.1 R).norm_image_sub_le_of_norm_deriv_le
      (f := fun s => f n s p.2) (C := c)
      (fun s hs => (hd s hs).1) (fun s hs => (hd s hs).2.trans (le_max_left _ 1))
      (mem_closedBall_self hR.le) ht.1
    rw [← dist_eq_norm, ← dist_eq_norm] at hl
    exact hl.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hc).mp ht.2))

omit [FiniteDimensional ℝ F] in
private theorem spacetime_equicontinuous {D : Set (ℝ × E)} (hD : IsOpen D)
    (f : ℕ → ℝ → E → F) (hF : ∀ n, ContinuousOn (fun p : ℝ × E => f n p.1 p.2) D)
    (hS : ∀ n t, ContDiffOn ℝ ∞ (f n t) {x | (t,x) ∈ D}) (hB : SpacetimeSpatialBounds D f)
    (ht : TimeEquicontinuousValues D f) :
    Equicontinuous (fun n (p : D) => f n p.val.1 p.val.2) := by
  classical
  intro p
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  obtain ⟨R,hR,hRD⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds p.property)
  obtain ⟨C,hC⟩ := hB 1 (closedBall p.val R) (isCompact_closedBall _ _) hRD
  obtain ⟨P,hP,Q,hQ,hosc⟩ := eventually_prod_iff.mp (ht p.val p.property (ε/2) (half_pos hε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hP.and hC)
  have hfinite : ∀ᶠ y : D in 𝓝 p, ∀ n ∈ Finset.range N,
      dist (f n p.val.1 p.val.2) (f n y.val.1 y.val.2) < ε := by
    apply (Finset.eventually_all _).mpr
    intro n _
    have h := (continuousOn_iff_continuous_domRestrict.mp (hF n)).continuousAt (x := p)
    filter_upwards [Metric.tendsto_nhds.mp h.tendsto ε hε] with y hy
    exact (dist_comm _ _).trans_lt hy
  let c := max C 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have ht₀ : ContinuousAt (fun y : D => y.val.1) p :=
    continuous_fst.continuousAt.comp continuous_subtype_val.continuousAt
  have hx₀ : ContinuousAt (fun y : D => y.val.2) p :=
    continuous_snd.continuousAt.comp continuous_subtype_val.continuousAt
  filter_upwards [hfinite, ht₀.tendsto hQ, ht₀.tendsto (closedBall_mem_nhds _ hR),
    hx₀.tendsto (closedBall_mem_nhds _ hR),
    hx₀.tendsto (ball_mem_nhds _ (div_pos (half_pos hε) hc))]
    with y hfin htime htR hxR hxε n
  by_cases hn : n < N
  · exact hfin n (Finset.mem_range.mpr hn)
  have hBn := (hN n (le_of_not_gt hn)).2
  have htn := hosc (hN n (le_of_not_gt hn)).1 htime
  let S := closedBall p.val.2 R
  have hball {z : E} (hz : z ∈ S) : (y.val.1,z) ∈ closedBall p.val R := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le htR hz
  have hop : IsOpen {z : E | (y.val.1,z) ∈ D} :=
    hD.preimage (continuous_const.prodMk continuous_id)
  have hdiff z (hz : z ∈ S) : DifferentiableAt ℝ (f n y.val.1) z :=
    ((hS n _).contDiffAt (hop.mem_nhds (hRD (hball hz)))).differentiableAt (by simp)
  have hgrad z (hz : z ∈ S) : ‖fderiv ℝ (f n y.val.1) z‖ ≤ c := by
    rw [← norm_iteratedFDeriv_one]
    exact (hBn (y.val.1,z) (hball hz)).trans (le_max_left _ _)
  have hsp := (convex_closedBall p.val.2 R).norm_image_sub_le_of_norm_fderiv_le hdiff hgrad
    (mem_closedBall_self hR.le) hxR
  rw [← dist_eq_norm, ← dist_eq_norm] at hsp
  have hsize : c * dist y.val.2 p.val.2 < ε/2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc).mp hxε
  have h₁ : dist (f n p.val.1 p.val.2) (f n y.val.1 p.val.2) < ε / 2 := by
    rw [dist_comm]
    exact htn
  have h₂ : dist (f n y.val.1 p.val.2) (f n y.val.1 y.val.2) < ε / 2 := by
    rw [dist_comm]
    exact hsp.trans_lt hsize
  exact (dist_triangle _ (f n y.val.1 p.val.2) _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

/-- A function whose values are joint local limits of a sequence on an open
set is continuous there. The same lemma applies to the limiting spatial jets. -/
theorem continuousOn_of_joint_limit {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {D : Set X} (f : ℕ → X → Y) (u : X → Y)
    (h : ∀ p ∈ D, Tendsto (fun q : ℕ × X => f q.1 q.2) (atTop ×ˢ 𝓝 p) (𝓝 (u p))) :
    ContinuousOn u D := by
  intro p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv := (h p hp) (ball_mem_nhds _ (half_pos hε))
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hv
  filter_upwards [mem_nhdsWithin_of_mem_nhds hQ, self_mem_nhdsWithin] with z hz hzD
  have hc : Tendsto (fun n => f n z) atTop (𝓝 (u z)) :=
    (h z hzD).comp (tendsto_id.prodMk tendsto_const_nhds)
  have he : ∀ᶠ n in atTop, f n z ∈ closedBall (u p) (ε/2) :=
    hP.mono fun n hn => by
      change dist (f n z) (u p) ≤ ε / 2
      exact le_of_lt (hPQ hn hz)
  exact (isClosed_closedBall.mem_of_tendsto hc he).trans_lt (half_lt_self hε)

/-- The joint convergence of values supplied by Arzelà–Ascoli on the open
spacetime domain, expressed using the ambient product neighborhood. -/
private theorem exists_joint_value_limit {D : Set (ℝ × E)} (hD : IsOpen D)
    (f : ℕ → ℝ → E → F) (hF : ∀ n, ContinuousOn (fun p : ℝ × E => f n p.1 p.2) D)
    (hS : ∀ n t, ContDiffOn ℝ ∞ (f n t) {x | (t,x) ∈ D}) (hB : SpacetimeSpatialBounds D f)
    (ht : TimeEquicontinuousValues D f) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → E → F), StrictMono φ ∧ ∀ p ∈ D,
      Tendsto (fun q : ℕ × (ℝ × E) => f (φ q.1) q.2.1 q.2.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (u p.1 p.2)) := by
  classical
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let Fₙ (n : ℕ) : C(D,F) := ⟨fun p => f n p.val.1 p.val.2,
    continuousOn_iff_continuous_domRestrict.mp (hF n)⟩
  have hbounded (p : D) : ∃ C : ℝ, ∀ n, ‖Fₙ n p‖ ≤ C := by
    obtain ⟨C,hC⟩ := hB 0 {p.val} isCompact_singleton (singleton_subset_iff.mpr p.property)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hC
    let B := ∑ n ∈ Finset.range N, ‖Fₙ n p‖
    refine ⟨max C B, fun n => ?_⟩
    by_cases hn : n < N
    · apply le_trans _ (le_max_right C B)
      exact Finset.single_le_sum (fun j _ => norm_nonneg (Fₙ j p)) (Finset.mem_range.mpr hn)
    · apply le_trans _ (le_max_left C B)
      change ‖f n p.val.1 p.val.2‖ ≤ C
      simpa only [norm_iteratedFDeriv_zero] using hN n (le_of_not_gt hn) p.val (mem_singleton _)
  obtain ⟨φ,v,hφ,hv⟩ := arzelaAscoli_subseq_vec Fₙ (spacetime_equicontinuous hD f hF hS hB ht)
    hbounded
  have hV : Tendsto (fun n => Fₙ (φ n)) atTop (𝓝 v) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr hv
  let u (t : ℝ) (x : E) := if h : (t,x) ∈ D then v ⟨(t,x),h⟩ else 0
  refine ⟨φ,u,hφ,fun p hp => ?_⟩
  let p₀ : D := ⟨p,hp⟩
  let ψ (z : ℝ × E) : D := if h : z ∈ D then ⟨z,h⟩ else p₀
  have hψ : Tendsto ψ (𝓝 p) (𝓝 p₀) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_id.congr'
    filter_upwards [hD.mem_nhds hp] with z hz
    simp [ψ,hz]
  have hval : Tendsto (fun q : ℕ × (ℝ × E) => Fₙ (φ q.1) (ψ q.2))
      (atTop ×ˢ 𝓝 p) (𝓝 (v p₀)) :=
    (continuous_eval.tendsto (v,p₀)).comp
      ((hV.comp tendsto_fst).prodMk_nhds (hψ.comp tendsto_snd))
  have he : u p.1 p.2 = v p₀ := by simp [u,hp,p₀]
  rw [he]
  apply hval.congr'
  filter_upwards [tendsto_snd (f := (atTop : Filter ℕ)) (hD.mem_nhds hp)] with q hq
  have hq' : q.2 ∈ D := hq
  simp [ψ,hq',Fₙ]
  rfl

/-- Spatially smooth compactness on an arbitrary open Euclidean spacetime
domain. A single subsequence simultaneously converges in values and every
spatial derivative, jointly in point, time and sequence index. The limit
jets are continuous on the whole spacetime domain. -/
theorem exists_spacetime_spatially_smooth_subsequence {D : Set (ℝ × E)} (hD : IsOpen D)
    (f : ℕ → ℝ → E → F) (hF : ∀ n, ContinuousOn (fun p : ℝ × E => f n p.1 p.2) D)
    (hS : ∀ n t, ContDiffOn ℝ ∞ (f n t) {x | (t,x) ∈ D}) (hB : SpacetimeSpatialBounds D f)
    (ht : TimeEquicontinuousValues D f) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → E → F), StrictMono φ ∧
      (∀ t, ContDiffOn ℝ ∞ (u t) {x | (t,x) ∈ D}) ∧
      (∀ p ∈ D, Tendsto (fun q : ℕ × (ℝ × E) => f (φ q.1) q.2.1 q.2.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (u p.1 p.2))) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ k (u p.1) p.2) D ∧
        ∀ p ∈ D, Tendsto (fun q : ℕ × (ℝ × E) => iteratedFDeriv ℝ k (f (φ q.1) q.2.1) q.2.2)
          (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ k (u p.1) p.2)) := by
  obtain ⟨φ,u,hφ,hval⟩ := exists_joint_value_limit hD f hF hS hB ht
  let seq n := f (φ n)
  have hs n t := hS (φ n) t
  have hb : SpacetimeSpatialBounds D seq := by
    intro k K hK hKD
    obtain ⟨C,hC⟩ := hB k K hK hKD
    exact ⟨C,hφ.tendsto_atTop hC⟩
  refine ⟨φ,u,hφ,spatially_smooth_joint_limit hD seq u hs hb hval,hval,fun k => ?_⟩
  have hj := spatial_jet_joint_limit hD seq u hs hb hval k
  exact ⟨continuousOn_of_joint_limit
    (fun n (p : ℝ × E) => iteratedFDeriv ℝ k (seq n p.1) p.2)
    (fun p => iteratedFDeriv ℝ k (u p.1) p.2) hj,hj⟩

end BryantLaw
