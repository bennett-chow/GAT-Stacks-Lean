/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSourceIntervals
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MonotoneEntropySelection
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Bamler.Entropy.NashLowerTransport
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # Entropy profiles at interior poles before a second zoom

The compact initial flow bounds the Nash entropy of every normalized original row,
including rows whose poles move away from the original terminal center. We use
this bound at arbitrarily small scales before passing to an infinitesimal tangent.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- One lower bound for all poles and all ordered times on every normalized physical slab. -/
theorem exists_original_entropy_floor :
    ∃ A : ℝ, ∀ j : ℕ, ∀ s ∈ physicalWindow j, ∀ t ∈ physicalWindow j, s < t →
      ∀ x : S.Space, A ≤ pointedNashEntropy (B.originalSolution j).base.metric
        (B.normalizedKernel j) s t x := by
  obtain ⟨A,hA⟩ := S.exists_identified_kernel_uniform_pointedNash_lower
  refine ⟨A,?_⟩
  intro j s hs t ht hst x
  let c := R.metricDilation (B.index j)
  let b := R.physicalPoleTime (B.index j)
  have hc : 0 < c := R.metricDilation_pos _
  have hab : B.initial j < b := by
    change (B.initial j : ℝ) < (b : ℝ)
    rw [B.initial_formula]
    exact sub_lt_self _ (div_pos (by positivity) hc)
  obtain ⟨K,hK,_,hfloor⟩ := hA (B.initial j) b (B.initial_pos j) hab (R.physicalPole (B.index j))
  let : PathConnectedSpace S.Space := S.pathConnectedSpace b (R.physicalPole (B.index j))
  have hs' : (B.initial j : ℝ) ≤ (b : ℝ)+s/c := by
    rw [B.initial_formula]
    change (b : ℝ)-((j : ℝ)+1)/c ≤ (b : ℝ)+s/c
    rw [sub_eq_add_neg, ← neg_div]
    exact add_le_add_right (div_le_div_of_nonneg_right hs.1.le hc.le) _
  have hst' := add_lt_add_right (div_lt_div_of_pos_right hst hc) (b : ℝ)
  have ht' : (b : ℝ)+t/c ≤ b := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg ht.2 hc.le)
  have he (y : S.Space) : K x ((b:ℝ)+t/c) y ((b:ℝ)+s/c) =
      B.kernel j x ((b:ℝ)+t/c) y ((b:ℝ)+s/c) :=
    (B.fundamental j).unique hK (x := (((b:ℝ)+t/c, x), ((b:ℝ)+s/c, y))) ⟨hs', hst', ht'⟩
  have h := (hfloor _ _ hs' hst' ht' x).1
  simp only [pointedNashEntropy, he] at h
  have hn := pointedNashEntropy_parabolic_rescale (B.fundamental j) hs' hst' ht' c hc b x
  simp only [add_sub_cancel_left, mul_comm c, div_mul_cancel₀ _ hc.ne'] at hn
  exact h.trans_eq hn.symm

/-- Monotonicity and nonpositivity on one backward band based at an arbitrary pole. -/
theorem original_entropy_profile_on_unit {j : ℕ} {t : ℝ} (ht : t ∈ physicalWindow j)
    (hs : t - 1 ∈ physicalWindow j) (x : S.Space) :
    let N := fun τ => pointedNashEntropy (B.originalSolution j).base.metric
      (B.normalizedKernel j) (t - τ) t x
    AntitoneOn N (Ioc (0 : ℝ) 1) ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, N τ ≤ 0 := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let Sol := B.originalSolution j
  have hst : t - 1 < t := sub_lt_self _ zero_lt_one
  have hslab : Icc (t - 1) t ⊆ (originalInterval j).carrier := ordConnected_Ioc.out hs ht
  have hflow := B.ricci j
  have hsol : IsSolutionOn Sol := hflow.isSolutionOn_of_ordConnected ordConnected_Ioc hst hslab
  have hreg : Ioo (t - 1) t ⊆ (originalInterval j).regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans
      (interior_subset_regular j)
  have hK := B.rescaled j _ _ hst hslab
  have hmet := metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hM := pointedNashEntropy_antitoneOn_scale Sol hsol hK hmet le_rfl hreg hslab (by simp) x
  have hZ := fun τ (hτ : τ ∈ Ioc 0 (t-(t - 1))) =>
    pointedNashEntropy_nonpos Sol hsol hK hmet le_rfl hreg hslab hτ x
  simp only [sub_sub_cancel] at hM hZ
  exact ⟨hM,hZ⟩

/-- Normalized Nash entropy at a positive time separation from an original marked pole. -/
abbrev interiorNash (j : ℕ) (t : ℝ) (x : S.Space) (τ : ℝ) : ℝ :=
  pointedNashEntropy (B.originalSolution j).base.metric (B.normalizedKernel j) (t - τ) t x

/-- On shrinking time scales a single physical subsequence has asymptotically flat
entropy on every fixed compact interval of positive rescaled time separations.
An entropy gap at every fixed original scale bounds the resulting constant. -/
theorem exists_inner_entropy_subsequence (t : ℝ) (u : ℕ → ℕ)
    (ht : ∀ i, t ∈ physicalWindow (u i)) (hs : ∀ i, t - 1 ∈ physicalWindow (u i))
    (x : ℕ → S.Space) {ε : ℝ}
    (hgap : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in atTop, B.interiorNash (u i) t (x i) τ < -ε)
    (a : ℕ → ℝ≥0) [∀ j, NeZero (a j)] (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ (θ : ℕ → ℕ) (L : ℝ), StrictMono θ ∧ L ≤ -ε ∧ ∀ m : ℕ,
      ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ τ ∈ Icc ((m : ℝ)+1)⁻¹ ((m : ℝ)+1),
        |B.interiorNash (u (θ i)) t (x (θ i)) (τ/(a j : ℝ)^2) - L| < ((m : ℝ)+1)⁻¹ := by
  obtain ⟨A,hA⟩ := B.exists_original_entropy_floor
  let N (i : ℕ) := B.interiorNash (u i) t (x i)
  let f (i : ℕ) (r : ℝ) := -N i r⁻¹
  have hi {r : ℝ} (hr : 1 ≤ r) : r⁻¹ ∈ Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le hr), inv_le_one_of_one_le₀ hr⟩
  have hb (i : ℕ) (r : ℝ) (hr : 1 ≤ r) : f i r ∈ Icc 0 (-A) := by
    have h := hi hr
    have hmem : t-r⁻¹ ∈ physicalWindow (u i) := ordConnected_Ioc.out (hs i) (ht i)
      ⟨sub_le_sub_left h.2 _, sub_le_self _ h.1.le⟩
    exact ⟨neg_nonneg.mpr ((B.original_entropy_profile_on_unit (ht i) (hs i) (x i)).2 _ h),
      neg_le_neg (hA _ _ hmem _ (ht i) (sub_lt_self _ h.1) (x i))⟩
  have hm (i : ℕ) : AntitoneOn (f i) (Ici 1) := by
    intro r hr s hs' hrs
    exact neg_le_neg ((B.original_entropy_profile_on_unit (ht i) (hs i) (x i)).1
      (hi hs') (hi hr) (inv_anti₀ (zero_lt_one.trans_le hr) hrs))
  obtain ⟨θ,L,hθ,_,hf⟩ := exists_scale_profile_subsequence hb hm
  refine ⟨θ,-L,hθ,?_,?_⟩
  · by_contra! hn
    have hδ : 0 < -L + ε := by linarith
    obtain ⟨m,hclose⟩ := hf _ hδ
    let r := (m : ℝ)+1
    have hr : 1 ≤ r := le_add_of_nonneg_left (Nat.cast_nonneg m)
    obtain ⟨i,he,hg⟩ := ((hclose r).and (hθ.tendsto_atTop.eventually (hgap _ (hi hr)))).exists
    have hp := (abs_lt.mp (he r ⟨le_rfl,le_rfl⟩)).2
    change -B.interiorNash (u (θ i)) t (x (θ i)) r⁻¹ - L < -L + ε at hp
    linarith
  · intro m
    let b := (m : ℝ)+1
    have hbpos : 0 < b := by positivity
    obtain ⟨m₀,hclose⟩ := hf b⁻¹ (inv_pos.mpr hbpos)
    have hsq : Tendsto (fun j => (a j : ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop (n := 2) (by decide)).comp ha
    filter_upwards [hsq.eventually_ge_atTop (((m₀ : ℝ)+1)*b)] with j hj
    have hapos : 0 < (a j : ℝ)^2 := MetricFlow.sq_scale_pos
    filter_upwards [hclose ((a j : ℝ)^2 / b⁻¹)] with i hi'
    intro τ hτ
    have hτpos := (inv_pos.mpr hbpos).trans_le hτ.1
    have h₁ : (m₀ : ℝ)+1 ≤ (a j : ℝ)^2 / τ :=
      (le_div_iff₀ hτpos).mpr ((mul_le_mul_of_nonneg_left hτ.2 (by positivity)).trans hj)
    have h₂ : (a j : ℝ)^2 / τ ≤ (a j : ℝ)^2 / b⁻¹ :=
      div_le_div_of_nonneg_left hapos.le (inv_pos.mpr hbpos) hτ.1
    have hh := hi' _ ⟨h₁,h₂⟩
    change abs (-B.interiorNash (u (θ i)) t (x (θ i)) (((a j : ℝ)^2/τ)⁻¹) - L) < b⁻¹ at hh
    rw [inv_div] at hh
    rw [← abs_neg] at hh
    simpa only [neg_sub, sub_neg_eq_add, add_comm, neg_neg] using hh

end BryantBlueprint.PhysicalSourceSlabs
