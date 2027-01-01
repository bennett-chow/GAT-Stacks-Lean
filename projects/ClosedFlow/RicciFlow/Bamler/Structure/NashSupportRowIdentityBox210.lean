/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowIdentitySupport
import RicciFlow.Bamler.Structure.Box210
import RicciFlow.Bamler.MetricFlow.OriginalRegularChart
import RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactnessClass

/-! # The rows child of Bamler III, Theorem 2.10, in the setting of Subsection 2.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 2.3 (l.651–662) and
Subsection 15.1 (l.4531–4539), with the smooth definition of `subsec_NN_WW` (l.1838–1847).

* `limitPointedNash_restrictSupport_eq_pointedNashEntropy` (**`ℝⁿ`-modelled rows**): for the
  metric flow `F₀` of a Ricci flow `(M, g)` on an `ℝⁿ`-manifold over an order-connected `D` with
  heat kernel `K`, a conjugate heat flow `μ` of `F₀` with full support before a time `T`, and an
  order-connected `X ⊆ D`, the intrinsic `𝒩_z(τ)` of the support pair of `μ` restricted to `X` is
  the smooth `𝒩_{z, 𝔱(z)}(τ)`, whenever `𝔱(z) ≤ T` and `𝔱(z) - τ` is a time of `X` with a time of
  `X` strictly below it. The chart is the identity chart of `(M, g)` over
  `J = X ∩ (s₀, T)`, `s₀ < 𝔱(z) - τ` a time of `X`.
* `box210RowNash`: **`Box210RowNashStatement`**, proved. The support of a conjugate heat flow
  of a row is everything at each time, since `(-T_i, 0)` has no greatest element and the heat
  kernel is positive.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open _root_.Bamler _root_.Bamler.SmoothFlow _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
universe u

namespace RicciFlow.Bamler.Structure

/-- The open time window `X ∩ (s₀, T)` of the identity chart, with its properties. -/
theorem window_properties {X : Set ℝ} (hXo : X.OrdConnected) {s₀ T : ℝ} (hs₀ : s₀ ∈ X) :
    (X ∩ Ioo s₀ T).OrdConnected ∧ (∀ r ∈ X ∩ Ioo s₀ T, ∃ s ∈ X ∩ Ioo s₀ T, s < r) ∧
      IsOpen (Subtype.val ⁻¹' (X ∩ Ioo s₀ T) : Set X) ∧
      ∀ t : (X ∩ Ioo s₀ T : Set ℝ), IsLeftAccumulationTime (X ∩ Ioo s₀ T) t := by
  have hc : (X ∩ Ioo s₀ T).OrdConnected := hXo.inter ordConnected_Ioo
  have hl : ∀ r ∈ X ∩ Ioo s₀ T, ∃ s ∈ X ∩ Ioo s₀ T, s < r := by
    intro r hr
    refine ⟨(s₀ + r) / 2, ⟨hXo.out hs₀ hr.1 ⟨by linarith [hr.2.1], by linarith [hr.2.1]⟩,
      by linarith [hr.2.1], by linarith [hr.2.1, hr.2.2]⟩, by linarith [hr.2.1]⟩
  refine ⟨hc, hl, ?_, fun t => ?_⟩
  · have he : (Subtype.val ⁻¹' (X ∩ Ioo s₀ T) : Set X) = Subtype.val ⁻¹' Ioo s₀ T := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨t.2, h⟩⟩
    rw [he]
    exact isOpen_Ioo.preimage continuous_subtype_val
  · obtain ⟨s, hs, hst⟩ := hl t t.2
    exact MetricFlow.isLeftAccumulationTime_of_ordConnected hc t ⟨⟨s, hs⟩, hst⟩

section Euclidean

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {D X : Set ℝ}

private theorem neZero_finrank_euclideanSpace_nsr :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace_nsr borelOf

/-- **`ℝⁿ`-modelled support rows.** The intrinsic `𝒩_z(τ)` of the support pair of a conjugate heat
flow `μ` of the metric flow of `(M, g)`, restricted to an order-connected `X ⊆ D`, is the smooth
`𝒩_{z, 𝔱(z)}(τ)` when `μ` has full support before a time `T ≥ 𝔱(z)` and `𝔱(z) - τ ∈ X` has a
time of `X` strictly below it. -/
theorem limitPointedNash_restrictSupport_eq_pointedNashEntropy (hD : D.OrdConnected)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g D) (hK : IsEvolvingHeatKernelOn g D K)
    (μ : (metricFlowOfRicciFlowOn hD hflow hK).ConjugateHeatFlow) (hX : X ⊆ D)
    (hXo : X.OrdConnected) {T : ℝ}
    (hfull : ∀ t : D, (t : ℝ) < T → (μ.probability t :
      Measure ((metricFlowOfRicciFlowOn hD hflow hK).Slice t)).support = univ)
    (z : ((ofConjugateHeatFlowSupport μ).flow.restrict hX).SpaceTime) (hzT : (z.time : ℝ) ≤ T)
    {τ : ℝ} (hτ : 0 < τ) (hs : (z.time : ℝ) - τ ∈ X)
    (hbelow : ∃ s₀ ∈ X, s₀ < (z.time : ℝ) - τ) :
    limitPointedNash ((ofConjugateHeatFlowSupport μ).flow.restrict hX) n z τ =
      pointedNashEntropy g K ((z.time : ℝ) - τ) z.time z.point.val := by
  obtain ⟨s₀, hs₀, hs₀s⟩ := hbelow
  have hlt : (z.time : ℝ) - τ < z.time := sub_lt_self _ hτ
  obtain ⟨hJc, hJl, hopen, hleft⟩ := window_properties hXo (T := T) hs₀
  have hJX : X ∩ Ioo s₀ T ⊆ X := inter_subset_left
  have hJD : X ∩ Ioo s₀ T ⊆ D := hJX.trans hX
  have hsJ : (z.time : ℝ) - τ ∈ X ∩ Ioo s₀ T := ⟨hs, hs₀s, hlt.trans_le hzT⟩
  let c : ((metricFlowOfRicciFlowOn hD hflow hK).restrict hJD).RegularChart :=
    regularChartOfRicciFlowOn hJc hJl (hflow.mono hJD) (hK.mono hJD)
  have hcn : c.times ∈ 𝓝[X] ((z.time : ℝ) - τ) :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hsJ.2.1 hsJ.2.2))
  have hacc : IsLeftAccumulationTime X ((z.time : ℝ) - τ) :=
    MetricFlow.isLeftAccumulationTime_of_ordConnected hXo ⟨_, hs⟩ ⟨⟨s₀, hs₀⟩, hs₀s⟩
  have hKxy := hK _ _ hlt (hD.out (hX hs) (hX z.time.2))
  have hcont : Continuous fun p : M => K z.point.val z.time p ((z.time : ℝ) - τ) :=
    (continuous_of_kernelSmoothOn hKxy.smooth le_rfl hlt le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hpos : ∀ p : M, 0 < K z.point.val z.time p ((z.time : ℝ) - τ) := fun p =>
    hKxy.positive _ _ le_rfl hlt le_rfl z.point.val p
  have hdens : Measure.comap (c.slice ⟨_, hsJ⟩)
      ((metricFlowOfRicciFlowOn hD hflow hK).kernel ⟨_, hX hs⟩ ⟨z.time, hX z.time.2⟩
        (sub_le_self _ hτ.le) z.point.val) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric ((z.time : ℝ) - τ))).withDensity
        fun p => ENNReal.ofReal (K z.point.val z.time p ((z.time : ℝ) - τ)) := by
    refine (Measure.comap_id _).trans ?_
    refine (metricFlowOfRicciFlowOn_kernel hD hflow hK
      (show (⟨(z.time : ℝ) - τ, hX hs⟩ : D) ≤ ⟨z.time, hX z.time.2⟩ from hlt.le)
      z.point.val).trans ?_
    exact ite_eq_right_iff.2 fun h => absurd h hlt.ne
  have h := limitPointedNash_restrictSupport_eq_of_regularChart μ hX hXo hJX hopen hleft
    (fun t => hfull ⟨t, hJD t.2⟩ t.2.2.2) c n z hτ hs hacc hsJ hcn (fun y => ⟨y, rfl⟩)
    (inferInstanceAs (CompactSpace M)) hcont hpos hdens
  refine h.trans ?_
  change _ = -(∫ y, K z.point.val z.time y ((z.time : ℝ) - τ) *
      Real.log (K z.point.val z.time y ((z.time : ℝ) - τ)) ∂sliceVolume g ((z.time : ℝ) - τ)) -
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 *
      Real.log (4 * Real.pi * ((z.time : ℝ) - ((z.time : ℝ) - τ))) -
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2
  rw [finrank_euclideanSpace_fin, sub_sub_cancel]
  rfl

end Euclidean

/-- **`Box210RowNashStatement`, proved.** On the support pair of `μ_i`, the intrinsic
`limitPointedNash` is the smooth `pointedNashEntropy` of `(g_i, K_i)`: `(-T_i, 0)` has no
greatest element, so `supp μ_{i,t} = M_i` at every time (positivity of the heat kernel), and
`limitPointedNash_restrictSupport_eq_pointedNashEntropy` applies with `X = D = (-T_i, 0)` and
`T = 𝔱(z)/2`. -/
theorem box210RowNash : Box210RowNashStatement := by
  intro n _ Y₀ τ₀ Tinf L i z τ hτ hs hbelow
  let S := L.toSmoothSeq
  have hz : (z.time : ℝ) ∈ limitTimes (S.T i) := z.time.2
  have hT : (z.time : ℝ) / 2 ∈ limitTimes (S.T i) := by
    refine ⟨by linarith [hz.1], lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hz.2⟩
    linarith [hz.1]
  have hfull : ∀ t : limitTimes (S.T i), (t : ℝ) < (z.time : ℝ) / 2 →
      ((S.μ i).probability t : Measure ((S.rowFlow i).Slice t)).support = univ := by
    intro t ht
    have htT : t < (⟨_, hT⟩ : limitTimes (S.T i)) := ht
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ t ⟨_, hT⟩ htT]
    unfold metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ htT
  exact limitPointedNash_restrictSupport_eq_pointedNashEntropy (limitTimes_ordConnected (S.T i))
    (S.isRicciFlowOn i) (S.isKernel i) (S.μ i) subset_rfl (limitTimes_ordConnected (S.T i))
    hfull z (by linarith [hz.1]) hτ hs hbelow

end RicciFlow.Bamler.Structure
