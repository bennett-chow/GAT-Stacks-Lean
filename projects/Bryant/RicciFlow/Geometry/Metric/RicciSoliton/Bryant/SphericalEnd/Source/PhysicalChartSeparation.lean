/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartOverlap
import RicciFlow.Bamler.MetricFlow.ConvergenceChartUniqueSetting
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization

/-! # Separation of physical chart cores at varying times -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology NNReal
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ} {H : ℝ≥0}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
  (K L : ConvergenceChart (B.subsequencePairs ρ) C J)

/-- Equality of actual stage points at possibly varying times forces equality of
the represented regular limit points, if both sequences of coordinates converge. -/
theorem toSpaceTime_eq_of_tendsto_physical_chart_points
    (hS : Setting (B.subsequencePairs ρ) C J H) {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    (hL : t ∈ interior L.lim.times) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {p : K.lim.Carrier} {q : L.lim.Carrier} {ps : ℕ → K.lim.Carrier} {qs : ℕ → L.lim.Carrier}
    (hp : Tendsto ps atTop (𝓝 p)) (hq : Tendsto qs atTop (𝓝 q))
    (he : ∀ᶠ n in atTop, B.chartPointAt K (κ n) (r (κ n)) (ps n) =
      B.chartPointAt L (κ n) (r (κ n)) (qs n)) :
    K.lim.toSpaceTime (p, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (q, ⟨t, interior_subset hL⟩) := by
  have hi := (isOpen_interior.inter isOpen_interior).mem_nhds (x := t) ⟨hK, hL⟩
  have hg := ((hr.comp hκ.tendsto_atTop).eventually hi).and
    (hκ.tendsto_atTop.eventually (K.eventually_embedding.and L.eventually_embedding))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.and he)
  let σ (n : ℕ) := κ (n + N)
  have hσ : StrictMono σ := hκ.comp fun _ _ hn => Nat.add_lt_add_right hn N
  have hgood (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hk (n : ℕ) : r (σ n) ∈ (K.chart (σ n)).times :=
    (hgood n).1.2.1.1 (interior_subset (hgood n).1.1.1)
  have hl (n : ℕ) : r (σ n) ∈ (L.chart (σ n)).times :=
    (hgood n).1.2.2.1 (interior_subset (hgood n).1.1.2)
  let zs (n : ℕ) := (K.chart (σ n)).toSpaceTime (K.toCarrier (σ n) (ps (n + N)), ⟨r (σ n), hk n⟩)
  have hnt : (K.lim.times ∩ L.lim.times).Nontrivial := by
    obtain ⟨a, b, hab, hsub⟩ := (isOpen_interior.inter isOpen_interior).exists_Ioo_subset
      ⟨t, hK, hL⟩
    obtain ⟨x, hax, hxb⟩ := exists_between hab
    obtain ⟨y, hxy, hyb⟩ := exists_between hxb
    have hinc := inter_subset_inter (interior_subset (s := K.lim.times))
      (interior_subset (s := L.lim.times))
    exact ⟨x, hinc (hsub ⟨hax, hxb⟩), y, hinc (hsub ⟨hax.trans hxy, hyb⟩), hxy.ne⟩
  apply (K.comp hσ).within_limit_unique_of_setting (hS.comp_strictMono hσ) (L.comp hσ)
    p q t (interior_subset hK) (interior_subset hL) hnt zs
  · apply (K.converges_iff σ hσ p ⟨t, interior_subset hK⟩ zs).mpr
    exact ⟨fun n => (ps (n + N), r (σ n)), Eventually.of_forall
      (fun n => ⟨hk n, interior_subset (hgood n).1.1.1, rfl⟩),
      (hp.comp (tendsto_add_atTop_nat N)).prodMk_nhds (hr.comp hσ.tendsto_atTop)⟩
  · apply (L.converges_iff σ hσ q ⟨t, interior_subset hL⟩ zs).mpr
    refine ⟨fun n => (qs (n + N), r (σ n)), Eventually.of_forall (fun n => ?_),
      (hq.comp (tendsto_add_atTop_nat N)).prodMk_nhds (hr.comp hσ.tendsto_atTop)⟩
    have heq : B.chartPointAt K (σ n) (r (σ n)) (ps (n+N)) =
        B.chartPointAt L (σ n) (r (σ n)) (qs (n+N)) := (hgood n).2
    rw [B.chartPointAt_of_mem K _ (hk n), B.chartPointAt_of_mem L _ (hl n)] at heq
    exact ⟨hl n, interior_subset (hgood n).1.1.2, congrArg (SpaceTime.mk _) (Subtype.ext heq.symm)⟩

/-- Disjoint compact cores in the limiting slice have disjoint physical images
at all sufficiently late stages, including at non-retained moving times. -/
theorem eventually_disjoint_physical_chart_cores
    (hS : Setting (B.subsequencePairs ρ) C J H) {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    (hL : t ∈ interior L.lim.times) {T : Set K.lim.Carrier} {Z : Set L.lim.Carrier}
    (hT : IsCompact T) (hZ : IsCompact Z)
    (hdis : Disjoint (K.lim.slice ⟨t, interior_subset hK⟩ '' T)
      (L.lim.slice ⟨t, interior_subset hL⟩ '' Z)) :
    ∀ᶠ n in atTop, Disjoint (B.chartPointAt K n (r n) '' T) (B.chartPointAt L n (r n) '' Z) := by
  classical
  let : SecondCountableTopology K.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (Euc K.lim.dim) K.lim.Carrier
  let : SecondCountableTopology L.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (Euc L.lim.dim) L.lim.Carrier
  by_contra! hbad
  obtain ⟨κ, hκ, hκb⟩ := extraction_of_frequently_atTop hbad
  have hn (n : ℕ) : ∃ p ∈ T, ∃ q ∈ Z,
      B.chartPointAt K (κ n) (r (κ n)) p = B.chartPointAt L (κ n) (r (κ n)) q := by
    obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, he⟩ := Set.not_disjoint_iff.mp (hκb n)
    exact ⟨p, hp, q, hq, he.symm⟩
  choose ps hps qs hqs he using hn
  obtain ⟨p, hp, σ, hσ, hs⟩ := hT.isSeqCompact hps
  obtain ⟨q, hq, θ, hθ, ht⟩ := hZ.isSeqCompact (fun n => hqs (σ n))
  have hh := B.toSpaceTime_eq_of_tendsto_physical_chart_points K L hS hr hK hL
    (hκ.comp (hσ.comp hθ)) (hs.comp hθ.tendsto_atTop) ht
    (Eventually.of_forall fun n => he (σ (θ n)))
  have hv := (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨t, interior_subset hK⟩)
    (y := L.lim.slice ⟨t, interior_subset hL⟩ q) hh).2
  exact Set.disjoint_left.mp hdis (mem_image_of_mem _ hp) ⟨q, hq, hv.symm⟩

end BryantBlueprint.PhysicalSourceSlabs
