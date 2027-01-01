/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRebasedRowProvenance
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows

/-! # Closed zoom presentations with a chosen-pole entropy floor

Only the original entropy at the exact age of the normalized unit test
is required. The actual rows, poles and clocks are retained. The conclusion
has a unit-pole floor, with no all-centers entropy assertion.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The unit entropy after parabolic scaling uses only the same original
pole at the exact original age, rather than an all-centers estimate. -/
theorem closed_rescaled_kernel_unit_lower_of_pole_anchor
    {a b L : ℝ} (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (Icc a b)) (c : ℝ) (hc : 0 < c) (pole : ℝ) (n : ℕ)
    (hwindow : MapsTo (fun s : ℝ => pole + s / c)
      (closedPoleSlab n 0 (le_refl 0)).carrier (Icc a b)) (x : N)
    (hN : L ≤ pointedNashEntropy g
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
      (pole - 1 / c) pole x) :
    let G := rescaledMetricFamily g c hc pole
    let hG := closed_rescaled_ricciFlowOn g hg c hc pole n hwindow
    L ≤ pointedNashEntropy G
      (heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth) (-1) 0 x := by
  have hs : (-1 : ℝ) ∈ (closedPoleSlab n 0 (le_refl 0)).carrier := by
    change -((n : ℝ) + 1) ≤ -1 ∧ -1 ≤ 0
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : (0 : ℝ) ∈ (closedPoleSlab n 0 (le_refl 0)).carrier := by
    change -((n : ℝ) + 1) ≤ 0 ∧ 0 ≤ 0
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  dsimp only
  rw [closed_rescaled_kernel_nash_eq g hg c hc pole n hwindow hs ht (by norm_num)]
  simpa only [zero_div, add_zero, neg_div, sub_eq_add_neg] using hN

/-- Build an exact closed presentation of a supplied fixed zoom limit from
the entropy floor at its chosen original poles and its unit original age. -/
theorem exists_rebased_closed_presentation_of_pole_entropy_with_original_rows
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    {b : ℝ} (hb : b < h)
    (hmem : ∀ i, b ∈ (closedPoleSlab (P.depth i) h hh).carrier)
    (z : ∀ i, (P.poleRows (some i)).flow.Slice ⟨b, hmem i⟩)
    (c : ℝ≥0) [NeZero c]
    (hN : ∀ᶠ i in atTop, L ≤ pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
        (P.ricciFlow i).locallySmooth) (b - 1 / (c : ℝ) ^ 2) b (z i).val)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    let X := fun i => (P.poleRows (some i)).flow.rescaledPointedPair
      ⟨b, hmem i⟩ (z i) c
    ∀ {A : Set ℝ} (C : Correspondence.{u, v} (fun o => (varyingFamily X T o).flow) A),
      ConvergesWithinOnCompacts (varyingFamily X T) C ∅ →
      ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L T,
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k,
          MapsTo (fun t : ℝ => b + t / (c : ℝ) ^ 2)
            (closedPoleSlab k 0 (le_refl 0)).carrier
            (closedPoleSlab (P.depth (σ k)) h hh).carrier ∧ S.depth k = k ∧
          S.metric k = rescaledMetricFamily (P.metric (σ k)) ((c : ℝ) ^ 2)
            (sq_scale_pos (c := c)) b ∧ S.pole k = (z (σ k)).val := by
  intro X A C hC
  let w := fun k => (closedPoleSlab k 0 (le_refl 0)).carrier
  let clk := fun s : ℝ => b + s / (c : ℝ) ^ 2
  have hc := sq_scale_pos (c := c)
  have hd : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hevent (k : ℕ) : ∀ᶠ i in atTop, MapsTo clk (w k)
      (closedPoleSlab (P.depth i) h hh).carrier ∧
      L ≤ pointedNashEntropy (P.metric i)
        (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
          (P.ricciFlow i).locallySmooth) (b - 1 / (c : ℝ) ^ 2) b (z i).val := by
    filter_upwards [hN, hd.eventually
      (eventually_gt_atTop (-(clk (-((k : ℝ) + 1)))))] with i hi hdepth
    refine ⟨?_, hi⟩
    intro s hs
    have hlow := div_le_div_of_nonneg_right hs.1 hc.le
    have hhigh := div_nonpos_of_nonpos_of_nonneg hs.2 hc.le
    change -((P.depth i : ℝ) + 1) ≤ b + s / (c : ℝ) ^ 2 ∧
      b + s / (c : ℝ) ^ 2 ≤ h
    change -(b + -((k : ℝ) + 1) / (c : ℝ) ^ 2) < (P.depth i : ℝ) at hdepth
    constructor <;> linarith
  obtain ⟨σ, hσ, hdata⟩ := extraction_forall_of_eventually hevent
  let G := fun k => rescaledMetricFamily (P.metric (σ k)) ((c : ℝ) ^ 2) hc b
  let hG := fun k => closed_rescaled_ricciFlowOn (P.metric (σ k)) (P.ricciFlow (σ k))
    ((c : ℝ) ^ 2) hc b k (hdata k).1
  let pole := fun k => (z (σ k)).val
  let rows := fun k => closedPoleHeatPair (le_refl 0) k (G k) (hG k) (pole k)
  let incl := fun k => rebasedClosed_integerWindow_subset hh (P.depth (σ k)) (P.metric (σ k))
    (P.ricciFlow (σ k)) (P.pole (σ k)) ⟨b, hmem (σ k)⟩ c k (hdata k).1
  let equiv := fun k => rebasedClosed_integerPairIsometry hh (P.depth (σ k)) (P.metric (σ k))
    (P.ricciFlow (σ k)) (P.pole (σ k)) ⟨b, hmem (σ k)⟩ (z (σ k)) c k (hdata k).1 hb
  obtain ⟨D, _, _, _, hD⟩ := exists_closed_window_convergence_of_isometric_rows X T
    ordConnected_Iic C hC σ hσ.tendsto_atTop incl rows equiv
      eventually_Icc_subset_zero_integer_window
  let S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L T := {
    depth := id
    depth_tendsto := tendsto_id
    metric := G
    ricciFlow := hG
    pole := pole
    comparison := D
    converges := hD
    entropy := Eventually.of_forall fun k => by
      simpa only [zero_sub, neg_one_mul] using
        (closed_rescaled_kernel_unit_lower_of_pole_anchor (P.metric (σ k))
          (P.ricciFlow (σ k)) ((c : ℝ) ^ 2) hc b k (hdata k).1 (pole k) (hdata k).2) }
  exact ⟨S, σ, hσ, fun k => ⟨(hdata k).1, rfl, rfl, rfl⟩⟩

/-- The same literal rows retain their almost-selfsimilar tests after
normalization. The entropy input concerns only their chosen original poles. -/
theorem exists_rebased_selfsimilar_closed_presentation_of_pole_entropy_with_original_rows
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    {b : ℝ} (hb : b < h)
    (hmem : ∀ i, b ∈ (closedPoleSlab (P.depth i) h hh).carrier)
    (z : ∀ i, (P.poleRows (some i)).flow.Slice ⟨b, hmem i⟩)
    (c : ℝ≥0) [NeZero c]
    (hN : ∀ᶠ i in atTop, L ≤ pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
        (P.ricciFlow i).locallySmooth) (b - 1 / (c : ℝ) ^ 2) b (z i).val)
    {ε : ℝ}
    (hs : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i b (z i).val ε (c : ℝ)⁻¹)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    let X := fun i => (P.poleRows (some i)).flow.rescaledPointedPair
      ⟨b, hmem i⟩ (z i) c
    ∀ {A : Set ℝ} (C : Correspondence.{u, v} (fun o => (varyingFamily X T o).flow) A),
      ConvergesWithinOnCompacts (varyingFamily X T) C ∅ →
      ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L T,
        ∃ σ : ℕ → ℕ, StrictMono σ ∧
          (∀ k, MapsTo (fun t : ℝ => b + t / (c : ℝ) ^ 2)
            (closedPoleSlab k 0 (le_refl 0)).carrier
            (closedPoleSlab (P.depth (σ k)) h hh).carrier ∧ S.depth k = k ∧
            S.metric k = rescaledMetricFamily (P.metric (σ k)) ((c : ℝ) ^ 2)
              (sq_scale_pos (c := c)) b ∧ S.pole k = (z (σ k)).val) ∧
          ∀ᶠ i in atTop, S.rowAlmostSelfsimilar i 0 (S.pole i) ε 1 := by
  intro X A C hC
  obtain ⟨S, σ, hσ, hrows⟩ :=
    exists_rebased_closed_presentation_of_pole_entropy_with_original_rows
      P hb hmem z c hN T C hC
  refine ⟨S, σ, hσ, hrows, ?_⟩
  have hind := eventually_Icc_subset_zero_integer_window (splittingStart 0 ε 1) 0
    (fun _ ht => ht.2)
  filter_upwards [hσ.tendsto_atTop.eventually hs, hind] with k hgood hwin
  obtain ⟨hw, hd, hm, hp⟩ := hrows k
  have hw' : MapsTo (fun t : ℝ => b + t / (((c : ℝ)⁻¹)⁻¹ ^ 2))
      (closedPoleSlab k 0 (le_refl 0)).carrier
      (closedPoleSlab (P.depth (σ k)) h hh).carrier := by
    simpa only [inv_inv] using hw
  have Hu := ClosedNoncollapsedLimitPresentation.rowAlmostSelfsimilar.unit_on_integer_slab
    P (σ k) (z (σ k)).val hgood k hw' hwin
  let test (n : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (hg : IsRicciFlowOn g (closedPoleSlab n 0 (le_refl 0)).carrier) (x : N) :=
    IsAlmostSelfsimilar
      ({ base.metric := g } : DifferentialGeometry.PDE.RicciFlow.SolutionOn
        (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab n 0 (le_refl 0)))
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) 0 ε 1 x
  have transfer {n m : ℕ} {g g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {x x' : N}
      {hg : IsRicciFlowOn g (closedPoleSlab n 0 (le_refl 0)).carrier}
      {hg' : IsRicciFlowOn g' (closedPoleSlab m 0 (le_refl 0)).carrier}
      (hn : n = m) (hmetric : g = g') (hpole : x = x') :
      test m g' hg' x' → test n g hg x := by
    subst m
    subst g'
    subst x'
    exact id
  have hmetric : S.metric k = rescaledMetricFamily (P.metric (σ k))
      (((c : ℝ)⁻¹)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hgood.radius_pos)) b := by
    rw [hm]
    congr 1
    exact (congrArg (fun r : ℝ => r ^ 2) (inv_inv (c : ℝ))).symm
  exact transfer (hg := S.ricciFlow k) (hg' := closed_rescaled_ricciFlowOn
    (P.metric (σ k)) (P.ricciFlow (σ k)) (((c : ℝ)⁻¹)⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr hgood.radius_pos)) b k hw') hd hmetric hp Hu

end RicciFlow.VolumeDichotomy
