/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalFamilyPotentialDifferenceWeightedSmallBudget
import RicciFlow.Bamler.Structure.PotentialDifferenceWeightedHigherMoments

/-! # Locally uniform budgets for original potential-difference families -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure
universe u v w z
private local instance {X : Type w} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type w} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- Original family budgets hold uniformly on a neighborhood of the numerical parameters. -/
theorem exists_locally_uniform_original_family_potentialDifference_budgets :
    ∀ (n : ℕ) (hn : 0 < n),
    let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
    let κ := splittingWeightedComparisonGap n (α₀ / 2) α₀ / 2
    let X := {z : ℝ × ℝ × ℝ × ℝ //
      z.2.2.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2.2.1 ≤ z.2.2.2}
    ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ B : ℝ, 0 < B ∧ ∀ («ω» : ℝ), 0 < «ω» →
      ∃ (δbar : ℝ) (hδbar : δbar ∈ Ioc (0 : ℝ) (1 / 10)),
      ∀ y ∈ V,
      let Y := y.1.1
      let D := y.1.2.1
      let θ := y.1.2.2.1
      let L := y.1.2.2.2
      ∀ {E : Type u} {H : Type v} {M : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (hdim : Module.finrank ℝ E = n),
      letI : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
      (hinterval : OrdConnected J.carrier) (_hregular : interior J.carrier ⊆ J.regular)
      (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier),
      let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
      let hK := isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hinterval
        hflow.metric_local_extension
      ∀ {ι : Type z} {δ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι)
        (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
        (horder : ∀ i, U i₀ ≤ U i) (_hgap : ∀ i, U i - U i₀ ≤ κ * θ)
        (hsmall : δ ≤ δbar)
        (_hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i)),
      let T := U i₀
      let a := splittingStart T δ 1
      let haT : a < T := sub_lt_self T
        (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
      let haU : ∀ i, splittingStart (U i) δ 1 < U i := fun i => sub_lt_self (U i)
        (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
      let hslab : ∀ i, Icc a (U i) ⊆ J.carrier := fun i => hinterval.out
        ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
      let hKs := fun i => hK a (U i) (haT.trans_le (horder i)) (hslab i)
      let hav : a ≤ T - 10 := by
        have hδ10 : δ ≤ 1 / 10 := hsmall.trans hδbar.2
        have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
        norm_num at hinv
        simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
      let haw : a ≤ T - 1 := hav.trans (by linarith)
      let hwT : T - 1 ≤ T := by linarith
      let hvT : T - 10 ≤ T := by linarith
      (∀ i, (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K (hKs i)
          haw (hwT.trans (horder i)) le_rfl (p i))
        (conjugateKernelProbability S.base.metric K (hKs i)
          hav hvT (horder i) (p i₀))).toReal ≤ D) →
      Icc (T - L) (T - θ) ⊆ J.carrier ∧
      ∀ (α : ℝ), α ∈ Icc (0 : ℝ) (α₀ / 4) → ∀ i,
      let g := S.base.metric
      let u := kernelPotentialDifference g K T (U i) 1 (p i₀) (p i)
      let F := fun t => ∫ x,
        ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| +
          normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)) *
            Real.exp (α * kernelPotential g K t T (p i₀) x)
              ∂conjugateKernelMeasure g K T (p i₀) t
      let G := fun t => ∫ x,
        ((T - t)⁻¹ ^ 5 * (u t x) ^ 8 +
          (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2 +
          (deriv (fun z => u z x) t) ^ 2) *
            Real.exp (α * kernelPotential g K t T (p i₀) x)
              ∂conjugateKernelMeasure g K T (p i₀) t
      (IntegrableOn F (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), F t) ≤ «ω») ∧
      IntegrableOn G (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), G t) ≤ B := by
  intro n hn α₀ κ X x
  let Yc := x.1.1 + 1
  let Dc := x.1.2.1 + 1
  let θc := 3 * x.1.2.2.1 / 4
  let Lc := x.1.2.2.2 + 1
  have hθc : θc ∈ Ioc (0 : ℝ) 1 := by
    dsimp only [θc]
    constructor <;> nlinarith only [x.2.1.1, x.2.1.2]
  have hθLc : θc ≤ Lc := by
    dsimp only [θc, Lc]
    nlinarith only [x.2.1.1, x.2.2]
  let V : Set X := {y | y.1.1 < Yc ∧ y.1.2.1 < Dc ∧
    θc < y.1.2.2.1 ∧ y.1.2.2.1 < 3 * x.1.2.2.1 / 2 ∧ y.1.2.2.2 < Lc}
  have hV : IsOpen V :=
    (isOpen_lt continuous_subtype_val.fst continuous_const).inter
      ((isOpen_lt continuous_subtype_val.snd.fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_subtype_val.snd.snd.fst).inter
          ((isOpen_lt continuous_subtype_val.snd.snd.fst continuous_const).inter
            (isOpen_lt continuous_subtype_val.snd.snd.snd continuous_const))))
  have hxV : x ∈ V := by
    dsimp only [V, Yc, Dc, θc, Lc, mem_ofPred_eq]
    refine ⟨by linarith, by linarith, ?_, ?_, by linarith⟩ <;>
      nlinarith only [x.2.1.1]
  obtain ⟨B, hB, hlarge⟩ :=
    exists_kernelPotentialDifference_weighted_higher_moment_bound.{u, v, w}
      n hn Yc Dc θc Lc hθc hθLc
  refine ⟨V, hV, hxV, B, hB, ?_⟩
  intro «ω» hω
  obtain ⟨δS, hδS, hsmallFamily⟩ :=
    exists_original_family_potentialDifference_weighted_small_budget.{u, v, w, z}
      n hn Yc Dc θc Lc «ω» hθc hθLc hω
  let δH := min (splittingWeightedComparisonThreshold n Yc Dc θc Lc (α₀ / 2) α₀)
    (twoPoleInnerBand θc Lc 1 / 2)
  have hδH : 0 < δH := lt_min
    (splittingWeightedComparisonThreshold_pos n Yc Dc Lc (α₀ / 2) α₀ hθc.1)
    (half_pos (twoPoleInnerBand_spec hθc.1 Lc 1).1.1)
  let δbar := min δS δH
  have hδbar : δbar ∈ Ioc (0 : ℝ) (1 / 10) :=
    ⟨lt_min hδS.1 hδH, (min_le_left _ _).trans hδS.2⟩
  refine ⟨δbar, hδbar, ?_⟩
  intro y hy Y D θ L E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  dsimp only
  intro J S hinterval hregular hflow ι δ U p i₀ h horder hgap hsmall hanchor hD
  rcases hy with ⟨hY, hDc, hθlo, hθhi, hLc⟩
  have hδsmall : δ ≤ δS := hsmall.trans (min_le_left _ _)
  have hδlarge : δ ≤ δH := hsmall.trans (min_le_right _ _)
  have hδ10 : δ ≤ 1 / 10 := hsmall.trans hδbar.2
  have hanchorc (i : ι) : -Yc ≤
      pointedNashEntropy S.base.metric
        (intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension)
          (U i - 1) (U i) (p i) :=
    (neg_le_neg hY.le).trans (hanchor i)
  have hgapc (i : ι) : U i - U i₀ ≤
      splittingWeightedComparisonGap n (α₀ / 2) α₀ * θc := by
    have hk := (splittingWeightedComparisonGap_spec n (α₀ / 2) α₀).1
    have hm := mul_le_mul_of_nonneg_left hθhi.le hk.le
    dsimp only [κ, θc] at hgap ⊢
    nlinarith only [hgap i, hm]
  obtain ⟨hcarrier, hsmalli⟩ := hsmallFamily hdim S hinterval hregular hflow U p i₀ h
    horder hgapc hδsmall hanchorc (fun i => (hD i).trans hDc.le)
  let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
  let g := S.base.metric
  let T := U i₀
  let a := splittingStart T δ 1
  have hsub : Icc (T - L) (T - θ) ⊆ Icc (T - Lc) (T - θc) :=
    Icc_subset_Icc (sub_le_sub_left hLc.le T) (sub_le_sub_left hθlo.le T)
  have hsmallorder : T - L ≤ T - θ := sub_le_sub_left y.2.2 T
  have hlargeorder : T - Lc ≤ T - θc := sub_le_sub_left hθLc T
  have haT : a < T := sub_lt_self T
    (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
  have haU (i : ι) : splittingStart (U i) δ 1 < U i := sub_lt_self (U i)
    (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
  have hslab (i : ι) : Icc a (U i) ⊆ J.carrier := hinterval.out
    ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
  have hKs (i : ι) := isEvolvingHeatKernelOn_intervalHeatKernel g hinterval
    hflow.metric_local_extension a (U i) (haT.trans_le (horder i)) (hslab i)
  have hav : a ≤ T - 10 := by
    have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
    norm_num at hinv
    simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
  have haw : a ≤ T - 1 := hav.trans (by linarith)
  have hwT : T - 1 ≤ T := by linarith
  have hvT : T - 10 ≤ T := by linarith
  have hS := hflow.isSolutionOn_of_ordConnected hinterval haT (hslab i₀)
  have hg (i : ι) :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension (hslab i)
  have hreg (i : ι) : Ioo a (U i) ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans (hslab i))).trans hregular
  refine ⟨hsub.trans hcarrier, ?_⟩
  intro α hα i
  have hbase : (riemannianWassersteinOne (g (T - 1))
      (conjugateKernelProbability g K (hKs i) haw hwT (horder i) (p i₀))
      (conjugateKernelProbability g K (hKs i) hav hvT (horder i) (p i₀))).toReal
        ≤ Dc := (hD i₀).trans hDc.le
  have hαhalf : α / 2 ∈ Icc (0 : ℝ) (α₀ / 4) :=
    ⟨div_nonneg hα.1 (by norm_num), (div_le_self hα.1 (by norm_num)).trans hα.2⟩
  have hh := hlarge (I := I) (α := α / 2) hdim S (h i₀) (h i) hS (hKs i) (hg i)
    (hreg i) (hslab i) le_rfl (horder i) le_rfl (horder i) (hgapc i) hδlarge
    hαhalf (hanchorc i₀) (hanchorc i) hbase ((hD i).trans hDc.le)
  have htwo : 2 * (α / 2) = α := by ring
  simp only [htwo] at hh
  have hs := hsmalli α hα i
  let u := kernelPotentialDifference g K T (U i) 1 (p i₀) (p i)
  let F := fun t => ∫ x,
    ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| +
      normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)) *
        Real.exp (α * kernelPotential g K t T (p i₀) x)
          ∂conjugateKernelMeasure g K T (p i₀) t
  let G := fun t => ∫ x,
    ((T - t)⁻¹ ^ 5 * (u t x) ^ 8 +
      (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2 +
      (deriv (fun z => u z x) t) ^ 2) *
        Real.exp (α * kernelPotential g K t T (p i₀) x)
          ∂conjugateKernelMeasure g K T (p i₀) t
  change IntegrableOn F (Icc (T - Lc) (T - θc)) ∧
    (∫ t in (T - Lc)..(T - θc), F t) ≤ «ω» at hs
  change IntegrableOn G (Icc (T - Lc) (T - θc)) ∧
    (∫ t in (T - Lc)..(T - θc), G t) ≤ B at hh
  change (IntegrableOn F (Icc (T - L) (T - θ)) ∧
    (∫ t in (T - L)..(T - θ), F t) ≤ «ω») ∧
    IntegrableOn G (Icc (T - L) (T - θ)) ∧
    (∫ t in (T - L)..(T - θ), G t) ≤ B
  have hF0 (t : ℝ) : 0 ≤ F t := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (add_nonneg
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _))
      (normSq0S_nonneg _ _ _ _)) (Real.exp_pos _).le
  have hG0 (t : ℝ) (ht : t ∈ Icc (T - Lc) (T - θc)) : 0 ≤ G t := by
    have hage : 0 ≤ T - t := by linarith only [ht.2, hθc.1]
    have hinv : 0 ≤ (T - t)⁻¹ := inv_nonneg.mpr hage
    apply integral_nonneg
    intro x
    exact mul_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (pow_nonneg hinv 5) (by positivity))
      (mul_nonneg hinv (sq_nonneg _))) (sq_nonneg _)) (Real.exp_pos _).le
  have hFae : ∀ᵐ t ∂volume.restrict (Icc (T - Lc) (T - θc)), 0 ≤ F t :=
    Eventually.of_forall hF0
  have hGae : ∀ᵐ t ∂volume.restrict (Icc (T - Lc) (T - θc)), 0 ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hG0 t ht
  have hFle := setIntegral_mono_set hs.1 hFae (Eventually.of_forall hsub)
  have hGle := setIntegral_mono_set hh.1 hGae (Eventually.of_forall hsub)
  rw [intervalIntegral.integral_of_le hlargeorder, ← integral_Icc_eq_integral_Ioc] at hs hh
  refine ⟨⟨hs.1.mono_set hsub, ?_⟩, hh.1.mono_set hsub, ?_⟩
  · rw [intervalIntegral.integral_of_le hsmallorder, ← integral_Icc_eq_integral_Ioc]
    exact hFle.trans hs.2
  · rw [intervalIntegral.integral_of_le hsmallorder, ← integral_Icc_eq_integral_Ioc]
    exact hGle.trans hh.2

end RicciFlow.Bamler.Structure
