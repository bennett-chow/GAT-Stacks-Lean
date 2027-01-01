/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalFamilyPotentialDifferenceContinuousBudgets
import RicciFlow.Analysis.Heat.Evolving.TestLargeBudgetComponents

/-! # Continuous original-family gradient energy on the fixed base band -/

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

/-- The fixed base-band gradient energy has continuous bounds depending only on n, Y and D. -/
theorem exists_continuous_original_family_potentialDifference_base_gradient_energy_bound :
    ∀ (n : ℕ) (hn : 0 < n),
    let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
    let κ := splittingWeightedComparisonGap n (α₀ / 2) α₀ / 2
    ∃ C : C(ℝ × ℝ, ℝ), (∀ x, 1 < C x) ∧
      ∃ δ₀ : C(ℝ × ℝ, ℝ), ∃ hδ₀ : ∀ x, δ₀ x ∈ Ioc (0 : ℝ) (1 / 10),
      ∀ x : ℝ × ℝ,
      let Y := x.1
      let D := x.2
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
        (horder : ∀ i, U i₀ ≤ U i) (_hgap : ∀ i, U i - U i₀ ≤ κ)
        (hsmall : δ ≤ δ₀ x)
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
        have hδ10 : δ ≤ 1 / 10 := hsmall.trans (hδ₀ x).2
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
      Icc (T - 2) (T - 1) ⊆ J.carrier ∧
      ∀ i,
      let g := S.base.metric
      let u := kernelPotentialDifference g K T (U i) 1 (p i₀) (p i)
      let F := fun t => ∫ x, normGradSqFun (g t) (u t) x
        ∂conjugateKernelMeasure g K T (p i₀) t
      IntegrableOn F (Icc (T - 2) (T - 1)) ∧
        (∫ t in (T - 2)..(T - 1), F t) ≤ C x := by
  classical
  intro n hn α₀ κ
  dsimp only
  let X := {z : ℝ × ℝ × ℝ × ℝ //
    z.2.2.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2.2.1 ≤ z.2.2.2}
  let Ω := {r : ℝ // 0 < r}
  let one : Ω := ⟨1, zero_lt_one⟩
  obtain ⟨Cstar, hCstar, d, hd, hfamily⟩ :=
    exists_continuous_original_family_potentialDifference_budgets.{u, v, w, z} n hn
  let Φ : C(ℝ × ℝ, X) :=
    ⟨fun x => ⟨(x.1, x.2, 1, 2), by norm_num⟩,
      (continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).subtype_mk
          (fun _ => by norm_num)⟩
  let C : C(ℝ × ℝ, ℝ) :=
    ⟨fun x => 1 + 2 * Cstar (Φ x),
      continuous_const.add (continuous_const.mul (Cstar.continuous.comp Φ.continuous))⟩
  have hC (x : ℝ × ℝ) : 1 < C x := by
    have hx := hCstar (Φ x)
    change 1 < 1 + 2 * Cstar (Φ x)
    linarith only [hx]
  let δ₀ : C(ℝ × ℝ, ℝ) := d.comp (Φ.prodMk (ContinuousMap.const (ℝ × ℝ) one))
  have hδ₀ : ∀ x, δ₀ x ∈ Ioc (0 : ℝ) (1 / 10) := fun x => hd (Φ x, one)
  refine ⟨C, hC, δ₀, hδ₀, ?_⟩
  intro x E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  intro J S hinterval hregular hflow ι δ U p i₀ h horder hgap hsmall hanchor hD
  have hbase := hfamily (Φ x) one (I := I) hdim S hinterval hregular hflow U p i₀
    h horder (by simpa only [Φ, ContinuousMap.coe_mk, mul_one] using hgap)
    hsmall hanchor hD
  let g := S.base.metric
  let K := intervalHeatKernel g hinterval hflow.metric_local_extension
  let T := U i₀
  let a := splittingStart T δ 1
  have haT : a < T := sub_lt_self T
    (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
  have haU (i : ι) : splittingStart (U i) δ 1 < U i := sub_lt_self (U i)
    (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
  have hslab (i : ι) : Icc a (U i) ⊆ J.carrier := hinterval.out
    ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
  have hKs (i : ι) : IsEvolvingHeatKernel g a (U i) K :=
    isEvolvingHeatKernelOn_intervalHeatKernel g hinterval hflow.metric_local_extension
      a (U i) (haT.trans_le (horder i)) (hslab i)
  have hKbase : IsEvolvingHeatKernel g a T K := hKs i₀
  have hg : MetricFamilyLocallySmoothOn g a T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension (hslab i₀)
  have hav : a ≤ T - 10 := by
    have hδ10 : δ ≤ 1 / 10 := hsmall.trans (hδ₀ x).2
    have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
    norm_num at hinv
    simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
  have has : a ≤ T - 2 := hav.trans (by linarith)
  have hsd : T - 2 ≤ T - 1 := by linarith
  have hdT : T - 1 < T := by linarith
  have htime : Icc (T - 2) (T - 1) ⊆ Icc a T :=
    fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  refine ⟨hbase.1, ?_⟩
  intro i
  let u := kernelPotentialDifference g K T (U i) 1 (p i₀) (p i)
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (T - 2) (T - 1) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn (hKs i) (horder i) le_rfl 1 (p i₀) (p i)).mono
      (prod_mono (fun t ht => ⟨has.trans ht.1,
        lt_min (ht.2.trans_lt hdT) ((ht.2.trans_lt hdT).trans_le (horder i))⟩)
        Subset.rfl)
  have hα : (0 : ℝ) ∈ Icc 0 (α₀ / 4) := by
    refine ⟨le_rfl, ?_⟩
    dsimp only [α₀]
    positivity
  have hb : (∫ t in (T - 2)..(T - 1), ∫ x,
      (T - t)⁻¹ ^ 5 * u t x ^ 8 +
        (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2 +
        deriv (fun r => u r x) t ^ 2 ∂conjugateKernelMeasure g K T (p i₀) t) ≤
          Cstar (Φ x) := by
    simpa only [Φ, ContinuousMap.coe_mk, zero_mul, Real.exp_zero, mul_one] using
      (hbase.2 0 hα i).2.2
  have hG := (test_large_budget_components hKbase hg has hsd hdT le_rfl (p i₀) u hu hb).2.1
  have henergy := integral_gradient_sq_le_of_weighted_fourth_moment hKbase hg
    has hsd hdT le_rfl u hu (p i₀) hG
  have hqc := gradient_norm_sq_continuousOn_family g hmetric u hu
  have hi := (hKbase.continuousOn_conjugate_moving_integral hg haT le_rfl (p i₀)
    htime (fun t x => normGradSqFun (g t) (u t) x) hqc).integrableOn_Icc (μ := volume)
  refine ⟨hi, ?_⟩
  have hlen : (T - 1) - (T - 2) = (1 : ℝ) := by ring
  simpa only [hlen, sub_sub_cancel, C, ContinuousMap.coe_mk] using henergy

end RicciFlow.Bamler.Structure
