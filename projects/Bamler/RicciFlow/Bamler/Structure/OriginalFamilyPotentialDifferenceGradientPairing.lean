/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalFamilyPotentialDifferenceContinuousBudgets
import RicciFlow.Bamler.Structure.GradientInnerAlmostConstant

/-!
# Continuous accuracy cutoffs for original gradient pairings

The actual original potential-difference budgets feed the scalar polarization
engine on the base slab. Each test retains its own pole slab and the same
canonical kernel, including the oldest face of the requested closed band.
-/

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

/-- Continuous numerical cutoffs control all actual original-family gradient pairings. -/
theorem exists_continuous_original_family_potentialDifference_gradient_pairing_cutoff :
    ∀ (n : ℕ) (hn : 0 < n),
    let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
    let κ := splittingWeightedComparisonGap n (α₀ / 2) α₀ / 2
    let X := {z : ℝ × ℝ × ℝ × ℝ //
      z.2.2.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2.2.1 ≤ z.2.2.2}
    ∃ δbar : C(X × {η : ℝ // 0 < η}, ℝ),
      ∃ hδbar : ∀ z, δbar z ∈ Ioc (0 : ℝ) (1 / 10),
      ∀ (x : X) (η : {r : ℝ // 0 < r}),
      let Y := x.1.1
      let D := x.1.2.1
      let θ := x.1.2.2.1
      let L := x.1.2.2.2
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
        (hsmall : δ ≤ δbar (x, η))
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
        have hδ10 : δ ≤ 1 / 10 := hsmall.trans (hδbar (x, η)).2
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
      ∃ q : ι → ι → ℝ, ∀ i j,
      let g := S.base.metric
      let u := fun k => kernelPotentialDifference g K T (U k) 1 (p i₀) (p k)
      let ν := fun t => conjugateKernelMeasure g K T (p i₀) t
      let F := fun t x => |(g t).inner x
        (gradFun (g t) (u i t) x) (gradFun (g t) (u j t) x) - q i j|
      IntegrableOn (fun t => ∫ x, (T - t)⁻¹ * F t x ∂ν t) (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), ∫ x, (T - t)⁻¹ * F t x ∂ν t) ≤
          min θ L⁻¹ * η.1 ∧
      IntegrableOn (fun t => ∫ x, F t x ∂ν t) (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), ∫ x, F t x ∂ν t) ≤ η.1 := by
  classical
  intro n hn α₀ κ X
  obtain ⟨C, _, d, hd, hfamily⟩ :=
    exists_continuous_original_family_potentialDifference_budgets.{u, v, w, z} n hn
  let e : X → ℝ := fun x => min x.1.2.2.1 x.1.2.2.2⁻¹
  have hepos (x : X) : 0 < e x :=
    lt_min x.2.1.1 (inv_pos.mpr (x.2.1.1.trans_le x.2.2))
  have hec : Continuous e := by
    have hθ : Continuous (fun x : X => x.1.2.2.1) := by fun_prop
    have hL : Continuous (fun x : X => x.1.2.2.2) := by fun_prop
    exact hθ.min (hL.inv₀ (fun x => (x.2.1.1.trans_le x.2.2).ne'))
  let ρ : X × {r : ℝ // 0 < r} → ℝ := fun z =>
    gradientInnerAlmostConstantThreshold n z.1.1.1 (e z.1) (C z.1) (e z.1 * z.2.1)
  have hρpos (z : X × {r : ℝ // 0 < r}) : 0 < ρ z :=
    gradientInnerAlmostConstantThreshold_pos n _ _ (hepos z.1) (mul_pos (hepos z.1) z.2.2)
  have hρc : Continuous ρ := by
    have hY : Continuous (fun x : X => x.1.1) :=
      continuous_fst.comp continuous_subtype_val
    apply continuous_iff_continuousAt.mpr
    intro z
    apply continuousAt_gradientInnerAlmostConstantThreshold n
    · exact (hY.comp continuous_fst).continuousAt
    · exact (hec.comp continuous_fst).continuousAt
    · exact (C.continuous.comp continuous_fst).continuousAt
    · exact ((hec.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).continuousAt
    · exact (hepos z.1).ne'
  let δbar : C(X × {r : ℝ // 0 < r}, ℝ) :=
    ⟨fun z => min (ρ z) (d (z.1, ⟨ρ z, hρpos z⟩)),
      hρc.min (d.continuous.comp (continuous_fst.prodMk (hρc.subtype_mk hρpos)))⟩
  have hδbar (z : X × {r : ℝ // 0 < r}) : δbar z ∈ Ioc (0 : ℝ) (1 / 10) :=
    ⟨lt_min (hρpos z) (hd _).1, (min_le_right _ _).trans (hd _).2⟩
  refine ⟨δbar, hδbar, ?_⟩
  intro x η Y D θ L E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  dsimp only
  intro J S hinterval hregular hflow ι δ U p i₀ h horder hgap hsmall hanchor hD
  let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
  let r₀ := ρ (x, η)
  have hr₀ : 0 < r₀ := hρpos (x, η)
  have hδr : δ ≤ r₀ := hsmall.trans (min_le_left _ _)
  have hδd : δ ≤ d (x, ⟨r₀, hr₀⟩) := hsmall.trans (min_le_right _ _)
  have hbudgets := hfamily x ⟨r₀, hr₀⟩ (I := I) hdim S hinterval hregular hflow U p i₀
    h horder hgap hδd hanchor hD
  refine ⟨hbudgets.1, ?_⟩
  let T := U i₀
  let a := splittingStart T δ 1
  let u := fun i => kernelPotentialDifference S.base.metric K T (U i) 1 (p i₀) (p i)
  let ν := fun t => conjugateKernelMeasure S.base.metric K T (p i₀) t
  let B := fun w : ℝ → M → ℝ => ∫ t in (T - L)..(T - θ), ∫ y,
    (Real.sqrt (T - t))⁻¹ * |deriv (fun z => w z y) t| +
      normSq0S (S.base.metric t) y 2 (hessTensorAt (S.base.metric t) (w t) y) ∂ν t
  let G := fun w : ℝ → M → ℝ => ∫ t in (T - L)..(T - θ), ∫ y,
    (T - t)⁻¹ ^ 5 * (w t y) ^ 8 +
      (T - t)⁻¹ * (normGradSqFun (S.base.metric t) (w t) y) ^ 2 +
      (deriv (fun z => w z y) t) ^ 2 ∂ν t
  have hα : (0 : ℝ) ∈ Icc 0 (α₀ / 4) := ⟨le_rfl, by dsimp only [α₀]; positivity⟩
  have hbudget (i : ι) : B (u i) ≤ r₀ ∧ G (u i) ≤ C x := by
    have hi := hbudgets.2 0 hα i
    exact ⟨by simpa only [B, u, ν, zero_mul, Real.exp_zero, mul_one] using hi.1.2,
      by simpa only [G, u, ν, zero_mul, Real.exp_zero, mul_one] using hi.2.2⟩
  have hθ : 0 < θ := x.2.1.1
  have hL : 0 < L := hθ.trans_le x.2.2
  have heθ : e x ≤ θ := min_le_left _ _
  have heL : e x ≤ L⁻¹ := min_le_right _ _
  have hLe : L ≤ (e x)⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ (hepos x) heL
  have hr₀cap : r₀ ≤ 1 / 8 := min_le_left _ _
  have hr₀e : r₀ ≤ e x := by
    have h₁ : r₀ ≤ continuousGradientAlmostConstantThreshold n Y (e x) (256 * C x)
        (2 * (e x * η.1)) / 4 := min_le_right _ _
    have h₂ : continuousGradientAlmostConstantThreshold n Y (e x) (256 * C x)
        (2 * (e x * η.1)) ≤ e x / 2 := min_le_left _ _
    linarith only [h₁, h₂, hepos x]
  have hδe : δ ≤ e x := hδr.trans hr₀e
  have haT : a < T := sub_lt_self T
    (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
  have haU (i : ι) : splittingStart (U i) δ 1 < U i := sub_lt_self (U i)
    (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
  have hslab (i : ι) : Icc a (U i) ⊆ J.carrier := hinterval.out
    ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
  have hKs (i : ι) := isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hinterval
    hflow.metric_local_extension a (U i) (haT.trans_le (horder i)) (hslab i)
  have hS := hflow.isSolutionOn_of_ordConnected hinterval haT (hslab i₀)
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn
    hflow.metric_local_extension (hslab i₀)
  have hreg : Ioo a T ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans (hslab i₀))).trans
      hregular
  have haρ : a ≤ splittingStart T r₀ 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (h i₀).epsilon_pos hδr) (sq_nonneg (1 : ℝ))) T
  have hae : a ≤ T - (e x)⁻¹ := by
    simpa only [a, splittingStart, one_pow, mul_one] using
      sub_le_sub_left (inv_anti₀ (h i₀).epsilon_pos hδe) T
  have has : a ≤ T - L := hae.trans (sub_le_sub_left hLe T)
  have hsd : T - L ≤ T - θ := sub_le_sub_left x.2.2 T
  have hdT : T - θ < T := sub_lt_self T hθ
  have hband : Icc (T - L) (T - θ) ⊆
      Icc (splittingStart T (e x) 1) (splittingEnd T (e x) 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    exact Icc_subset_Icc (sub_le_sub_left hLe T) (sub_le_sub_left heθ T)
  have hu (i : ι) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc (T - L) (T - θ) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn (hKs i) (horder i) le_rfl 1 (p i₀) (p i)).mono
      (prod_mono (fun t ht => ⟨has.trans ht.1,
        lt_min (ht.2.trans_lt hdT) ((ht.2.trans_lt hdT).trans_le (horder i))⟩) Subset.rfl)
  have hbase := (h i₀).mono hδr (hr₀cap.trans_lt (by norm_num))
  have hscalar : r₀ ≤ gradientInnerAlmostConstantThreshold (Module.finrank ℝ E) Y
      (e x) (C x) (e x * η.1) := by
    simpa only [hdim] using (le_refl r₀)
  have hp (i j : ι) : ∃ q₀ : ℝ,
      let F := fun t y => |(S.base.metric t).inner y
        (gradFun (S.base.metric t) (u i t) y) (gradFun (S.base.metric t) (u j t) y) - q₀|
      IntegrableOn (fun t => ∫ y, (T - t)⁻¹ * F t y ∂ν t) (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), ∫ y, (T - t)⁻¹ * F t y ∂ν t) ≤ e x * η.1 ∧
      IntegrableOn (fun t => ∫ y, F t y ∂ν t) (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), ∫ y, F t y ∂ν t) ≤ η.1 := by
    obtain ⟨q₀, hwi, hwb, hoi, hob⟩ := hbase.gradient_inner_almost_constant hS (hKs i₀) hg
      haρ le_rfl hreg (hslab i₀) (hepos x) (mul_pos (hepos x) η.2) hscalar
      (by simpa only [SolutionOn.family_metric, one_pow] using hanchor i₀) hsd hband
      (u i) (u j) (hu i) (hu j) (hbudget i).1 (hbudget j).1 (hbudget i).2 (hbudget j).2
    refine ⟨q₀, hwi, hwb, hoi, ?_⟩
    simpa only [SolutionOn.family_metric, one_pow, mul_one, ← mul_assoc,
      inv_mul_cancel₀ (hepos x).ne', one_mul] using hob
  choose q hq using hp
  exact ⟨q, hq⟩

end RicciFlow.Bamler.Structure
