/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NearbyCompactLevelRows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicHeatCenterFamily

/-! # Spherical sections of actual nearby tangents at their original heat centers -/
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u


namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


private local instance (s : ℝ) : NeZero (centerLength s) :=
  ⟨NNReal.coe_ne_zero.mp (centerLength_pos s).ne'⟩

private theorem length_of_reciprocal_lag (a : ℝ≥0) (ha : 0 < (a : ℝ)) (h₁ : (a : ℝ) ≤ 1) :
    centerLength (1 / (a : ℝ)^2) = a := by
  apply NNReal.eq
  change (Real.sqrt (max 1 (1 / (a : ℝ)^2)))⁻¹ = (a : ℝ)
  have hsq : (a : ℝ)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) ha.le]
  rw [max_eq_right ((le_div_iff₀ (sq_pos_of_pos ha)).mpr (by simpa using hsq)),
    one_div, Real.sqrt_inv, Real.sqrt_sq ha.le, inv_inv]

private theorem exists_lags_of_tangent {b : P.times} {x : P.flow.Slice b}
    {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (h : P.IsTangentFlowAtInfinity b x V) :
    ∃ v : ℕ → ℝ, Tendsto v atTop atTop ∧
      P.IsTangentFlowAlong b x V (fun n => centerLength (v n)) := by
  obtain ⟨a, hne, ha, ht⟩ := h
  let := hne
  have hpos (n : ℕ) : 0 < (a n : ℝ) := NNReal.coe_pos.mpr (NeZero.pos _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually_le_const zero_lt_one)
  let σ (n : ℕ) := n + N
  have hσ : StrictMono σ := fun i j h => Nat.add_lt_add_right h N
  let v (n : ℕ) := 1 / (a (σ n) : ℝ)^2
  have hsq : Tendsto (fun n => (a (σ n) : ℝ)^2) atTop (𝓝 0) := by
    simpa using (ha.comp hσ.tendsto_atTop).pow 2
  have hv : Tendsto v atTop atTop := by
    simpa only [v, one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hsq,Eventually.of_forall (fun n => sq_pos_of_pos (hpos _))⟩)
  have heq : (fun n => centerLength (v n)) = a ∘ σ :=
    funext fun n => length_of_reciprocal_lag _ (hpos _) (hN _ (Nat.le_add_left _ _))
  have transport (c₁ c₂ : ℕ → ℝ≥0) [∀ n, NeZero (c₁ n)] [∀ n, NeZero (c₂ n)]
      (he : c₁ = c₂) (ht₁ : P.IsTangentFlowAlong b x V c₁) : P.IsTangentFlowAlong b x V c₂ := by
    subst c₂
    exact ht₁
  let : ∀ n, NeZero ((a ∘ σ) n) := fun n => hne (σ n)
  exact ⟨v, hv, transport (a ∘ σ) _ heq.symm (ht.comp_strictMono hσ)⟩

set_option maxHeartbeats 1000000 in
-- The two diagonal indices record distinct tangent limits of the original flow.
include H hB he in
/-- For nearby measured tangents at one fixed pole there is a single physical choice
of heat centers at all earlier times. Each sufficiently late tangent is realized along
a sequence of lags going to infinity, and the actual steady metrics have smoothly
convergent spherical potential levels through those very centers, with all-order
curvature control on a positive parabolic buffer. -/
theorem exists_heat_centered_compact_levels_of_tangents
    (b : Iio (0 : ℝ)) (x : M) (V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hv : ∀ i, P.IsTangentFlowAtInfinity ⟨b, hdom b.2⟩ (e b x) (V i))
    {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
    (hlim : ∀ T : ℝ, 0 < T → Tendsto
      (fun i => modelWindowDistance (V i) (ofConjugateHeatFlowSupport μ) T) atTop (𝓝 0))
    (hQ : (ofConjugateHeatFlowSupport μ).HasSingletonSlice 0)
    (hfut : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous)
    (hH : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hr : IsRoundShrinkingCylinder (ofConjugateHeatFlowSupport μ)) (α : RoundLink) :
    let G := P.flow.restrict hdom
    ∃ z : ∀ s, G.Slice (pastSliceTime b s),
      (∀ s, G.IsHCenter (bamlerHn 4) (pastSliceTime b s) b s.property.le (e b x) (z s)) ∧
      ∀ᶠ i in atTop, ∃ v : ℕ → ℝ, Tendsto v atTop atTop ∧
        P.IsTangentFlowAlong ⟨b, hdom b.2⟩ (e b x) (V i)
          (fun n => centerLength (v n)) ∧
        Nonempty (AnchoredBlowdownStage.BufferedCompactLevelLimit H
          (fun n => physicalBackwardCenter e b z (v n))
          (fun n => (centerLength (v n) : ℝ)) (fun n => centerLength_pos (v n)) α) := by
  classical
  intro G
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  obtain ⟨t,p,l,hl₀,hl,hc⟩ := hB.2
  let := hl₀
  obtain ⟨z,hz,_,hA⟩ := H.exists_parabolic_heat_center_family hB hdom e he t p l hl hc b x
  choose v hv₁ htan using fun i => exists_lags_of_tangent (hv i)
  let d i n := centerLength (v i n)
  have hd (i n : ℕ) : 0 < (d i n : ℝ) := centerLength_pos _
  let : ∀ i n, NeZero (d i n) := fun i n => ⟨NNReal.coe_ne_zero.mp (hd i n).ne'⟩
  have hd₀ (i : ℕ) : Tendsto (fun n => (d i n : ℝ)) atTop (𝓝 0) :=
    tendsto_centerLength.comp (hv₁ i)
  let T (n : ℕ) : ℝ := (n : ℝ) + 1
  let ε (n : ℕ) : ℝ := 1 / (((n + 1 : ℕ) : ℝ) + 1)
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hε' (n : ℕ) : ε n ∈ Ioo (0 : ℝ) 1 := by
    dsimp [ε]
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      exact lt_add_of_pos_left 1 (by positivity)
  choose A hm htrack using fun i n : ℕ => hA (v i n) (T (i+n)) (ε (i+n))
    (by dsimp [T]; positivity) (hε' _) (i+n) ∅ isCompact_empty
  have hlevels := eventually_buffered_compact_level_rows (S := S) hdom H
    (t := t) (z := p) (l := l) (μ := μ) V d hd hd₀ htan hlim
    (fun i n => physicalBackwardCenter e b z (v i n)) (T := T) (ε := ε)
    (order := id) (u := -1) A hT hε tendsto_id
    (by norm_num) hQ hfut hH hr α (C₀ := 2*Real.sqrt (64*(bamlerHn 4 : ℝ))+1)
    (by positivity) hm (fun _ _ => ∅) htrack
  refine ⟨z,hz,?_⟩
  filter_upwards [hlevels] with i hi
  exact ⟨v i, hv₁ i, htan i, hi⟩

end BryantBlueprint.SmoothCylindricalModel
