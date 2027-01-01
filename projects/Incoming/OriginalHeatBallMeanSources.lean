/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBallMean
import OriginalOpenReferenceSources

/-! # A weighted supremum for the same forward heat solution -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- No density, reverse heat solution or uniform bound on the auxiliary
logarithmic costs is needed. The mass budget is a physical L¹ bound. -/
def nativeWeightedHeatMeanContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T q C : ℝ, a < T → 1 < q → 0 < C →
    nativeVarianceGeometry S a T →
    (∀ t ∈ Ioo a T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Ico a T, ∀ (u : ℝ → C^∞⟮II, M; ℝ⟯) (F : ℝ),
      nativeInteriorHeat S s T u → 0 ≤ F →
      (∀ b ∈ Ioo s T, ∃ B : ℝ, ∀ t ∈ Ioo s b, ∀ x, u t x ≤ B) →
      (∀ t ∈ Ioo s T, ∀ x, 0 ≤ u t x) →
      (∀ t ∈ Ioo s T, (∫ x, u t x ∂riemannianVolumeMeasure II M (S.family.metric t)) ≤ F) →
      ∀ t ∈ Ioo s T, ∀ x, (t - s) ^ (q / (q - 1)) * u t x ≤ K * F

local notation "Sc" => C^∞⟮II, M; ℝ⟯
variable {D : RealTimeInterval}

omit [PreconnectedSpace M] in
private lemma restart_gradient (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {a s t b T B : ℝ} (hg : nativeVarianceGeometry S a T)
    (hs : a ≤ s) (ht : t ∈ Ioo s b) (hb : b < T)
    {u : ℝ → Sc} (hu : nativeInteriorHeat S s T u)
    (hB : 0 ≤ B) (he : ∀ r ∈ Ioo (s + (t - s) / 2) b, ∀ x, |u r x| ≤ B) :
    ∀ x, (t - s) * normGradSqFun (S.family.metric t) (u t) x ≤ B ^ 2 - u t x ^ 2 := by
  let m := s + (t - s) / 2
  have hm : m ∈ Ioo s t := by
    unfold m
    constructor <;> linarith [ht.1]
  have hi : Ioo m b ⊆ Ioo s T := Ioo_subset_Ioo hm.1.le hb.le
  have hj : nativeVarianceGeometry S m b :=
    ⟨(Ioo_subset_Ioo (hs.trans hm.1.le) hb.le).trans hg.1,
      fun r w hr => fun h hw => hg.2 r w ((hs.trans hm.1.le).trans_lt hr) h (hw.trans hb)⟩
  have hu' : nativeInteriorHeat S m b u :=
    ⟨hu.1.mono (prod_mono hi Subset.rfl), fun r hr => hu.2 _ (hi hr)⟩
  let v : ℝ → Sc := fun _ => ContMDiffMap.const (B ^ 2)
  have hv : nativeInteriorHeat S m b v := by
    refine ⟨contMDiffOn_const, ?_⟩
    intro r _ y
    unfold v
    rw [Δ_g_const]
    exact hasDerivAt_const r _
  have hsq (r : ℝ) (hr : r ∈ Ioo m b) (x : M) : u r x ^ 2 ≤ v r x := by
    change u r x ^ 2 ≤ B ^ 2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he r hr x) 2
  have h := native_log_variance S hS m b hj u v hu' hv hsq B hB he t ⟨hm.2, ht.2⟩
  rw [show 2 * (t - m) = t - s by unfold m; ring] at h
  exact h

private lemma absorb_radius {c θ τ Z d F w : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (ht : 0 < τ) (hz : 0 ≤ Z)
    (hr : θ * 2 ^ d ≤ 1 / 2)
    (he : c * (θ * Real.sqrt τ) ^ (2 * d) * (w - θ * (Z / ((τ / 2) ^ d))) ≤ F) :
    τ ^ d * w ≤ F / (c * θ ^ (2 * d)) + Z / 2 := by
  have heq : (θ * Real.sqrt τ) ^ (2 * d) = θ ^ (2 * d) * τ ^ d := by
    rw [Real.mul_rpow hθ.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le, show (1 : ℝ) / 2 * (2 * d) = d by ring]
  have hmul : τ ^ d * (θ * (Z / ((τ / 2) ^ d))) = θ * 2 ^ d * Z := by
    rw [Real.div_rpow ht.le (by norm_num)]
    field_simp
  rw [heq, ← mul_assoc c, mul_assoc, mul_sub (τ ^ d), hmul] at he
  have hx := (le_div_iff₀' (by positivity : 0 < c * θ ^ (2 * d))).mpr he
  linarith only [hx, mul_le_mul_of_nonneg_right hr hz]

private lemma proper_weight_bound {Y : Type*} {s b d A : ℝ} (hsb : s < b) (hd : 0 < d) (ha : 0 ≤ A)
    (u : ℝ → Y → ℝ) (hb : ∃ B : ℝ, ∀ t ∈ Ioo s b, ∀ x, u t x ≤ B)
    (hstep : ∀ Z : ℝ, 0 ≤ Z → (∀ t ∈ Ioo s b, ∀ x, (t - s) ^ d * u t x ≤ Z) →
      ∀ t ∈ Ioo s b, ∀ x, (t - s) ^ d * u t x ≤ A + Z / 2) :
    ∀ t ∈ Ioo s b, ∀ x, (t - s) ^ d * u t x ≤ 2 * A := by
  obtain ⟨B, hB⟩ := hb
  let R := insert 0 {v : ℝ | ∃ t ∈ Ioo s b, ∃ x, v = (t - s) ^ d * u t x}
  have hr : BddAbove R := by
    refine ⟨(b - s) ^ d * |B|, ?_⟩
    rintro v (hv | ⟨t, ht, x, rfl⟩)
    · subst v
      exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hsb.le) _) (abs_nonneg _)
    have ht' := sub_nonneg.mpr ht.1.le
    exact mul_le_mul_of_nonneg_left ((hB t ht x).trans (le_abs_self _))
      (Real.rpow_nonneg ht' _) |>.trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht' (sub_le_sub_right ht.2.le _) hd.le)
        (abs_nonneg _))
  have h0 : (0 : ℝ) ∈ R := mem_insert _ _
  have hz := le_csSup hr h0
  have hZ (t : ℝ) (ht : t ∈ Ioo s b) (x : Y) : (t - s) ^ d * u t x ≤ sSup R :=
    le_csSup hr (mem_insert_of_mem 0 ⟨t, ht, x, rfl⟩)
  have htop : sSup R ≤ A + sSup R / 2 := by
    refine csSup_le ⟨0, h0⟩ ?_
    rintro v (hv | ⟨t, ht, x, rfl⟩)
    · rw [hv]
      positivity
    exact hstep _ hz hZ t ht x
  exact fun t ht x => (hZ t ht x).trans (by linarith only [htop])

/-- Fix the radius fraction before all source clocks. The supremum
is taken only on a proper interval. Its size disappears by absorption. -/
theorem native_weighted_heat_mean (S : SolutionOn (I := II) (M := M) D) :
    nativeWeightedHeatMeanContract S := by
  intro hS a T q C ha hq hC hg hsupp
  let d := q / (q - 1)
  have hd : 0 < d := div_pos (zero_lt_one.trans hq) (sub_pos.mpr hq)
  obtain ⟨c, hc, hmean⟩ := native_heat_ball_mean (E := E) (M := M) q C hq hC
  let θ := min ((1 / 2) / (2 : ℝ) ^ d) (1 / Real.sqrt (T - a))
  have hθ : 0 < θ := by unfold θ; positivity
  have hθd : θ * 2 ^ d ≤ 1 / 2 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hθT : θ * Real.sqrt (T - a) ≤ 1 :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr ha))).mp (min_le_right _ _)
  let k := c * θ ^ (2 * d)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨2 / k, by positivity, ?_⟩
  intro s hs u F hu hF hcap hpos hmass t ht x
  obtain ⟨b, htb, hbt⟩ := exists_between ht.2
  have hsb := ht.1.trans htb
  rw [show 2 / k * F = 2 * (F / k) by ring]
  refine proper_weight_bound hsb hd (div_nonneg hF hk.le) (fun r y => u r y)
    (hcap b ⟨hsb, hbt⟩) ?_ t ⟨ht.1, htb⟩ x
  intro Z hz hZ r hr y
  let τ := r - s
  have htau : 0 < τ := sub_pos.mpr hr.1
  let B := Z / (τ / 2) ^ d
  have hb : 0 ≤ B := by unfold B; positivity
  have hB (w : ℝ) (hw : w ∈ Ioo (s + (r - s) / 2) b) (z : M) : |u w z| ≤ B := by
    have hsw : s < w := by linarith only [hw.1, hr.1]
    have hn := hpos w ⟨hsw, hw.2.trans hbt⟩ z
    rw [abs_of_nonneg hn]
    refine (le_div_iff₀' (by positivity : 0 < (τ / 2) ^ d)).mpr ?_
    have he : τ / 2 ≤ w - s := by unfold τ; linarith only [hw.1]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (half_pos htau).le he hd.le)
      hn).trans (hZ w ⟨hsw, hw.2⟩ z)
  have hgrad := restart_gradient S hS hg hs.1 hr hbt hu hb hB
  have har := hs.1.trans_lt hr.1
  have hrt := hr.2.trans hbt
  obtain ⟨hlog, hl, _⟩ := hg.2 r b har hr.2 hbt
  obtain ⟨_, _, _, _, _, _, hV, _⟩ := hlog.2.2
  have hv := (hV r (left_mem_Icc.mpr hr.2.le)).1
  have hradius : θ * Real.sqrt τ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub hrt.le hs.1)) hθ.le).trans hθT
  have h := hmean S r b hr.2 hl hv (hsupp r ⟨har, hrt⟩) τ θ B (u r) htau hθ hradius hb
    (hpos r ⟨hr.1, hrt⟩) hgrad y
  exact absorb_radius hc hθ htau hz hθd (h.trans (hmass r ⟨hr.1, hrt⟩))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_weighted_heat_mean))

end DifferentialGeometry.PDE.RicciFlow
end
