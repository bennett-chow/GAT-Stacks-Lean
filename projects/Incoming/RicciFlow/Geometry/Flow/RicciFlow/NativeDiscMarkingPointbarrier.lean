/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfactor

/-! # Uniform speed from two scalar comparisons on the compact carrier -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

/-- Compact affine potential data. Only the background form at T
is required to be positive. The evolving metric is used before T. -/
def nativeDiscPointBarrier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    (b : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (A χ : Form F Y 2) (R : Y → ℝ) (φ v : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) (T : ℝ) : Prop :=
  IsSemipositive11 A ∧ IsReal11 (A + T • χ) ∧ (∀ x, PosAt (A + T • χ) x) ∧
  CanonicalKahlerPotential.IsKahler b ∧ (∀ x, 0 < R x) ∧
  (∃ hR : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun y => Real.log (R y)),
    ∀ (x : Y) (u w : TangentSpace 𝓘(ℝ, F) x),
      χ x ![u, w] = -2 * (ricciFormAt b x u w -
        manifoldDdc J (fun y => Real.log (R y)) hR x ![u, w])) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    (fun p : ℝ × Y => (⟨p.2, (g p.1).inner p.2⟩ : Bundle.TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ)))
    (Ioo 0 T ×ˢ (univ : Set Y)) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × Y => φ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × Y => v p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => φ r x) (v t x) t) ∧
  (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
    canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (φ t) (φ t).contMDiff ∧
    ∀ x, v t x = 2 * Real.log (riemannianVolumeDensity b (g t) x / R x))

/-- No prior tail bound on potential, speed, curvature or metric.
The extension past T is only of the affine background. -/
def nativeDiscMarkingPointbarrierContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [CompactSpace Y] (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T)
    (b : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (A χ : Form F Y 2) (R : Y → ℝ) (φ v : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
    nativeDiscPointBarrier b g A χ R φ v T →
    let D := RealTimeInterval.openInterval 0 T t₀ ht
    let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
    IsSolutionOn S ∧ Continuous R ∧
    ∀ s ∈ Ioo 0 T, ∃ C : ℝ, ∀ t ∈ Ico s T, ∀ x, |v t x| ≤ C

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev Tensor0SBundle
open private frozen_scalar from RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential
open private clock_gauge_ricci clock_metric_pair from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
local notation "II" => 𝓘(ℝ, F)

private lemma beyond_terminal (A χ : Form F Y 2) (T : ℝ) (hT : 0 < T)
    (hA : IsSemipositive11 A) (hr : IsReal11 (A + T • χ)) (hp : ∀ x, PosAt (A + T • χ) x)
    [CompactSpace Y] :
    ∃ k : ℝ, T < k ∧ ∀ x, SemiposAt (A + k • χ) x := by
  let B := A + T • χ
  let b := metricOfPositiveReal11Form J B canonicalRealTangentJ_sq hr hp
  have hb := metricOfPositiveReal11Form_J_isometry J B canonicalRealTangentJ_sq hr hp
  obtain ⟨C, hC, _, h⟩ := CompactMixedSquareBound.exists_compact_real11_domination
    b hb A hA.1 isCompact_univ (fun x hx => (hx (mem_univ x)).elim)
  refine ⟨T + T / C, lt_add_of_pos_right T (div_pos hT hC), ?_⟩
  intro x u
  let e := ![u, J x u]
  have he : canonicalFundamentalForm b x e = B x e := by
    unfold e
    rw [canonicalFundamentalForm_apply b hb, hb]
    exact metricOfPositiveReal11Form_inner J B canonicalRealTangentJ_sq hr hp x u u
  have hB : 0 ≤ B x e := by
    rw [← he]
    unfold e
    rw [canonicalFundamentalForm_apply b hb, hb]
    exact metric_inner_self_nonneg b x u
  have h₁ := h.2 x u
  simp only [sub_eq_add_neg] at h₁
  change 0 ≤ C * canonicalFundamentalForm b x e + (-1 : ℝ) * A x e at h₁
  rw [he] at h₁
  change 0 ≤ A x e + T * χ x e at hB
  change 0 ≤ C * (A x e + T * χ x e) + (-1 : ℝ) * A x e at h₁
  change 0 ≤ A x e + (T + T / C) * χ x e
  apply nonneg_of_mul_nonneg_left _ hC
  have hc := congrArg (fun r => r * χ x e) (div_mul_cancel₀ T hC.ne')
  linarith only [hB, h₁, hc]

variable [T2Space Y] [CompactSpace Y]
variable {A χ : Form F Y 2} {b : SmoothRiemannianMetric 𝓘(ℝ, F) Y}
variable {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y} {φ v : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯}
variable {R : Y → ℝ} {T : ℝ}

private lemma barrier_contact (hp : nativeDiscPointBarrier b g A χ R φ v T)
    (k : ℝ) (hk : ∀ x, SemiposAt (A + k • χ) x) (t : ℝ) (ht : t ∈ Ioo 0 T)
    (x : Y) (c : ℝ)
    (hf : ContMDiff II 𝓘(ℝ) ∞ (fun y => -φ t y + (t - k) * v t y + c))
    (hm : ∀ u : TangentSpace II x, manifoldDdc J _ hf x ![u, J x u] ≤ 0) :
    2 * (k - t) * metricScalarAt (I := II) (g t) x ≤ (Module.finrank ℝ F : ℝ) := by
  obtain ⟨_, _, _, hb, hr, ⟨hR, hχ⟩, _, _, _, _, hg⟩ := hp
  obtain ⟨hK, hω, hw⟩ := hg t ht
  let e := smoothOrthoFrameBasis (g t) x
  have ho : ∀ i j, (g t).inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal (g t) x i j
  rw [frozen_scalar (g t) x e ho, Finset.mul_sum]
  have he : (Module.finrank ℝ F : ℝ) = ∑ _i : Fin (Module.finrank ℝ F), (1 : ℝ) := by simp
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  let u := e i
  let Q := fun B : Form F Y 2 => B x ![u, J x u]
  have h₀ : Q A + k * Q χ ≥ 0 := hk x u
  have h₁ : Q A + t * Q χ + Q (manifoldDdc J (φ t) (φ t).contMDiff) = 1 := by
    change Q (A + t • χ + manifoldDdc J (φ t) (φ t).contMDiff) = 1
    rw [← hω]
    exact (clock_metric_pair (g t) hK x u u).symm.trans ((ho i i).trans (ite_eq_left rfl))
  have h₂ : Q χ + Q (manifoldDdc J (v t) (v t).contMDiff) =
      -2 * metricRicciAt (g t) x (vec2 u u) := by
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact clock_gauge_ricci b (g t) χ R hR (v t) hb hr hχ hK hw x u u
  have hn : ContMDiff II 𝓘(ℝ) ∞ ((-1 : ℝ) • ⇑(φ t)) := by
    rw [neg_one_smul]
    exact (φ t).contMDiff.neg
  have h₃ := hm u
  have hlin := manifoldDdc_affine hn (v t).contMDiff (t - k) c
  simp only [neg_one_smul, Pi.neg_apply] at hlin
  rw [hlin hf] at h₃
  have hneg : manifoldDdc J (-(⇑(φ t))) (φ t).contMDiff.neg =
      (-1 : ℝ) • manifoldDdc J (φ t) (φ t).contMDiff := by
    simpa only [neg_one_smul] using manifoldDdc_smul J (-1 : ℝ) (φ t).contMDiff hn
  rw [hneg] at h₃
  change -1 * Q (manifoldDdc J (φ t) (φ t).contMDiff) +
    (t - k) * Q (manifoldDdc J (v t) (v t).contMDiff) ≤ 0 at h₃
  change 2 * (k - t) * metricRicciAt (g t) x (vec2 u u) ≤ 1
  linarith only [h₀, h₁, h₃, congrArg (fun r => (t - k) * r) h₂]

private lemma barrier_bound (hp : nativeDiscPointBarrier b g A χ R φ v T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 T)
    (S : SolutionOn (I := II) (M := Y) (RealTimeInterval.openInterval 0 T t₀ ht₀))
    (hS : IsSolutionOn S) (he : S.base.metric = g)
    (k : ℝ) (hk : ∀ x, SemiposAt (A + k • χ) x) (s : ℝ) (hs : s ∈ Ioo 0 T) :
    ∃ C : ℝ, ∀ t ∈ Ico s T, ∀ x, (t - k) * v t x - φ t x ≤ C := by
  have hr := hp.2.2.2.2.1
  obtain ⟨hf, hv, hd, hg⟩ := hp.2.2.2.2.2.2.2
  let d := (Module.finrank ℝ F : ℝ) + 1
  let W := fun (r : ℝ) (x : Y) => -φ r x + (r - k) * v r x + -(d * r)
  let D := fun r x => 2 * (k - r) * S.scalar r x - d
  have hw (r : ℝ) : ContMDiff II 𝓘(ℝ) ∞ (W r) :=
    contMDiff_affine (φ r).contMDiff.neg (v r).contMDiff (r - k) (-(d * r))
  have hc : ContinuousOn (fun p : ℝ × Y => W p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    (hf.continuousOn.neg.add ((continuousOn_fst.sub continuousOn_const).mul hv)).add
      (continuousOn_const.mul continuousOn_fst).neg
  have hW (r) (h : r ∈ Ioo 0 T) (x : Y) : HasDerivAt (fun a => W a x) (D r x) r := by
    have hρ := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS b h x
    have hne := (riemannianVolumeDensity_pos b (S.base.metric r) x).ne'
    have h' : HasDerivAt (fun a => v a x) (-2 * S.scalar r x) r := by
      have hh := (((hρ.log hne).sub_const (Real.log (R x))).const_mul 2)
      rw [mul_div_cancel_right₀ _ hne, mul_neg, ← neg_mul] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds h] with a ha
      rw [(hg a ha).2.2, he, Real.log_div (riemannianVolumeDensity_pos _ _ _).ne' (hr x).ne']
    have hy := ((hd r h x).neg.add (((hasDerivAt_id' r).sub_const k).mul h')).add
      ((hasDerivAt_id' r).const_mul d).neg
    exact hy.congr_deriv (by unfold D; ring)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hw s).continuous.continuousOn
  refine ⟨C + d * T, ?_⟩
  intro t ht x
  have ht' : Icc s t ⊆ Ioo 0 T := Icc_subset_Ioo hs.1 ht.2
  have h₀ (y : Y) : W s y ≤ C := (le_abs_self _).trans (hC y (mem_univ y))
  have hmax : W t x ≤ C := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      exact h₀ x
    by_contra! hbad
    obtain ⟨r, hr', y, _, hder, hess⟩ := complex_first_contact F Y W hw D s t h
      (hc.mono (prod_mono_left ht'))
      (fun a ha z => (hW a (ht' (Ioc_subset_Icc_self ha)) z).hasDerivWithinAt)
      ⟨t, ⟨h.le, le_rfl⟩, x, fun y => (h₀ y).trans_lt hbad⟩
    have hle := barrier_contact hp k hk r (ht' (Ioc_subset_Icc_self hr')) y
      (-(d * r)) (hw r) hess
    change 0 ≤ 2 * (k - r) * metricScalarAt (S.base.metric r) y - d at hder
    rw [he] at hder
    unfold d at hder
    linarith only [hle, hder]
  have hd' : 0 ≤ d := by unfold d; positivity
  unfold W at hmax
  linarith only [hmax, mul_le_mul_of_nonneg_left ht.2.le hd']

private lemma two_barriers {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f w : ℝ → X → ℝ) (s T k C D : ℝ) (hs : s ∈ Ioo 0 T) (hk : T < k)
    (hf : Continuous (f s))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (w t x) t)
    (h₀ : ∀ t ∈ Ico s T, ∀ x, (t - 0) * w t x - f t x ≤ C)
    (h₁ : ∀ t ∈ Ico s T, ∀ x, (t - k) * w t x - f t x ≤ D) :
    ∃ B : ℝ, ∀ t ∈ Ico s T, ∀ x, |w t x| ≤ B := by
  let H := fun (x : X) (t : ℝ) => (f t x + C) / t
  have hm (x : X) : AntitoneOn (H x) (Ico s T) := by
    let G := fun t => (w t x * t - (f t x + C) * 1) / t ^ 2
    have hG (t) (ht : t ∈ Ico s T) : HasDerivAt (H x) (G t) t :=
      ((hd t ⟨hs.1.trans_le ht.1, ht.2⟩ x).add_const C).div (hasDerivAt_id' t)
        (hs.1.trans_le ht.1).ne'
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := G) (convex_Ico _ _)
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h₀ t (interior_subset ht) x])
      (sq_nonneg _)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hf.add continuous_const).div_const s : Continuous (fun x => H x s)).continuousOn
  let L := |B| * T + |C| + |D|
  have hL : 0 ≤ L := add_nonneg
    (add_nonneg (mul_nonneg (abs_nonneg _) (hs.1.trans hs.2).le) (abs_nonneg _)) (abs_nonneg _)
  refine ⟨max B (L / (k - T)), ?_⟩
  intro t ht x
  have ht' := hs.1.trans_le ht.1
  have hupper : H x t ≤ B := (hm x ⟨le_rfl, hs.2⟩ ht ht.1).trans
    ((le_abs_self _).trans (hB x (mem_univ x)))
  have hb : f t x + C ≤ B * t := (div_le_iff₀ ht').mp hupper
  apply abs_le.mpr
  constructor
  · have hl : (k - t) * (-w t x) ≤ L := by
      unfold L
      linarith only [h₁ t ht x, hb, neg_le_abs C, le_abs_self D,
        mul_le_mul_of_nonneg_right (le_abs_self B) ht'.le,
        mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg B)]
    have ha : -w t x ≤ L / (k - t) := (le_div_iff₀ (sub_pos.mpr (ht.2.trans hk))).mpr
      ((mul_comm _ _).le.trans hl)
    have hc : -w t x ≤ L / (k - T) := ha.trans
      (div_le_div_of_nonneg_left hL (sub_pos.mpr hk) (sub_le_sub_left ht.2.le k))
    linarith only [hc, le_max_right B (L / (k - T))]
  apply le_trans _ (le_max_left B _)
  exact le_of_mul_le_mul_right (by linarith only [h₀ t ht x, hb]) ht'

/-- Test both affine expressions with a strict time penalty.
The first controls the shifted potential divided by time.
The second leaves a positive denominator at the final clock. -/
theorem native_disc_marking_pointbarrier : nativeDiscMarkingPointbarrierContract := by
  intro F _ _ _ Y _ _ _ _ _ T t₀ ht b g A χ R φ v hp D S
  have hdata := hp
  obtain ⟨hA, hr, hpos, hb, hR, ⟨hl, hχ⟩, hj, hf, _, hd, hg⟩ := hp
  have hS : IsSolutionOn S := native_disc_clock_solution b g A χ R hl φ v T t₀ ht
    hb hR hχ hj hf hd hg
  refine ⟨hS, ?_, ?_⟩
  · exact (Real.continuous_exp.comp hl.continuous).congr (fun x => Real.exp_log (hR x))
  obtain ⟨k, hk, hk'⟩ := beyond_terminal A χ T (ht.1.trans ht.2) hA hr hpos
  intro s hs
  have h₀ : ∀ x, SemiposAt (A + (0 : ℝ) • χ) x := by
    rw [zero_smul, add_zero]
    exact hA.2
  obtain ⟨C, hc⟩ := barrier_bound hdata t₀ ht S hS rfl 0 h₀ s hs
  obtain ⟨B, hB⟩ := barrier_bound hdata t₀ ht S hS rfl k hk' s hs
  exact two_barriers (fun t => φ t) (fun t => v t) s T k C B hs hk
    (φ s).contMDiff.continuous hd hc hB

end DifferentialGeometry.PDE.RicciFlow
end
