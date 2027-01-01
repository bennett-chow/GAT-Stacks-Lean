/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import RicciFlow.Geometry.Flow.RicciFlow.NativeContactAbsorption

/-! # The compact three direction maximum -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- The component estimate on every compact chart region. The
cutoff must vanish at each point that is not interior. The metric
lengths on the right allow arbitrary vectors, including zero. -/
def nativeAffineBallBound (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (b : Frame) (L : E → ℝ) : Prop :=
  ∀ (V : Set E) (ρ : E → ℝ) (R K : ℝ), IsCompact V → V ⊆ U →
    (∀ z ∈ V, ContDiffAt ℝ ∞ ρ z) → (∀ z ∈ V, ρ z ≠ 0 → V ∈ 𝓝 z) →
    (∀ z ∈ V, ∀ a : E, G z a a = 1 → ‖a‖ ≤ R) → 1 ≤ K →
    (∀ z ∈ V, ∀ e : Frame, Matrix.of (fun i j => G z (e i) (e j)) = 1 →
      nativeContactBounds b e z G L ρ K) →
    ∀ z ∈ V, ∀ a d v : E,
      (ρ z * G z (nativeKahlerGamma G z v d) a) ^ 2 ≤
        nativeTraceCeiling K * (G z a a * G z d d * G z v v)

/-- Derive the compact estimate from the local contact control.
No existence or interior location of a maximizing point is assumed. -/
def nativeAffineBallContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (L : E → ℝ),
    nativePositiveChart U G → nativeFrameCover U G → nativeContactControl U G b L →
    nativeAffineBallBound U G b L

variable [FiniteDimensional ℂ E]
local notation "B" => (E →L[ℝ] E →L[ℝ] ℝ)

omit [FiniteDimensional ℂ E] in
private theorem field_unit (g : B) (u : E) (h : 0 < g u u) :
    ∃ a : E, ∃ t : ℝ, g a a = 1 ∧ u = t • a ∧ t ^ 2 = g u u := by
  let t := Real.sqrt (g u u)
  have ht : 0 < t := Real.sqrt_pos.mpr h
  have ht₂ : t ^ 2 = g u u := Real.sq_sqrt h.le
  refine ⟨t⁻¹ • u, t, ?_, (smul_inv_smul₀ ht.ne' u).symm, ht₂⟩
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← ht₂, sq, ← mul_assoc t⁻¹ t t, inv_mul_cancel₀ ht.ne', one_mul, inv_mul_cancel₀ ht.ne']

omit [FiniteDimensional ℂ E] in
private theorem scale_component (g : B) (Γ : E → E →L[ℝ] E)
    (hs : ∀ a b, Γ a b = Γ b a) (r m : ℝ)
    (hm : ∀ a d v : E, g a a = 1 → g d d = 1 → g v v = 1 →
      (r * g (Γ v d) a) ^ 2 ≤ m)
    (a d v : E) (ha : 0 < g a a) (hd : 0 < g d d) (hv : 0 < g v v) :
    (r * g (Γ v d) a) ^ 2 ≤ m * (g a a * g d d * g v v) := by
  obtain ⟨a', x, hx, eax, tx⟩ := field_unit g a ha
  obtain ⟨d', y, hy, edy, ty⟩ := field_unit g d hd
  obtain ⟨v', z, hz, evz, tz⟩ := field_unit g v hv
  have he : g (Γ v d) a = x * (z * (y * g (Γ v' d') a')) := by
    rw [eax, edy, evz, hs (z • v'), (Γ (y • d')).map_smul, hs (y • d'), (Γ v').map_smul]
    simp only [map_smul, smul_apply, smul_eq_mul]
  rw [he, ← tx, ← ty, ← tz]
  calc
    _ = (r * g (Γ v' d') a') ^ 2 * (x ^ 2 * y ^ 2 * z ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm a' d' v' hx hy hz) (by positivity)

private theorem component_continuous {X : Type*} [TopologicalSpace X]
    (U : Set E) (G : E → B) (h : nativePositiveChart U G)
    (p a d v : X → E) (hp : Continuous p) (ha : Continuous a) (hd : Continuous d)
    (hv : Continuous v) (hu : ∀ x, p x ∈ U) :
    Continuous (fun x => G (p x) (nativeKahlerGamma G (p x) (v x) (d x)) (a x)) := by
  have hf : Continuous (fun x => fderiv ℝ G (p x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (((h.2 _ (hu x)).1.fderiv_right (m := ∞) (by simp)).continuousAt).comp
      hp.continuousAt
  have he (x : X) := (native_kahler_connection E U G h _ (hu x)).2.2.2.2.2
    (v x) (d x) (a x)
  refine Continuous.congr (f := fun x => (fderiv ℝ G (p x) (v x) (d x) (a x) -
    fderiv ℝ G (p x) (Complex.I • v x) (Complex.I • d x) (a x)) / 2) ?_ ?_
  · fun_prop
  · intro x
    linarith only [he x]

private theorem attain_triple (U V : Set E) (G : E → B) (h : nativePositiveChart U G)
    (hc : IsCompact V) (hu : V ⊆ U) (R : ℝ)
    (hr : ∀ z ∈ V, ∀ a : E, G z a a = 1 → ‖a‖ ≤ R)
    (ρ T : E → ℝ) (hρ : ∀ z ∈ V, ContinuousAt ρ z) (ht : ∀ z ∈ V, ContinuousAt T z)
    (A : ℝ) (z : E) (hz : z ∈ V) (a d v : E)
    (ha : G z a a = 1) (hd : G z d d = 1) (hv : G z v v = 1) :
    let f := fun p u w t => (ρ p * G p (nativeKahlerGamma G p t w) u) ^ 2 + A * T p
    ∃ y ∈ V, ∃ u w t : E, G y u u = 1 ∧ G y w w = 1 ∧ G y t t = 1 ∧
      ∀ q ∈ V, ∀ l j k : E, G q l l = 1 → G q j j = 1 → G q k k = 1 →
        f q l j k ≤ f y u w t := by
  intro f
  let C := Metric.closedBall (0 : E) R
  let X := ↥V × ↥C × ↥C × ↥C
  let : CompactSpace ↥V := isCompact_iff_compactSpace.mp hc
  let : CompactSpace ↥C := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let p := fun x : X => x.1.val
  let u := fun x : X => x.2.1.val
  let w := fun x : X => x.2.2.1.val
  let t := fun x : X => x.2.2.2.val
  have hp : Continuous p := by dsimp [p, X]; fun_prop
  have hi : Continuous u := by dsimp [u, X]; fun_prop
  have hj : Continuous w := by dsimp [w, X]; fun_prop
  have hk : Continuous t := by dsimp [t, X]; fun_prop
  have hx (x : X) : p x ∈ V := x.1.property
  have hg : Continuous (fun x => G (p x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (h.2 _ (hu (hx x))).1.continuousAt.comp hp.continuousAt
  let Y := {x : X | G (p x) (u x) (u x) = 1 ∧ G (p x) (w x) (w x) = 1 ∧
    G (p x) (t x) (t x) = 1}
  have hY : IsClosed Y :=
    (isClosed_eq ((hg.clm_apply hi).clm_apply hi) continuous_const).inter
      ((isClosed_eq ((hg.clm_apply hj).clm_apply hj) continuous_const).inter
        (isClosed_eq ((hg.clm_apply hk).clm_apply hk) continuous_const))
  have hmem (q : E) (hq : q ∈ V) (l : E) (hl : G q l l = 1) : l ∈ C :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hr q hq l hl)
  have hy : Y.Nonempty :=
    ⟨(⟨z, hz⟩, ⟨a, hmem z hz a ha⟩, ⟨d, hmem z hz d hd⟩, ⟨v, hmem z hz v hv⟩), ha, hd, hv⟩
  have h₁ : Continuous (fun x => ρ (p x)) :=
    continuous_iff_continuousAt.mpr fun x => (hρ _ (hx x)).comp hp.continuousAt
  have h₂ : Continuous (fun x => T (p x)) :=
    continuous_iff_continuousAt.mpr fun x => (ht _ (hx x)).comp hp.continuousAt
  have h₃ := component_continuous U G h p u w t hp hi hj hk (fun x => hu (hx x))
  have hf : Continuous (fun x => f (p x) (u x) (w x) (t x)) :=
    ((h₁.mul h₃).pow 2).add (continuous_const.mul h₂)
  obtain ⟨x, hxy, hm⟩ := hY.isCompact.exists_isMaxOn hy hf.continuousOn
  refine ⟨p x, hx x, u x, w x, t x, hxy.1, hxy.2.1, hxy.2.2, ?_⟩
  intro q hq l j k hl hj' hk'
  let y : X := (⟨q, hq⟩, ⟨l, hmem q hq l hl⟩, ⟨j, hmem q hq j hj'⟩, ⟨k, hmem q hq k hk'⟩)
  exact hm (show y ∈ Y from ⟨hl, hj', hk'⟩)

private theorem field_contact (U V : Set E) (G : E → B) (h : nativePositiveChart U G)
    (hu : V ⊆ U) (ρ T : E → ℝ) (A : ℝ) (z : E) (hz : z ∈ V) (hi : V ∈ 𝓝 z)
    (a d v : E) (ha : G z a a = 1) (hd : G z d d = 1) (hv : G z v v = 1) :
    let P := nativeParallelField G z
    let N := fun (u p : E) => G p (P u p) (P u p)
    let D := N a * N d * N v
    let S := nativeConnectionComponent G (P a) (P d) (P v)
    let m := (ρ z * G z (nativeKahlerGamma G z v d) a) ^ 2 + A * T z
    (∀ q ∈ V, ∀ l j k : E, G q l l = 1 → G q j j = 1 → G q k k = 1 →
      (ρ q * G q (nativeKahlerGamma G q k j) l) ^ 2 + A * T q ≤ m) →
    m = (ρ z * S z) ^ 2 + A * T z ∧
      IsLocalMax (fun p => (ρ p * S p) ^ 2 + (A * T p - m) * D p) z := by
  intro P N D S m hm
  have hp := native_parallel_affine E U G h z (hu hz)
  have hn (u : E) (he : G z u u = 1) : N u z = 1 := by
    unfold N P
    rw [(hp u).1, he]
  have hpos (u : E) (he : G z u u = 1) : ∀ᶠ p in 𝓝 z, 0 < N u p := by
    have hc : ContinuousAt (N u) z := (hp u).2.2.1.continuousAt
    exact hc.eventually (lt_mem_nhds (by rw [hn u he]; exact zero_lt_one))
  have hD : D z = 1 := by simp only [D, Pi.mul_apply, hn a ha, hn d hd, hn v hv, one_mul]
  have hS : S z = G z (nativeKahlerGamma G z v d) a := by
    simp [S, nativeConnectionComponent, P, nativeParallelField]
  have he : m = (ρ z * S z) ^ 2 + A * T z := by rw [hS]
  refine ⟨he, ?_⟩
  change ∀ᶠ p in 𝓝 z, (ρ p * S p) ^ 2 + (A * T p - m) * D p ≤
    (ρ z * S z) ^ 2 + (A * T z - m) * D z
  filter_upwards [hi, hpos a ha, hpos d hd, hpos v hv] with p hV h₁ h₂ h₃
  have hs := (native_kahler_connection E U G h p (hu hV)).2.2.1
  have hb : (ρ p * S p) ^ 2 ≤ (m - A * T p) * D p :=
    scale_component (G p) (nativeKahlerGamma G p) hs (ρ p) (m - A * T p)
      (fun l j k hl hj hk => le_sub_iff_add_le.mpr (hm p hV l j k hl hj hk))
      (P a p) (P d p) (P v p) h₁ h₂ h₃
  rw [hD]
  linarith only [hb, he]

open private fixed_trace_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeCoerciveTrace

private theorem triple_bound (U V : Set E) (G : E → B) (h : nativePositiveChart U G)
    (b : Frame) (L ρ : E → ℝ) (R K : ℝ) (he : nativeFrameCover U G)
    (hc : nativeContactControl U G b L) (hV : IsCompact V) (hu : V ⊆ U)
    (hρ : ∀ z ∈ V, ContDiffAt ℝ ∞ ρ z) (hi : ∀ z ∈ V, ρ z ≠ 0 → V ∈ 𝓝 z)
    (hr : ∀ z ∈ V, ∀ a : E, G z a a = 1 → ‖a‖ ≤ R) (hk : 1 ≤ K)
    (hb : ∀ z ∈ V, ∀ e : Frame, Matrix.of (fun i j => G z (e i) (e j)) = 1 →
      nativeContactBounds b e z G L ρ K) (z : E) (hz : z ∈ V)
    (a d v : E) (ha : G z a a = 1) (hd : G z d d = 1) (hv : G z v v = 1) :
    (ρ z * G z (nativeKahlerGamma G z v d) a) ^ 2 ≤ nativeTraceCeiling K := by
  let T := fun p => ∑ i, G p (b i) (b i)
  let A := nativeTraceWeight K
  have ht (p : E) (hp : p ∈ V) : ContinuousAt T p := by
    have hl (i) := h.1.2.1 p (hu hp) (b i) (b i)
    exact (fixed_trace_sum b p (fun i q => G q (b i) (b i)) hl Finset.univ).1.continuousAt
  have hk₀ : 0 ≤ K := zero_le_one.trans hk
  have hA : 0 ≤ A := by unfold A nativeTraceWeight; positivity
  obtain ⟨y, hy, u, w, t, h₁, h₂, h₃, hm⟩ := attain_triple U V G h hV hu R hr ρ T
    (fun p hp => (hρ p hp).continuousAt) ht A z hz a d v ha hd hv
  have ht₀ : 0 ≤ T z := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact ((h.2 z (hu hz)).2 (b i) (b.ne_zero i)).le
  refine (le_add_of_nonneg_right (mul_nonneg hA ht₀)).trans ((hm z hz a d v ha hd hv).trans ?_)
  obtain ⟨e, he'⟩ := he y (hu hy)
  have hdata := hb y hy e he'
  by_cases hzero : ρ y = 0
  · have ht' : T y ≤ K := hdata.2.2.2.1
    have hbig : A * K ≤ nativeTraceCeiling K := by
      unfold nativeTraceCeiling
      exact le_add_of_nonneg_left
        (mul_nonneg (sq_nonneg K) (add_nonneg (by positivity) (mul_nonneg hA hk₀)))
    simp only [hzero, zero_mul, sq, zero_add]
    exact (mul_le_mul_of_nonneg_left ht' hA).trans hbig
  obtain ⟨hval, htop⟩ := field_contact U V G h hu ρ T A y hy (hi y hy hzero) u w t
    h₁ h₂ h₃ hm
  exact hc y (hu hy) e he' ρ K (hρ y hy) hk hdata u w t h₁ h₂ h₃ _ hval htop

/-- Compare all unit triples on the compact region. Then scale
each of the three vectors, treating any zero direction directly. -/
theorem native_affine_ball : nativeAffineBallContract := by
  intro E _ _ _ U G b L h he hc V ρ R K hV hu hρ hi hr hk hb z hz a d v
  have hs := (native_kahler_connection E U G h z (hu hz)).2.2.1
  have hp := (h.2 z (hu hz)).2
  by_cases ha : a = 0
  · simp [ha]
  by_cases hd : d = 0
  · simp [hd]
  by_cases hv : v = 0
  · rw [hs v d]
    simp [hv]
  exact scale_component (G z) (nativeKahlerGamma G z) hs (ρ z) (nativeTraceCeiling K)
    (triple_bound U V G h b L ρ R K he hc hV hu hρ hi hr hk hb z hz)
    a d v (hp a ha) (hp d hd) (hp v hv)

end DifferentialGeometry.PDE.RicciFlow
end
