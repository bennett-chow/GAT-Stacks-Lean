/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.NormalizedTensorJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RapidDecay

/-! # Normalization on outer-dominant annuli in the two-level argument -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- Positive outer error and the exact relative-height bound at every point of
an outer-dominant annulus. The same minimizing coefficient is used at all heights. -/
theorem outer_dominant_point_bound (C : NormalEndChart g f) (A : Two) (n : ℕ) {a s : ℝ}
    (ha : C.start < a) (has : a ≤ s)
    (hmax : ∀ c : ℝ, ∀ r ∈ Icc a s,
      r ^ n * ‖onLevel C A r - c • onLevel C (metricRicci g) r‖ ≤
        max (a ^ n * ‖onLevel C A a - c • onLevel C (metricRicci g) a‖)
          (s ^ n * ‖onLevel C A s - c • onLevel C (metricRicci g) s‖))
    (hout : let c := bestCoefficient (onLevel C A s) (onLevel C (metricRicci g) s)
      a ^ n * ‖onLevel C A a - c • onLevel C (metricRicci g) a‖ <
        s ^ n * modeError (onLevel C A s) (onLevel C (metricRicci g) s)) :
    let c := bestCoefficient (onLevel C A s) (onLevel C (metricRicci g) s)
    let d := modeError (onLevel C A s) (onLevel C (metricRicci g) s)
    0 < d ∧ ∀ x, a ≤ f x → f x ≤ s →
      covariantJetSize g (correctedStrain g A c) 0 x ≤ (s / f x) ^ n * d := by
  let c := bestCoefficient (onLevel C A s) (onLevel C (metricRicci g) s)
  let d := modeError (onLevel C A s) (onLevel C (metricRicci g) s)
  let F := correctedStrain g A c
  have ha' := C.start_pos.trans ha
  have hs := ha'.trans_le has
  have houter : a ^ n * ‖onLevel C A a - c • onLevel C (metricRicci g) a‖ < s ^ n * d := hout
  have hpos : 0 < s ^ n * d := (mul_nonneg (pow_nonneg ha'.le n) (norm_nonneg _)).trans_lt houter
  refine ⟨pos_of_mul_pos_right hpos (pow_nonneg hs.le n),?_⟩
  intro x hx hxs
  have hx' := ha'.trans_le hx
  have hp : covariantJetSize g F 0 x ≤ ‖onLevel C F (f x)‖ :=
    point_norm_le_onLevel C F (ha.trans_le hx) rfl
  have h := hmax c (f x) ⟨hx,hxs⟩
  change _ ≤ max (a ^ n * ‖onLevel C A a - c • onLevel C (metricRicci g) a‖) (s ^ n * d) at h
  rw [max_eq_right houter.le] at h
  change covariantJetSize g F 0 x ≤ (s / f x)^n * d
  rw [div_pow]
  calc covariantJetSize g F 0 x ≤ ‖onLevel C F (f x)‖ := hp
       _ ≤ (s ^ n * d) / (f x) ^ n := (le_div_iff₀ (pow_pos hx' n)).mpr (by
         rw [onLevel_corrected, mul_comm]; exact h)
       _ = s ^ n / (f x) ^ n * d := by ring

/-- Zeroth-order strip bounds needed for compactness follow directly from the
annular maximum principle whenever the strict maximum is at the outer boundary. -/
theorem normalizedStripBounds_of_outer_dominance (C : NormalEndChart g f) (A : Two) (n : ℕ)
    {a : ℝ} (ha : C.start < a)
    (hmax : ∀ s ≥ a, ∀ c : ℝ, ∀ r ∈ Icc a s,
      r ^ n * ‖onLevel C A r - c • onLevel C (metricRicci g) r‖ ≤
        max (a ^ n * ‖onLevel C A a - c • onLevel C (metricRicci g) a‖)
          (s ^ n * ‖onLevel C A s - c • onLevel C (metricRicci g) s‖))
    {ι : Type*} {L : Filter ι} {R : ι → ℝ} (hR : Tendsto R L atTop)
    (hout : ∀ᶠ i in L,
      let c := bestCoefficient (onLevel C A (R i)) (onLevel C (metricRicci g) (R i))
      a ^ n * ‖onLevel C A a - c • onLevel C (metricRicci g) a‖ <
        R i ^ n * modeError (onLevel C A (R i)) (onLevel C (metricRicci g) (R i))) :
    let c i := bestCoefficient (onLevel C A (R i)) (onLevel C (metricRicci g) (R i))
    let d i := modeError (onLevel C A (R i)) (onLevel C (metricRicci g) (R i))
    NormalizedStripBounds L g f R (fun i => (R i * d i)⁻¹)
      (fun i => correctedStrain g A (c i)) := by
  let c i := bestCoefficient (onLevel C A (R i)) (onLevel C (metricRicci g) (R i))
  let d i := modeError (onLevel C A (R i)) (onLevel C (metricRicci g) (R i))
  change NormalizedStripBounds L g f R (fun i => (R i * d i)⁻¹)
    (fun i => correctedStrain g A (c i))
  intro l b hl _ hb
  refine ⟨(1/l)^n,?_⟩
  have hlow : Tendsto (fun i => l * R i) L atTop := hR.const_mul_atTop hl
  filter_upwards [hR.eventually (eventually_ge_atTop a),hlow.eventually (eventually_ge_atTop a),
    hout] with i hi hlowi houti
  have hp := outer_dominant_point_bound C A n ha hi (hmax (R i) hi) houti
  have hdi : 0 < d i := hp.1
  have hri := (C.start_pos.trans ha).trans_le hi
  refine ⟨(1/l)^n * d i,by positivity,?_,?_⟩
  · rw [abs_of_pos (inv_pos.mpr (mul_pos hri hdi))]
    exact le_of_eq (by field_simp)
  · intro x hx hxb
    have hxs := hxb.trans ((mul_le_of_le_one_left hri.le hb.le))
    apply (hp.2 x (hlowi.trans hx) hxs).trans
    apply mul_le_mul_of_nonneg_right _ hdi.le
    apply pow_le_pow_left₀ (div_nonneg hri.le ((mul_pos hl hri).le.trans hx))
    exact (div_le_div_iff₀ ((mul_pos hl hri).trans_le hx) hl).mpr (by linarith)

end BryantLaw
