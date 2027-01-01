/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.AngularRicciDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.AngularSlotBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialSlotBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction

/-! # Logarithmic radial regularity of the induced level Ricci tensor -/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Connection

namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Both the level Ricci tensor and its first logarithmic derivative are uniformly bounded
over all unit angular slots. -/
theorem angularRicciForm_log_bound (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) :
    ∃ K ≥ 0, ∀ᶠ s in atTop, ∀ θ : E₄, ‖θ‖ = 1 → ∀ v w : E₄,
      ‖angularPart θ v‖ ≤ 1 → ‖angularPart θ w‖ ≤ 1 →
      |C.angularRicciForm s θ v w| ≤ K ∧ ∃ b,
        HasDerivAt (fun t => C.angularRicciForm t θ v w) b s ∧ s * |b| ≤ K := by
  obtain ⟨J, hJ, hj⟩ := he.curvature.gradRicci_radial_slot_bound C hs.toSteadySolitonEquations
  obtain ⟨A, hA, ha⟩ := he.curvature.ricci_slot_bound C
  obtain ⟨B, hB, hb⟩ := he.curvature.radial_transport_bound C hs he.scalar_leading
  have hR := (C.scalar_zero_of_leading he.scalar_leading).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨8*A + 16*J + 16*(A*B), by positivity, ?_⟩
  filter_upwards [eventually_comap.mp (hj.and (ha.and (hb.and hR))),
    he.uniform_round.angular_slot_bound C, eventually_gt_atTop C.start] with s htail hlen hstart
  intro θ hθ v w hv hw
  let x := s • θ
  let y := C.chart x
  let π : E₄ →L[ℝ] TangentSpace I₄ y := mfderiv I₄ I₄ C.chart x
  let a := (1 - C.chartScalar x)⁻¹
  let V := angularPart θ v
  let W := angularPart θ w
  let H := fun z => coordinateConnection C.gram x z x + z
  let len := fun z => √(C.gram x z z)
  let X := gradFun g f y
  let T := metricNabla0S g (metricRicci g) y
  let D := T (Fin.cons (π x) (vec2 (I := I₄) (π V) (π W)))
  have hr := C.start_pos.trans hstart
  have hx := C.ray_mem hstart hθ
  have hn : ‖x‖ = s := by simp [x, norm_smul, hθ, abs_of_pos hr]
  obtain ⟨hD, hA', hB', hR'⟩ := htail x hn
  change C.chartScalar x < 1/2 at hR'
  have hp : 0 < a := inv_pos.mpr (by linarith only [hR'])
  have h₂ : a ≤ 2 := (inv_le_iff_one_le_mul₀ (show 0 < 1 - C.chartScalar x by linarith)).mpr
    (by linarith)
  have hlen₀ (z) : 0 ≤ len z := Real.sqrt_nonneg _
  have hsquare (z) : (len z)^2 = C.gram x z z :=
    Real.sq_sqrt (metric_inner_self_nonneg g y (π z))
  have hlv := hlen θ hθ v hv
  have hlw := hlen θ hθ w hw
  have hprod : s * (len V * len W) ≤ 8 := by
    rw [← hsquare V] at hlv
    rw [← hsquare W] at hlw
    nlinarith only [hlv, hlw, mul_nonneg hr.le (sq_nonneg (len V - len W))]
  have hπx : π x = (s*a) • X := by
    have hh : π θ = a • X := by
      have hd := C.normal x hx
      change π (radialDirection x) = a • X at hd
      rw [show radialDirection x = θ from radialDirection_ray hr hθ] at hd
      exact hd
    change π (s • θ) = _
    rw [π.map_smul, hh, smul_smul]
  have htermD : s^2 * |D| ≤ 16*J := by
    have hh := hD (s*a) (π V) (π W)
    rw [hn, ← hπx] at hh
    change s^2 * |D| ≤ J*(|s*a| * len V * len W) at hh
    rw [abs_of_pos (mul_pos hr hp)] at hh
    apply hh.trans
    calc
      _ = J*(a*(s*(len V*len W))) := by ring
      _ ≤ J*(2*8) := mul_le_mul_of_nonneg_left
        (mul_le_mul h₂ hprod (mul_nonneg hr.le (mul_nonneg (hlen₀ V) (hlen₀ W))) (by norm_num)) hJ
      _ = _ := by ring
  have hRslot (v' w') := hA' v' w'
  simp only [hn] at hRslot
  have hterm (v' w') {L : ℝ} (hL : s * (len v' * len w') ≤ L) :
      s^2 * |C.chartRicci v' w' x| ≤ A*L := by
    have h₀ := mul_le_mul_of_nonneg_left (hRslot v' w') hr.le
    change s * (s * |C.chartRicci v' w' x|) ≤ s * (A * (len v' * len w')) at h₀
    linarith only [h₀, mul_le_mul_of_nonneg_left hL hA]
  have htang (z) : ⟪x, angularPart θ z⟫_ℝ = 0 := by
    simp [x, real_inner_smul_left, inner_angularPart θ z hθ]
  have hHV : len (H V) ≤ B*len V := hB' V (htang v)
  have hHW : len (H W) ≤ B*len W := hB' W (htang w)
  have hleft : s * (len (H V) * len W) ≤ B*8 := by
    calc
      _ ≤ s * ((B*len V) * len W) := by gcongr
      _ = B*(s*(len V*len W)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hB
  have hright : s * (len V * len (H W)) ≤ B*8 := by
    calc
      _ ≤ s * (len V * (B*len W)) := by gcongr
      _ = B*(s*(len V*len W)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hB
  have ht := hterm V W hprod
  have hmv := hterm (H V) W hleft
  have hmw := hterm V (H W) hright
  constructor
  · change |s^2 * C.chartRicci V W x| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    linarith only [ht, hJ, mul_nonneg hA hB]
  · refine ⟨_, C.hasDerivAt_angularRicciForm hstart hθ v w, ?_⟩
    change s * |s*(D+C.chartRicci (H V) W x+C.chartRicci V (H W) x)| ≤ _
    let a₁ := C.chartRicci (H V) W x
    let a₂ := C.chartRicci V (H W) x
    have hh : |D+a₁+a₂| ≤ |D| + |a₁| + |a₂| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    rw [abs_mul, abs_of_pos hr]
    change s * (s * |D+a₁+a₂|) ≤ _
    change s^2 * |a₁| ≤ _ at hmv
    change s^2 * |a₂| ≤ _ at hmw
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg s), htermD, hmv, hmw, hA]

end BryantBlueprint.NormalEndChart
