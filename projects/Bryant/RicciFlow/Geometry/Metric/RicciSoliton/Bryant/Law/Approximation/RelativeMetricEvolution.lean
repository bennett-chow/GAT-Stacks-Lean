/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.SharpScalarOscillation

/-! # Normalized angular evolution with a common radial coefficient

Subtracting the coefficient at one fixed ray leaves an integrable error of order
`f^(-97/64)`. No scalar curvature expansion beyond its angular oscillation is required.
-/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The angular metric divided by the first-order cylinder scale. -/
def levelPair (s : ℝ) (θ v w : E₄) := C.angularForm s θ v w / (4 * s)

/-- The scalar part of the logarithmic angular evolution along the fixed ray. -/
def rayLevelCoefficient (s : ℝ) := (2 / 3) * (1 - C.rayScalar s)⁻¹ * C.rayScalar s - 1 / s

/-- Difference between the actual angular evolution and its common scalar part. -/
def relativeLevelError (s : ℝ) (θ v w : E₄) :=
  C.angularEvolutionDefect s θ v w / (4 * s) - C.rayLevelCoefficient s * C.levelPair s θ v w

theorem levelPair_derivative (hs : PositiveSolitonChart g f) {s : ℝ} (ht : C.start < s)
    {θ : E₄} (hθ : ‖θ‖ = 1) (v w : E₄) (hR : C.chartScalar (s • θ) < 1) :
    HasDerivAt (fun t => C.levelPair t θ v w)
      (C.rayLevelCoefficient s * C.levelPair s θ v w + C.relativeLevelError s θ v w) s := by
  rw [relativeLevelError,add_sub_cancel]
  exact C.hasDerivAt_normalized_angularForm hs ht hθ v w hR

private theorem discrepancy_bound {s R R₀ L N H G V D t : ℝ} (hs : 0 < s)
    (hR : R ≤ 1 / 2) (hR₀ : R₀ ≤ 1 / 2) (hL : 0 ≤ L)
    (hRG : |R - R₀| ≤ H * t) (hT : s * |V| ≤ 8 * L) (hG : |G| ≤ 2) (hS : L ≤ N * t)
    (hD : D = (2 / 3 * (1 - R)⁻¹ * (s ^ 2 * V) +
      (2 / 3 * (1 - R)⁻¹ * R - 1 / s) * (4 * s * G)) / (4 * s) -
      (2 / 3 * (1 - R₀)⁻¹ * R₀ - 1 / s) * G) :
    |D| ≤ (8*N+8*H)*t := by
  have h₁ : 0 < 1-R := by linarith
  have h₀ : 0 < 1-R₀ := by linarith
  have ha : (1-R)⁻¹ ≤ 2 := by rw [inv_eq_one_div,div_le_iff₀ h₁]; linarith
  have hb : (1-R₀)⁻¹ ≤ 2 := by rw [inv_eq_one_div,div_le_iff₀ h₀]; linarith
  have he : D = (1-R)⁻¹/6*(s*V) + (2/3)*(1-R)⁻¹*(1-R₀)⁻¹*(R-R₀)*G := by
    rw [hD]
    field_simp [h₁.ne',h₀.ne',hs.ne']; ring
  have hA := mul_le_mul ha hT (mul_nonneg hs.le (abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)
  have hab := mul_le_mul ha hb (inv_nonneg.mpr h₀.le) (by norm_num : (0 : ℝ) ≤ 2)
  have hB := mul_le_mul hab hRG (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2*2)
  have hC := mul_le_mul hB hG (abs_nonneg _)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2*2) ((abs_nonneg _).trans hRG))
  rw [he]
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_div,abs_inv,abs_of_pos h₁,abs_of_pos h₀,abs_of_pos hs]
  norm_num
  nlinarith only [hA,hC,hS,hL,(abs_nonneg _).trans hRG]

/-- Removing the common homothetic term leaves an integrable error uniformly in unit slots. -/
theorem relativeLevelError_strict [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands) :
    ∃ K ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ θ : E₄, ‖θ‖ = 1 → ∀ v w : E₄,
      ‖angularPart θ v‖ ≤ 1 → ‖angularPart θ w‖ ≤ 1 →
      |C.relativeLevelError s θ v w| ≤ K * s ^ (-(97 / 64 : ℝ)) := by
  obtain ⟨N,hN,hN'⟩ := C.brendleDeviation_three_quarters hs he hf
  obtain ⟨H,hH,hH'⟩ := C.scalar_angular_strict hs he hf
  refine ⟨8*N+8*H,by positivity,?_⟩
  have hzero := C.scalar_zero_of_leading he.scalar_leading
  have hray := eventually_comap.mp (hzero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  filter_upwards [eventually_comap.mp hN',hH',he.uniform_round.angular_slot_bound C,
    he.uniform_round 1 one_pos,hray,eventually_ge_atTop (1:ℝ),eventually_gt_atTop C.start]
    with s hN' hosc hslot hround hrR hs₁ hs' θ hθ v w hv hw
  let x := s • θ
  let y := C.chart x
  let T := brendleDeviation g f y
  let U := √(normSq0S g y 2 T)
  let P (z : E₄) := mfderiv I₄ I₄ C.chart x (angularPart θ z)
  let G (z : E₄) := g.inner y (P z) (P z)
  let V := T (vec2 (I := I₄) (P v) (P w))
  let R := C.chartScalar x
  have hs₀ := C.start_pos.trans hs'
  have hR (z : E₄) (hz : ‖z‖ = 1) : C.chartScalar (s • z) ≤ 1/2 := by
    exact (hrR (s • z) (by simp [norm_smul,hz,abs_of_pos hs₀])).le
  have hT : s*|V| ≤ 8*U := by
    obtain ⟨e,he⟩ := BryantComparison.exists_frame g y finrank_euclideanSpace_fin
    have hp : |V| ≤ U*(√(G v)*√(G w)) := by
      simpa [vec2,Fin.prod_univ_two,U,V,G] using
        abs_apply_le_sqrt_normSq0S g y 2 e he T (vec2 (I := I₄) (P v) (P w))
    have hb (z : E₄) (hz : ‖angularPart θ z‖ ≤ 1) : √s*√(G z) ≤ √8 := by
      rw [← Real.sqrt_mul hs₀.le]
      exact Real.sqrt_le_sqrt (hslot θ hθ z hz)
    have hpr := mul_le_mul (hb v hv) (hb w hw) (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by norm_num)] at hpr
    have hm := mul_le_mul_of_nonneg_left hp hs₀.le
    have hsq := Real.mul_self_sqrt hs₀.le
    calc
      s*|V| ≤ U*(s*(√(G v)*√(G w))) := hm.trans_eq (by ring)
      _ ≤ U*8 := mul_le_mul_of_nonneg_left (by
        rw [← hsq]; linarith only [hpr]) (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _
  have hG : |C.levelPair s θ v w| ≤ 2 := by
    have hb := hround θ hθ v w
    have hi := abs_real_inner_le_norm (angularPart θ v) (angularPart θ w)
    have hprod := mul_le_mul hv hw (norm_nonneg _) zero_le_one
    have htri := abs_add_le (C.levelPair s θ v w - ⟪angularPart θ v,angularPart θ w⟫_ℝ)
      ⟪angularPart θ v,angularPart θ w⟫_ℝ
    rw [sub_add_cancel] at htri
    change |C.levelPair s θ v w - _| ≤ _ at hb
    linarith only [htri,hb,hi,hprod]
  have hU : U ≤ N*s^(-(97/64 : ℝ)) := by
    have h := hN' y (C.potential_ray hs' hθ)
    rw [C.potential_ray hs' hθ] at h
    apply h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num)) hN)
  apply discrepancy_bound hs₀ (hR θ hθ) (hR north norm_north) (Real.sqrt_nonneg _)
    (hosc θ hθ) hT hG hU
  rw [relativeLevelError,C.angularEvolutionDefect_eq_brendleDeviation hs' hθ]
  unfold rayLevelCoefficient levelPair
  dsimp only [V,P,T,y,x,chartScalar,rayScalar]
  have hs4 : 4*s ≠ 0 := by positivity
  field_simp [hs4,hs₀.ne']

end BryantBlueprint.NormalEndChart
