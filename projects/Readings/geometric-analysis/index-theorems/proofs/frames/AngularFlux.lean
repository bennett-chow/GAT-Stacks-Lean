import TurningField

/-! Coordinate computation on the normal spheres of a product metric.
With indices starting at one, ω₃₄ = (x₃ dx₄ - x₄ dx₃)/2, F₃₄ = dx₃ ∧ dx₄.
The expressions below are the local densities relative to unit sphere area.
The identification with the Levi-Civita forms is explained in the accompanying proof. -/

noncomputable section
open MeasureTheory Metric Real Filter Topology
open scoped Real
namespace IndexTheory.AngularLimit
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
local notation "σ" => Measure.toSphere (volume : Measure V)

/-- Oriented area in the first two coordinates per unit change of phase. -/
def turnRate (t h : ℝ) : ℝ :=
  direction t h 0 * deriv (fun u => direction t u 1) h -
  direction t h 1 * deriv (fun u => direction t u 0) h

/-- The determinant with columns c, ∂c/∂h and ∂c/∂t in the first three coordinates. -/
def triple (t h : ℝ) : ℝ :=
  turnRate t h * deriv height t +
    height t * (deriv (fun u => direction t u 0) h * deriv (fun u => direction u h 1) t -
      deriv (fun u => direction t u 1) h * deriv (fun u => direction u h 0) t)

private theorem rate_eq (t h : ℝ) : turnRate t h = (amplitude t)^2 := by
  have h₀ : deriv (fun u => direction t u 0) h = amplitude t * -sin h :=
    ((hasDerivAt_cos h).const_mul _).deriv
  have h₁ : deriv (fun u => direction t u 1) h = amplitude t * cos h :=
    ((hasDerivAt_sin h).const_mul _).deriv
  rw [turnRate, h₀, h₁]
  change amplitude t * cos h * _ - amplitude t * sin h * _ = _
  linear_combination amplitude t ^ 2 * sin_sq_add_cos_sq h

private theorem triple_eq {t : ℝ} (ht : |t| < 1) (h : ℝ) :
    height t * triple t h = -(1/8) := by
  have ha : HasDerivAt amplitude (1/4 / (2 * amplitude t)) t := by
    convert! (((hasDerivAt_id' t).div_const 4).const_add (1/2)).sqrt
      (by linarith [(abs_lt.mp ht).1]) using 1
  have hb : HasDerivAt height (-(1/4) / (2 * height t)) t := by
    exact (((hasDerivAt_id' t).div_const 4).const_sub (1/2)).sqrt
      (by linarith [(abs_lt.mp ht).2])
  have h₀ : deriv (fun u => direction t u 0) h = amplitude t * -sin h :=
    ((hasDerivAt_cos h).const_mul _).deriv
  have h₁ : deriv (fun u => direction t u 1) h = amplitude t * cos h :=
    ((hasDerivAt_sin h).const_mul _).deriv
  have h₂ : deriv (fun u => direction u h 0) t = 1/4 / (2 * amplitude t) * cos h :=
    (ha.mul_const _).deriv
  have h₃ : deriv (fun u => direction u h 1) t = 1/4 / (2 * amplitude t) * sin h :=
    (ha.mul_const _).deriv
  have hs : amplitude t ^ 2 + height t ^ 2 = 1 := by
    unfold amplitude height
    rw [sq_sqrt (by linarith [(abs_lt.mp ht).1]),sq_sqrt (by linarith [(abs_lt.mp ht).2])]
    ring
  rw [triple, rate_eq, hb.deriv, h₀, h₁, h₂, h₃]
  have hpa := amplitude_pos ht
  have hpb := height_pos ht
  field_simp
  linear_combination -8 * hs - 8 * height t ^ 2 * sin_sq_add_cos_sq h

/-- Six times the pullback of the determinant term. The 3,4 connection
contributes the two complementary squared coordinates. -/
def phiZero (r : ℝ) (y : S) : ℝ :=
  let t := r * y.val 1
  let h := y.val 0 / r^3
  6 * triple t h * (1 / r^3) * r * (-height t * r^2/2) *
    (y.val 2 ^ 2 + y.val 3 ^ 2)

/-- In the lower-first convention of Chapter 10 the curvature term is -2 B.
Restriction of dy₁ ∧ dy₃ ∧ dy₄ contributes -y₂. -/
def phiOne (r : ℝ) (y : S) : ℝ :=
  -2 * turnRate (r * y.val 1) (y.val 0 / r^3) * (1/r^3) * r^2 * (-y.val 1)

private theorem int_coord (i : Fin 4) : Integrable (fun y : S => y.val i) σ :=
  (show Continuous (fun y : S => y.val i) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem int_square (i : Fin 4) : Integrable (fun y : S => (y.val i)^2) σ :=
  (show Continuous (fun y : S => (y.val i)^2) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_phiZero {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    (∫ y, phiZero r y ∂σ) = 3 * π^2 / 8 := by
  have hp (y : S) : phiZero r y = (3/8) * (y.val 2 ^ 2 + y.val 3 ^ 2) := by
    unfold phiZero
    dsimp only
    have h := triple_eq (latitude hr hs y) (y.val 0 / r^3)
    field_simp
    linear_combination -48 * (y.val 2 ^ 2 + y.val 3 ^ 2) * h
  simp_rw [hp]
  rw [integral_const_mul, integral_add (int_square _) (int_square _),
    second_moment, second_moment]
  ring

theorem integral_phiOne {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    (∫ y, phiOne r y ∂σ) = π^2 / 4 := by
  have hp (y : S) : phiOne r y = (1/r) * y.val 1 + (1/2) * y.val 1 ^ 2 := by
    rw [phiOne, rate_eq, amplitude, sq_sqrt (by linarith [(abs_lt.mp (latitude hr hs y)).1])]
    field_simp
    ring
  simp_rw [hp]
  rw [integral_add ((int_coord _).const_mul _) ((int_square _).const_mul _),
    integral_const_mul, integral_const_mul, first_moment, second_moment]
  ring

/-- Neither separate integral tends to zero, but their angular combination does. -/
theorem separate_limits :
    ¬ Tendsto (fun r => ∫ y, phiOne r y ∂σ) (𝓝[>] 0) (𝓝 0) ∧
    ¬ Tendsto (fun r => ∫ y, phiZero r y ∂σ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => (∫ y, phiZero r y ∂σ) - 3/2 * (∫ y, phiOne r y ∂σ))
      (𝓝[>] 0) (𝓝 0) := by
  have h₀ : Tendsto (fun r => ∫ y, phiZero r y ∂σ) (𝓝[>] 0) (𝓝 (3 * π^2 / 8)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show (0 : ℝ) < 1 by norm_num))] with r hr hs
    exact (integral_phiZero hr hs).symm
  have h₁ : Tendsto (fun r => ∫ y, phiOne r y ∂σ) (𝓝[>] 0) (𝓝 (π^2 / 4)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show (0 : ℝ) < 1 by norm_num))] with r hr hs
    exact (integral_phiOne hr hs).symm
  refine ⟨fun h => (by positivity : 0 < π^2 / 4).ne' (tendsto_nhds_unique h₁ h),
    fun h => (by positivity : 0 < 3 * π^2 / 8).ne' (tendsto_nhds_unique h₀ h), ?_⟩
  convert! h₀.sub (h₁.const_mul (3/2)) using 2
  ring

end IndexTheory.AngularLimit
