import RicciFlow.VolumeDichotomy.ScalarTailSupport
import RicciFlow.VolumeDichotomy.ScalarTailMoments
import RicciFlow.VolumeDichotomy.HighPowerDensity

/-! # Absolute bounds for the scalar density on its Gaussian integration region -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- A smooth multiplier with a decaying power tail has bounded value and first two
derivatives throughout the nonnegative scalar range. -/
theorem bounded_scalar_multiplier_jets {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {p c : ℝ} (hp : 0 ≤ p) (htail : ∀ s ≥ 3, h s = c * s ^ (-p)) :
    ∃ H : ℝ, 0 < H ∧ ∀ s ≥ 0, |h s| ≤ H ∧ |deriv h s| ≤ H ∧ |deriv (deriv h) s| ≤ H := by
  let J := fun s => max |h s| (max |deriv h s| |deriv (deriv h) s|)
  have hd := (contDiff_infty_iff_deriv.mp hh).2
  have hj : Continuous J := hh.continuous.abs.max
    (hd.continuous.abs.max (contDiff_infty_iff_deriv.mp hd).2.continuous.abs)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).bddAbove_image hj.continuousOn
  let C := 1 + |c| + |c * (-p)| + |c * (-p) * (-p-1)|
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max K C, hC.trans_le (le_max_right _ _), ?_⟩
  intro s hs
  have hj' : J s ≤ max K C := by
    by_cases he : s ≤ 4
    · exact (hK (mem_image_of_mem J ⟨hs, he⟩)).trans (le_max_left _ _)
    · have hs3 : 3 < s := by linarith
      have hg : h =ᶠ[𝓝 s] fun y => c*y^(-p) :=
        (lt_mem_nhds hs3).mono fun _ hy => htail _ hy.le
      have h₁ : deriv h =ᶠ[𝓝 s] fun y => c*(-p)*y^(-p-1) := by
        filter_upwards [hg.deriv] with y hy
        rw [hy, deriv_const_mul_field, Real.deriv_rpow_const]
        ring
      have h₂ := h₁.deriv_eq
      rw [deriv_const_mul_field, Real.deriv_rpow_const] at h₂
      have bound (a e : ℝ) (he : e ≤ 0) : |a * s ^ e| ≤ |a| := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith) he)
      apply le_trans _ (le_max_right K C)
      dsimp only [J, C]
      rw [hg.eq_of_nhds, h₁.eq_of_nhds, h₂, ← mul_assoc]
      refine max_le ?_ (max_le ?_ ?_)
      · linarith [bound c (-p) (by linarith), abs_nonneg (c*(-p)), abs_nonneg (c*(-p)*(-p-1))]
      · linarith [bound (c*(-p)) (-p-1) (by linarith), abs_nonneg c, abs_nonneg (c*(-p)*(-p-1))]
      · linarith [bound (c*(-p)*(-p-1)) (-p-1-1) (by linarith), abs_nonneg c, abs_nonneg (c*(-p))]
  exact ⟨(le_max_left _ _).trans hj', (le_max_left _ _).trans ((le_max_right _ _).trans hj'),
    (le_max_right _ _).trans ((le_max_right _ _).trans hj')⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
  {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar density is continuous at fixed temperature. -/
theorem continuous_scalarWeightDensity (hn : normalizedGradientRicciSoliton g f)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (T : ℝ) : Continuous (scalarWeightDensity g f h T) := by
  let S := metricScalarAt g
  let Ss : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨S, metricScalar_smooth g⟩
  have hs : Continuous S := (metricScalar_smooth g).continuous
  have hRic : Continuous (fun x => 2 * normSq0S g x 2 (metricRicciAt g x)) := by
    have he (x : M) : 2 * normSq0S g x 2 (metricRicciAt g x) =
        S x - weightedLaplacian g f Ss x := by
      rw [gradientRicciSoliton_weightedLaplacian_scalar hn.2.1]
      dsimp only [S, Ss]
      ring
    rw [funext he]
    exact hs.sub (weightedLaplacian_contMDiff g f Ss).continuous
  have hd := (contDiff_infty_iff_deriv.mp hh).2
  have hH : Continuous (scalarWeightH g f T) := by
    rw [show scalarWeightH g f T = _ from funext (scalarWeightH_eq_laplacian_ricci hn T)]
    exact (continuous_const.mul
      (contMDiff_laplacian_leviCivita g (metricScalar_smooth g)).continuous).add
      (continuous_const.mul (hRic.sub hs))
  unfold scalarWeightDensity
  simp_rw [calibrationOperator_halfScalarWeight hn]
  exact ((hh.continuous.comp hs).mul ((hRic.sub (hs.pow 2)).div_const 2)).add
    ((hs.div_const 2).mul (((hd.continuous.comp hs).mul hH).add
      (((contDiff_infty_iff_deriv.mp hd).2.continuous.comp hs).mul
        (normGradSqFun_continuous g (metricScalar_smooth g)))))

/-- On the full cutoff support and on S ≤ 4, |B_T| is bounded by a fourth-degree polynomial
in the potential, uniformly for T ≥ 4. This controls signed cancellations under integration. -/
theorem scalarWeightDensity_polynomial_bound (hn : normalizedGradientRicciSoliton g f)
    {h : ℝ → ℝ} {A H : ℝ}
    (hjet : ∀ s ≥ 0, |h s| ≤ H ∧ |deriv h s| ≤ H ∧ |deriv (deriv h) s| ≤ H)
    (hpos : ∀ x, 0 < metricScalarAt g x)
    (hq : ∀ x, metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) ∨ metricScalarAt g x ≤ 4 →
      |scalarLaplacianRatio g x| ≤ A ∧ |scalarGradientRatio g x| ≤ A ∧ |scalarRicciRatio g x| ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) ∨
      metricScalarAt g x ≤ 4 → ∀ T : ℝ, 4 ≤ T →
      |scalarWeightDensity g f h T x| ≤ C * (1 + f x)^4 := by
  -- Divide out (1+f)^4. The resulting polynomial has arguments in one fixed compact box:
  -- S/(1+f), 1/(1+f), 2/T, three curvature ratios, and three multiplier jets.
  let P := fun z : Fin 9 → ℝ =>
    z 6 * (z 5 - 1) * (z 0)^2 * (z 1)^2 / 2 + z 0 / 2 *
      (z 7 * ((2-z 2)*z 3*(z 0)^2*z 1 + (1-z 2)*(z 5*(z 0)^2*z 1-z 0*(z 1)^2)) +
        z 8 * z 4 * (z 0)^3)
  have hc : Continuous P := by dsimp [P]; fun_prop
  let L := max 1 (max A H)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := fun _ : Fin 9 => -L) (b := fun _ => L)).bddAbove_image
    hc.abs.continuousOn
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx T hT
  let S := metricScalarAt g x
  let t := 1 + f x
  have hs : 0 < S := hpos x
  have hsf : S ≤ f x := by linarith [hn.2.2 x, normGradSqFun_nonneg g f x]
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have ht : 0 < t := zero_lt_one.trans_le ht1
  let z : Fin 9 → ℝ := ![S/t, 1/t, 2/T, scalarLaplacianRatio g x, scalarGradientRatio g x,
    scalarRicciRatio g x, h S, deriv h S, deriv (deriv h) S]
  have h1 : 1 ≤ L := le_max_left _ _
  have hAL : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hHL : H ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hl, hg, hr⟩ := hq x hx
  obtain ⟨hh, hd, hdd⟩ := hjet S hs.le
  have hs' : |S/t| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hs.le ht.le)]
    exact (div_le_one ht).mpr (by dsimp [t]; linarith)
  have ht' : |1/t| ≤ 1 := by rw [abs_of_pos (one_div_pos.mpr ht)]; exact (div_le_one ht).mpr ht1
  have hτ : |2/T| ≤ 1 := by
    have hp : 0 < T := by linarith
    rw [abs_of_nonneg (by positivity : 0 ≤ 2/T)]
    exact (div_le_one hp).mpr (by linarith)
  have hz (i : Fin 9) : |z i| ≤ L := by
    fin_cases i <;> first
      | exact hs'.trans h1 | exact ht'.trans h1 | exact hτ.trans h1
      | exact hl.trans hAL | exact hg.trans hAL | exact hr.trans hAL
      | exact hh.trans hHL | exact hd.trans hHL | exact hdd.trans hHL
  have hPK := hK (mem_image_of_mem (fun v => |P v|) (show z ∈ Icc (fun _ => -L) (fun _ => L) from
    ⟨fun i => (abs_le.mp (hz i)).1, fun i => (abs_le.mp (hz i)).2⟩))
  have hpoly : scalarWeightDensity g f h T x = P z * t^4 := by
    unfold scalarWeightDensity
    rw [calibrationOperator_halfScalarWeight hn, scalarWeightH_eq_laplacian_ricci hn]
    dsimp [P, z, scalarLaplacianRatio, scalarGradientRatio, scalarRicciRatio, S]
    generalize (2 / T) = τ
    field_simp [(hpos x).ne', ht.ne']
  rw [hpoly, abs_mul, abs_of_nonneg (pow_nonneg ht.le 4)]
  exact mul_le_mul_of_nonneg_right (hPK.trans (le_max_right _ _)) (pow_nonneg ht.le _)

end RicciFlow.VolumeDichotomy
