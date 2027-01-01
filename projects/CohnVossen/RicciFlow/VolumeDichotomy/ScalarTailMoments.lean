import RicciFlow.VolumeDichotomy.GaussianShrinkerRemainder
/-! # Polynomial domination for cutoff integrals at fixed Gaussian temperature -/
noncomputable section
open Bundle Manifold Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A polynomial in the potential is absorbed by doubling the Gaussian temperature. -/
theorem potential_pow_mul_gaussian_le {X : Type*} (F : X → ℝ) (x : X) {T : ℝ}
    (hT : 0 < T) (hF : 0 ≤ F x) (k : ℕ) :
    (1 + F x)^k * gaussianWeight F T x ≤
      ((2*T)^k * (k.factorial : ℝ) * Real.exp (1 / (2*T))) * gaussianWeight F (2*T) x := by
  have ht : 0 < 2*T := by positivity
  have ha := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (1 + F x) / (2*T)) k
  have hb := (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp ha
  rw [div_pow] at hb
  have hc := (div_le_iff₀ (pow_pos ht k)).mp hb
  have hmul := mul_le_mul_of_nonneg_right hc (Real.exp_pos (-F x / T)).le
  have he : Real.exp ((1+F x)/(2*T))*Real.exp (-F x/T) =
      Real.exp (1/(2*T))*Real.exp (-F x/(2*T)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  dsimp only [gaussianWeight]
  calc
    _ ≤ _ := hmul
    _ = ((2*T)^k * (k.factorial : ℝ)) *
        (Real.exp ((1+F x)/(2*T))*Real.exp (-F x/T)) := by ring
    _ = _ := by rw [he]; ring

/-- Absolute Gaussian moments of every fixed polynomial order, on the original shrinker. -/
theorem integrable_potential_pow_gaussian_of_liWangMoment (hn : normalizedGradientRicciSoliton g f)
    (hLW : LiWangMomentStatement g f) {m : ℝ} (hm : 0 < m) (hfloor : ∀ x, m ≤ metricScalarAt g x)
    (k : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    Integrable (fun x => (1 + f x)^k * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g) := by
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  obtain ⟨C, hC, hsub⟩ := sublevel_mass_growth_of_liWangMoment hLW hm hfloor (1/2) (by norm_num)
  obtain ⟨_, _, hG⟩ := gaussian_moment_of_sublevel_moment (riemannianVolumeMeasure I M g)
    (f : M → ℝ) (fun _ => 1) f.contMDiff.continuous.measurable hf (fun _ => zero_le_one)
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hC hsub
  have hi : Integrable (gaussianWeight (f : M → ℝ) (2*T)) (riemannianVolumeMeasure I M g) := by
    simpa only [one_mul] using (hG (2*T) (by linarith)).1
  apply (hi.const_mul ((2*T)^k * (k.factorial : ℝ) * Real.exp (1/(2*T)))).mono'
  · exact (((continuous_const.add f.contMDiff.continuous).pow k).mul
      (Real.continuous_exp.comp (f.contMDiff.continuous.neg.div_const T))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (pow_nonneg (by linarith [hf x]) _)
      (show 0 ≤ gaussianWeight (f : M → ℝ) T x from (Real.exp_pos _).le))]
    exact potential_pow_mul_gaussian_le _ x (by linarith) (hf x) k

end RicciFlow.VolumeDichotomy
