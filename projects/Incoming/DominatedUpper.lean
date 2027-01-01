/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import DensityCeiling
import RestartUpper

/-! # Recover compact upper bounds on the same transported metric -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

omit [ConnectedSpace G] in
/-- A bound on the measure with the original factorial normalization
gives a bound on the physical density at every regular center. -/
theorem dominated_density (r g : SmoothRiemannianMetric II G) (m : G → ℝ)
    (hm : Continuous m) (hp : ∀ x, 0 < m x) (D : ℝ)
    (vol : riemannianVolumeMeasure II G g ≤
      ENNReal.ofReal (Real.exp D / ((Module.finrank ℂ E).factorial : ℝ)) • adaptedVolume r m) :
    ∀ x, riemannianVolumeDensity r g x ≤ Real.exp D * m x := by
  let n : ℝ := (Module.finrank ℂ E).factorial
  have hn : 0 < n := by unfold n; positivity
  let W := fun x => n * m x
  have hW (x) : 0 < W x := mul_pos hn (hp x)
  intro x
  have bound := outgoing_density_of_domination r g W (continuous_const.mul hm) hW
    (Real.exp D / n) (by positivity) vol x
  have e := (Real.log_le_log_iff (div_pos (riemannianVolumeDensity_pos r g x) (hW x))
    (div_pos (Real.exp_pos D) hn)).mp (le_of_mul_le_mul_left bound zero_lt_two)
  apply ((div_le_iff₀ (hW x)).mp e).trans_eq
  unfold W
  field_simp

omit [ConnectedSpace G] in
/-- The reference for the horizontal bound can differ from the reference
for the adapted density. Their ratio is bounded on the chosen compact. -/
theorem dominated_compact (r h : SmoothRiemannianMetric II G)
    (m : G → ℝ) (hm : Continuous m) (hp : ∀ x, 0 < m x)
    (k : ℝ → SmoothRiemannianMetric II G) (D : ℝ)
    (vol : ∀ᶠ t in 𝓝[>] (0 : ℝ), riemannianVolumeMeasure II G (k t) ≤
      ENNReal.ofReal (Real.exp D / ((Module.finrank ℂ E).factorial : ℝ)) • adaptedVolume r m)
    (K : Set G) (hK : IsCompact K) (c : ℝ) (hc : 0 < c)
    (lo : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ v : TangentSpace II x,
      c * h.inner x v v ≤ (k t).inner x v v) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ v : TangentSpace II x,
      (k t).inner x v v ≤ L * h.inner x v v := by
  let F := fun x => riemannianVolumeDensity h r x * (Real.exp D * m x)
  have hF : Continuous F :=
    (riemannianVolumeDensity_contMDiff h r).continuous.mul (continuous_const.mul hm)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨(|B| + 1) ^ 2 / c ^ Module.finrank ℝ E * c, by positivity, ?_⟩
  filter_upwards [vol, lo] with t ht hl
  intro x hx v
  have ub : riemannianVolumeDensity h (k t) x ≤ |B| + 1 := by
    rw [← riemannianVolumeDensity_mul h r (k t) x]
    have hf : F x ≤ |B| + 1 := by
      have hd := hB x hx
      rw [Real.norm_eq_abs] at hd
      linarith [le_abs_self (F x), le_abs_self B]
    exact (mul_le_mul_of_nonneg_left (dominated_density r (k t) m hm hp D ht x)
      (riemannianVolumeDensity_pos h r x).le).trans hf
  apply (density_ceiling h (k t) x c hc (hl x hx) v).trans
  apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg h x v)
  apply mul_le_mul_of_nonneg_right _ hc.le
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (riemannianVolumeDensity_pos h (k t) x).le ub _) (by positivity)

/-- Use the determinant and the horizontal bound for one transported
family, followed by the actual scalar restart. -/
theorem dominated_upper (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (G V : Type)
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] : DominatedUpper E G V := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro j hj T hT A χ μ φ g sol g₀ h U hu herm eq init r m hm hp k hk vol lo
  refine restart_upper E G V j hj hT sol g₀ h U hu herm eq init ?_
  obtain ⟨D, hd⟩ := vol
  intro K hc
  obtain ⟨c, cp, lb⟩ := lo K hc
  obtain ⟨L, hL, ub⟩ := dominated_compact r h m hm hp k D hd K hc c cp lb
  refine ⟨L, hL, ?_⟩
  filter_upwards [ub] with t ht
  intro x hx v
  exact (hk t x v v).symm.le.trans (ht x hx v)

end MMPCheck.Projective
end
