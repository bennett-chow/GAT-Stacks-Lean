/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactAncientTopology
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticReducedVolumeCovering
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Asymptotic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Monotonicity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ProjectivePresentation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite covers and the compact ancient alternatives

On a finite cover of closed connected manifolds the asymptotic reduced volume
is multiplied by the number of sheets. This comparison bounds the covering
degree whenever one has a lower bound on the asymptotic mass downstairs.
-/

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.CompactModelCovers

section Cover

variable {E H M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private theorem compact_reduced_mass_tendsto
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hreg : Iic T ⊆ D.regular) (x : M) :
    Tendsto (redVolume S T x) atTop (𝓝 (asymptoticReducedVolume S T x)) := by
  apply redVolume_tendsto_atTop_of_antitone
  intro a ha b _ hab
  apply redVolume_anti_of_rm S hS T (RiemannianMetricComplete.of_compact _) x _ ha hab
    (fun _ ht => hreg ht.2)
  intro s _ hslab
  obtain ⟨K, _, hK⟩ := exists_curvature_bound_on_closed_interval_of_isSolutionOn S hS hslab
  exact ⟨K, hK⟩

omit [NeZero (Module.finrank ℝ E)] in
private theorem projected_mass_upper
    (S : SolutionOn (I := I) (M := N) D) (hS : IsSolutionOn S)
    (p : M → N) (hp : IsLocalDiffeomorph I I ∞ p) (hc : IsCoveringMap p)
    (k : ℕ) (hcard : ∀ y : N, {x : M | p x = y}.encard = (k : ℕ∞))
    (T : ℝ) (hreg : Iic T ⊆ D.regular)
    (hR : ∀ t ≤ T, ∀ y : N, 0 ≤ S.scalar t y) (x : M)
    {τ : ℝ} (hτ : 1 < τ) :
    redVolume (S.localPullback p hp) T x τ ≤ k * redVolume S T (p x) τ := by
  have hpos : 0 < τ := zero_lt_one.trans hτ
  obtain ⟨_, _, hcost⟩ := exists_lCost_covering_sub_le_of_compact S hS p hp hc T hreg hR x
  have hdensity (y : M) :
      redDensity (S.localPullback p hp) T x y τ ≤ redDensity S T (p x) (p y) τ := by
    have hcost' := (hcost y τ hτ).1
    have hred : redLength S T (p x) (p y) τ ≤ redLength (S.localPullback p hp) T x y τ :=
      div_le_div_of_nonneg_right (sub_nonneg.mp hcost') (by positivity)
    unfold redDensity
    apply Real.exp_le_exp.mpr
    linarith
  have hm : Measurable (fun y : N => ENNReal.ofReal (redDensity S T (p x) y τ)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_redDensity_of_compact S hS T (p x) τ hpos (fun _ ht => hreg ht.2))
  have hmap := riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (localPullMetric (S.base.metric (T - τ)) p hp) (S.base.metric (T - τ)) hp rfl k hcard
  calc
    _ ≤ ∫⁻ y : M, ENNReal.ofReal (redDensity S T (p x) (p y) τ)
        ∂riemannianVolumeMeasure I M ((S.localPullback p hp).base.metric (T - τ)) :=
      lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hdensity y)
    _ = _ := by
      rw [SolutionOn.localPullback_metric, ← lintegral_map hm
        hp.contMDiff.continuous.measurable,
        hmap, lintegral_smul_measure]
      rfl

/-- The full asymptotic mass upstairs is exactly the degree times the mass at
the projected base. The cost comparison holds for every lift of every endpoint. -/
theorem finite_cover_asymptotic_mass
    (S : SolutionOn (I := I) (M := N) D) (hS : IsSolutionOn S)
    (p : M → N) (hp : IsLocalDiffeomorph I I ∞ p) (hc : IsCoveringMap p)
    (k : ℕ) (hcard : ∀ y : N, {x : M | p x = y}.encard = (k : ℕ∞))
    (T : ℝ) (hreg : Iic T ⊆ D.regular)
    (hR : ∀ t ≤ T, ∀ y : N, 0 ≤ S.scalar t y) (x : M) :
    asymptoticReducedVolume (S.localPullback p hp) T x =
      k * asymptoticReducedVolume S T (p x) := by
  have hdown := compact_reduced_mass_tendsto S hS T hreg (p x)
  have hup := compact_reduced_mass_tendsto (S.localPullback p hp) (hS.localPullback p hp)
    T hreg x
  have hk := ENNReal.Tendsto.const_mul (a := (k : ℝ≥0∞)) hdown (Or.inr (by simp))
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto hup hk
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ
    exact projected_mass_upper S hS p hp hc k hcard T hreg hR x hτ
  obtain ⟨C, _, hlower⟩ := exists_redVolume_covering_lower_bound_of_compact
    S hS p hp hc k hcard T hreg hR x
  have hratio : Tendsto (fun τ : ℝ => -C / (2 * Real.sqrt τ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num))
  have hfactor : Tendsto (fun τ : ℝ => ENNReal.ofReal (Real.exp (-C / (2 * Real.sqrt τ))))
      atTop (𝓝 1) := by
    simpa only [Real.exp_zero, ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp hratio)
  have hprod := ENNReal.Tendsto.mul hfactor (Or.inl one_ne_zero) hk (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hprod
  apply le_of_tendsto_of_tendsto hprod hup
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ
  exact hlower τ hτ

/-- A mass floor of exp(-1) permits at most two sheets on any finite connected
compact cover. The floor is an explicit hypothesis. -/
theorem at_most_two_sheets_of_mass_floor
    (S : SolutionOn (I := I) (M := N) D) (hS : IsSolutionOn S)
    (p : M → N) (hp : IsLocalDiffeomorph I I ∞ p) (hc : IsCoveringMap p)
    (k : ℕ) (hcard : ∀ y : N, {x : M | p x = y}.encard = (k : ℕ∞))
    (T : ℝ) (hreg : Iic T ⊆ D.regular)
    (hR : ∀ t ≤ T, ∀ y : N, 0 ≤ S.scalar t y) (x : M)
    (hmass : ENNReal.ofReal (Real.exp (-1)) ≤ asymptoticReducedVolume S T (p x)) :
    k ≤ 2 := by
  have h := natCast_mul_asymptoticReducedVolume_le_one_of_compact_covering
    S hS p hp hc k hcard T hreg hR x
  have hfloor : ENNReal.ofReal (Real.exp (-1)) ≤
      KappaSolutions.asymptoticReducedVolume S T (p x) := by
    simpa only [KappaSolutions.asymptoticReducedVolume, asymptoticReducedVolume,
      KappaSolutions.intrinsicReducedVolume_eq_redVolume] using hmass
  have hkn : (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-1)) ≤ 1 :=
    (mul_le_mul' le_rfl hfloor).trans h
  have hr := ENNReal.toReal_mono (b := (1 : ℝ≥0∞)) ENNReal.one_ne_top hkn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_one, Real.exp_neg, ← div_eq_mul_inv] at hr
  have hlt : (k : ℝ) < 3 :=
    lt_of_le_of_lt (by simpa using (div_le_iff₀ (Real.exp_pos 1)).mp hr) Real.exp_one_lt_three
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

end Cover

/-- For the round example the difference of the two lifted costs is positive
away from the projective cut locus, with the exact value shown in the figure. -/
theorem round_lift_cost_gap {τ θ : ℝ} (hτ : 0 < τ) (hθ : θ < Real.pi / 2) (c : ℝ) :
    let a := Real.sqrt τ * Real.arctan (Real.sqrt τ)
    (c + (Real.pi - θ) ^ 2 / a) - (c + θ ^ 2 / a) =
      Real.pi * (Real.pi - 2 * θ) / a ∧ 0 < Real.pi * (Real.pi - 2 * θ) / a := by
  have hpos := Real.arctan_pos.mpr (Real.sqrt_pos.mpr hτ)
  exact ⟨by ring, div_pos (mul_pos Real.pi_pos (by linarith))
    (mul_pos (Real.sqrt_pos.mpr hτ) hpos)⟩

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

/-- A compact oriented ancient three-dimensional κ-solution which is not a
shrinking spherical space form has a global diffeomorphism from one of the
two named smooth models. -/
theorem sphere_or_projective_of_nonround
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {κ : ℝ}
    (hF : IsAncientKappaSolution κ F) [CompactSpace F.M]
    (hnotround : ¬ KappaSolutions.IsShrinkingSphericalSpaceFormFlow F)
    (orient : TangentOrientationSection F.M) :
    Nonempty (Sphere 3 ≃ₘ⟮𝓡 3, I3⟯ F.M) ∨
      Nonempty (RealProjectiveThreeSpace ≃ₘ⟮I3, I3⟯ F.M) := by
  obtain ⟨data⟩ := KappaSolutions.nonempty_positiveComponent_of_compact_nonround_ancientKappa
    F hF hnotround orient
  cases data with
  | sphere e hs ht => exact Or.inl ⟨KappaSolutions.globalDiffeomorphOfUniv e hs ht⟩
  | projective _ pr e hs ht =>
    obtain ⟨m, _⟩ := pr.exists_realProjectiveThree_diffeomorph
    exact Or.inr ⟨m.trans (KappaSolutions.globalDiffeomorphOfUniv e hs ht)⟩

end RicciFlow.CompactModelCovers

end

