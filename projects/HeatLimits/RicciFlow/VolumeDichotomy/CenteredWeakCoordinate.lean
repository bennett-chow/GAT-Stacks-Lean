/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ModelCutoffGram

/-! # Compactly supported weak coordinates at the true scalar scales -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
  {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One fixed profile, and for each sufficiently late outer row one level and
one compact set, work on the entire comparison slab. Heat and Gram error
(including the unit Gram baseline outside support) are small in every time
slice. The support control extends strictly beyond the compact test cylinder. -/
theorem CenteredSmoothFlowChart.exists_compact_model_weak_coordinate
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (μ : M → ℝ → Measure M) (hk : FixedModelKernelInputs hn μ) {x : ℕ → M}
    {m H r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
    (hH : 0 < H) (hsmall : H < m / 4)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
      (-H) H (by linarith) r R)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    {h l u η : ℝ} (hh : h ∈ Icc 0 (H / 2)) (hlu : l ≤ u) (hu : u < h) (hη : 0 < η) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ∀ᶠ n in atTop,
      let z := x (c.seq n)
      let q := metricScalarAt g z
      let hq' := hm.trans_le (hfloor (c.seq n))
      ∃ L : ℝ, 1 ≤ L ∧ ∃ C : Set M, IsCompact C ∧
        let v := cutoffCenteredCoordinate hn q z χ L
        let G := localSignScaledMetric hn q hq'
        ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry v) (Iio q ×ˢ univ) ∧
        (∀ s ≤ h, Function.support (v s) ⊆ C) ∧ ∀ s ∈ Icc l u,
          (∫⁻ y, ENNReal.ofReal (|deriv (fun t => v t y) s -
            laplacian (LeviCivita (G s)) (G s) (v s) y| + |normGradSqFun (G s) (v s) y - 1|)
              ∂transportedPoleMeasure hn μ q h z s) ≤ ENNReal.ofReal η := by
  obtain ⟨χ,C₀,hχ,hC₀,hc,h₁,h₀,hd⟩ := exists_potential_cutoff_profile
  have hD : 0 ≤ h-l := by linarith
  obtain ⟨P,hP⟩ := c.transported_second_moments_on_window hn hdim μ hk hm hfloor hH hsmall
    hf hq hh hD
  have hdef := c.transported_defect_uniform_on_window hn hdim μ hk hm hfloor hH hsmall
    hf hq hh hD (half_pos hη)
  refine ⟨χ,hχ,?_⟩
  filter_upwards [hP,hdef,(hf.comp c.seq_strict.tendsto_atTop).eventually_gt_atTop 0]
    with n hp he hx
  intro z q hq'
  let ν := transportedPoleMeasure hn μ q h z
  have hν (s : ℝ) := transportedPoleMeasure_probability hn μ hk.probability q h z s
  have hqh : h < q := by linarith [hh.2,hfloor (c.seq n)]
  have hin {s : ℝ} (hs : s ∈ Icc l u) : s ∈ Ico (h-(h-l)) h :=
    ⟨by linarith [hs.1],hs.2.trans_lt hu⟩
  obtain ⟨L,hL,hest⟩ := exists_model_cutoff_level hn hdim hq' (hu.trans hqh) z hx ν hν
    hχ hC₀ hc h₁ h₀ hd (fun s hs => hp s (hin hs)) (half_pos hη)
  obtain ⟨C,hC,hsupp⟩ := cutoffCenteredCoordinate_uniform_support hn hq' hqh
    (zero_lt_one.trans_le hL) z h₀
  refine ⟨L,hL,C,hC,cutoffCenteredCoordinate_joint_smooth hn hdim hq' z hχ L,hsupp,?_⟩
  intro s hs
  let := hν s
  have hi := centeredGramDefect_integrable hn hdim hq' (hs.2.trans_lt (hu.trans hqh)) z hx
    (ν s) (hp s (hin hs)).1
  have htotal := cutoffGramAndHeat_lintegral_le (ν s) (fun y => deriv
    (fun t => cutoffCenteredCoordinate hn q z χ L t y) s - laplacian (LeviCivita
      (localSignScaledMetric hn q hq' s)) (localSignScaledMetric hn q hq' s)
        (cutoffCenteredCoordinate hn q z χ L s) y)
    (normGradSqFun (localSignScaledMetric hn q hq' s) (cutoffCenteredCoordinate hn q z χ L s)) _ hi
  apply htotal.trans
  have hdiv := ENNReal.ofReal_le_ofReal (he s (hin hs))
  have hsum := add_le_add (hest s hs) hdiv
  exact hsum.trans_eq (by rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le,add_halves])

end RicciFlow.VolumeDichotomy
