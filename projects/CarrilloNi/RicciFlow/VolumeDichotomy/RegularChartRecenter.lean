/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarBlowupFlow
import RicciFlow.VolumeDichotomy.ChartKernelMoment
import RicciFlow.VolumeDichotomy.RegularChartPotential

/-! # Recentring every point of a retained regular chart on the original shrinker -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [MeasurableSpace N]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- Simultaneous quantitative lifting and potential control on a positive-mass
chart. The chosen point of the chart can move arbitrarily. Its lift is the
actual inverse comparison map; its centered coordinate need not be bounded. -/
theorem regular_chart_inverse_potential_ratio (hn : normalizedGradientRicciSoliton g f)
    (q f₀ s : ℕ → ℝ) {m L : ℝ} (hm : 0 < m) (hq : ∀ i, m ≤ q i)
    (hs : ∀ i, s i < q i) (hsb : ∀ᶠ i in atTop, |s i| ≤ L) (hf : Tendsto f₀ atTop atTop)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (ν : ℕ → Measure N) [∀ i, IsFiniteMeasure (ν i)]
    (C : ℕ → Set N) (K U : ℕ → Set M) (z : ℕ → N) {a R V : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hgeom : ∀ᶠ i in atTop,
      let gᵢ := localSignScaledMetric hn (q i) (hm.trans_le (hq i)) (s i)
      K i ⊆ U i ∧ U i ⊆ (Φ i).source ∧
      (∀ p ∈ K i, ∀ y ∉ U i, ENNReal.ofReal (3 * R) < riemannianEDistOf gᵢ p y) ∧
      (∀ y ∈ U i, ∀ v : TangentSpace 𝓘(ℝ, E) y, gᵢ.inner y v v ≤
        4*(G i).inner ((Φ i) y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ i) y v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ i) y v)) ∧
      (∀ y ∈ C i, riemannianEDistOf (G i) y (z i) ≤ ENNReal.ofReal R))
    (hmass : ∀ᶠ i in atTop, MeasurableSet (C i) ∧
      MeasurableSet ((Φ i) '' K i) ∧ a ≤ (ν i).real (C i) ∧ (ν i).real ((Φ i) '' K i)ᶜ ≤ a/2)
    (hmoment : ∀ᶠ i in atTop,
      let u := fun y => localSignCenteredPotential hn (q i) (f₀ i) (s i) ((Φ i).symm y)
      IntegrableOn (fun y => (u y)^2) ((Φ i) '' U i) (ν i) ∧
        (∫ y in (Φ i) '' U i, (u y)^2 ∂ν i) ≤ V) :
    (∀ᶠ i in atTop, z i ∈ (Φ i).target ∧ (Φ i).symm (z i) ∈ U i) ∧
      Tendsto (fun i => scalarCanonicalPotential hn (s i/q i) ((Φ i).symm (z i)) / f₀ i)
        atTop (𝓝 1) := by
  classical
  obtain ⟨b,hb⟩ := exists_nat_gt (max 1 (V/(a/2)))
  let B := (b : ℝ)
  have h₁ : 1 ≤ B := (le_max_left ..).trans hb.le
  have hV : V < (a-a/2)*B^2 := by
    have hv := (div_lt_iff₀ (half_pos ha)).mp ((le_max_right ..).trans_lt hb)
    have hpow : B ≤ B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ B by linarith)]
    linarith [mul_le_mul_of_nonneg_left hpow (half_pos ha).le, mul_comm B (a/2)]
  let u := fun i => localSignCenteredPotential hn (q i) (f₀ i) (s i)
  let gᵢ := fun i => localSignScaledMetric hn (q i) (hm.trans_le (hq i)) (s i)
  have he : ∀ᶠ i in atTop, z i ∈ (Φ i).target ∧ (Φ i).symm (z i) ∈ U i ∧
      ∃ p, |u i p| ≤ B ∧ riemannianEDistOf (gᵢ i) p ((Φ i).symm (z i)) ≤
        ENNReal.ofReal (3 * R) := by
    filter_upwards [hgeom,hmass,hmoment] with i hi hj hμ
    obtain ⟨hku,hus,hbuf,hlo,hd⟩ := hi
    obtain ⟨hC,hK,hpos,htail⟩ := hj
    obtain ⟨w,⟨hw,p,hp,rfl⟩,hub⟩ := exists_bounded_point_in_retained_chart (ν i)
      (fun y => u i ((Φ i).symm y)) hC hK (image_mono hku) (zero_le_one.trans h₁)
      hpos htail hμ.1 hμ.2 hV
    obtain ⟨y,hy,heq,hynear⟩ := chart_point_lifts_near_anchor (gᵢ i) (G i) (Φ i)
      (scalarBlowupMetric_complete hn (hm.trans_le (hq i)) (hs i)) hR hus hbuf hlo hp (hd _ hw)
    have inv (w : M) (hw : w ∈ (Φ i).source) : (Φ i).symm ((Φ i) w) = w :=
      (Φ i).left_inv hw
    rw [← heq,inv y (hus hy)]
    rw [inv p (hus (hku hp))] at hub
    exact ⟨(Φ i).map_source (hus hy),hy,p,hub,hynear⟩
  refine ⟨he.mono (fun _ hi => ⟨hi.1,hi.2.1⟩),?_⟩
  let p := fun i => if h : ∃ y, |u i y| ≤ B ∧ riemannianEDistOf (gᵢ i) y
      ((Φ i).symm (z i)) ≤ ENNReal.ofReal (3 * R) then h.choose else (Φ i).symm (z i)
  have hp : ∀ᶠ i in atTop, |u i (p i)| ≤ B ∧
      (riemannianEDistOf (gᵢ i) (p i) ((Φ i).symm (z i))).toReal ≤ 3 * R := by
    filter_upwards [he] with i hi
    simp only [p,dite_eq_left hi.2.2]
    refine ⟨hi.2.2.choose_spec.1,?_⟩
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi.2.2.choose_spec.2
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ 3 * R by positivity)] using h
  exact chart_potential_ratio_one_of_bounded_distance hn q f₀ s p _ hm hq hf hs hsb
    (hp.mono (fun _ hi => hi.1)) (hp.mono (fun _ hi => hi.2))

end RicciFlow.VolumeDichotomy

