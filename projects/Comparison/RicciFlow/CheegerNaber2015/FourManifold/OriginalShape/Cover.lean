/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.ControlledDomain
import RicciFlow.CheegerNaber2015.FourManifold.CurvatureEnergy.GoodBallCover

/-! A uniformly finite cover by the actual Chern-controlled domains in (8.80). -/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers Integral.Measure
  Tensor0SBundle Metric.SplitCone VolumeScales
local notation "V₄" => EuclideanSpace ℝ (Fin 4)

/-- A bounded number of genuine compact domains cover the entire original closed unit ball.
Each has its own good radius, its induced spherical boundary metric and the same uniform
absolute Chern integral. All the radii have a positive lower bound depending only on v. -/
theorem exists_chern_controlled_cover {v : ℝ} (hv : 0 < v) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} V₄ 3)) (D : ℝ≥0∞) (N : ℕ) (s₀ : ℝ),
      D ≠ ⊤ ∧ 0 < s₀ ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V₄ M]
        [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
        [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
        (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∃ (T : Finset M) (i : M → ℕ) (U : M → Set M), T.card ≤ N ∧
        riemannianClosedBallOf g p 1 ⊆ ⋃ x ∈ T, U x ∧
        ∀ x ∈ T, x ∈ riemannianClosedBallOf g p 1 ∧ s₀ ≤ dyadicRadius (i x) ∧
          riemannianBallOf g x (dyadicRadius (i x)) ⊆ U x ∧
          U x ⊆ riemannianBallOf g x (2*dyadicRadius (i x)) ∧
          ∃ Q ∈ models, IsChernControlledDomain Q
            (scaleMetric ((dyadicRadius (i x))⁻¹^2)
              (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g) x (U x) D := by
  classical
  let w := v/(3^4*Real.exp 9)
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨models,D,hD,η,hη,H⟩ := exists_chern_controlled_domain hw
  have hz : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsq : Tendsto (fun i => dyadicRadius i ^ 2) atTop (𝓝 0) := by simpa using hz.pow 2
  obtain ⟨J,hJ⟩ := (hsq.eventually_le_const hη).exists
  let last := J+annularWindowLength v η
  refine ⟨models,D,goodCoverCount v η J,dyadicRadius last,hD,dyadicRadius_pos _,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol
  obtain ⟨T,i,hT,hcent,hs,hcov⟩ := exists_good_scale_cover g hg (by simp) hv hη
    (ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic) p hvol J
  let s (x : M) := dyadicRadius (i x)
  let G (x : M) := scaleMetric ((s x)⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g
  have hcut (x : M) (hx : x ∈ T) : ∃ U : Set M,
      riemannianBallOf g x (s x) ⊆ U ∧ U ⊆ riemannianBallOf g x (2*s x) ∧
        ∃ Q ∈ models, IsChernControlledDomain Q (G x) x U D := by
    have hpos : 0 < s x := dyadicRadius_pos _
    have hx2 : x ∈ riemannianBallOf g p 2 := (show riemannianEDistOf g p x ≤ ENNReal.ofReal 1
      from hcent hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
    have hle : s x ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
    have hd := blowup_good_volume_data g hg (by simp) p hv hvol hRic hx2 hpos hle (hs x hx).2.2
    have hk : (s x)^2 ≤ η :=
      (pow_le_pow_left₀ hpos.le (dyadicRadius_antitone (hs x hx).1) 2).trans hJ
    obtain ⟨Q,hQ,U,hin,hout,hU⟩ := H M (G x) (hg.scaleMetric _ _) x ((s x)^2)
      (sq_pos_of_pos hpos) hk hd.1 hd.2.1 hd.2.2
    have hscale (a : ℝ) : riemannianBallOf (G x) x a = riemannianBallOf g x (a*s x) := by
      have h := riemannianBallOf_scaleMetric ((s x)⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hpos)) g x
        (a*s x)
      rw [Real.sqrt_sq (inv_nonneg.mpr hpos.le),show (s x)⁻¹*(a*s x) = a by field_simp] at h
      exact h
    exact ⟨U,by simpa only [hscale,one_mul] using hin,by simpa only [hscale] using hout,Q,hQ,hU⟩
  let U (x : M) := if hx : x ∈ T then (hcut x hx).choose else ∅
  have hU x (hx : x ∈ T) := (hcut x hx).choose_spec
  refine ⟨T,i,U,hT,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hyx⟩ := hcov y hy
    exact mem_iUnion₂.mpr ⟨x,hx,by simpa [U,hx] using (hU x hx).1 hyx⟩
  · intro x hx
    refine ⟨hcent hx,dyadicRadius_antitone (hs x hx).2.1,?_⟩
    simpa only [U,dite_eq_left hx] using hU x hx

end DifferentialGeometry.FourManifold
